//! Shared structures of breadth-first model checking with several workers:
//! the state queue (`tlc2.tool.queue.StateQueue`), the concurrent
//! fingerprint set (`tlc2.tool.fp.FPSet`) and the per-worker trace files
//! (`ConcurrentTLCTrace` / `Worker.writeState`).
//!
//! With a single worker the checker keeps using its plain (unsynchronized)
//! structures; these are only built when `-workers` is greater than one.

use crate::checker::FpSet;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard};

pub(crate) fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// A value on its own cache line (avoids false sharing of per-worker data).
#[repr(align(128))]
#[derive(Default)]
pub(crate) struct Padded<T>(pub T);

// ------------------------------------------------------------ fingerprints

/// log2 of the number of fingerprint-set shards.
const SHARD_BITS: u32 = 8;

/// The set of seen fingerprints, sharded by fingerprint bits that the hash
/// tables do not use for bucket selection (low bits) or their control bytes
/// (top 7 bits).
pub(crate) struct FpShards {
    shards: Vec<Padded<Mutex<FpSet>>>,
}

impl FpShards {
    /// Distribute the fingerprints of `set` over the shards.
    pub fn from_set(set: FpSet) -> FpShards {
        let mut shards: Vec<FpSet> = (0..1usize << SHARD_BITS)
            .map(|_| FpSet::with_capacity_and_hasher(set.len() >> SHARD_BITS, Default::default()))
            .collect();
        for fp in set {
            shards[Self::shard(fp)].insert(fp);
        }
        FpShards {
            shards: shards.into_iter().map(|s| Padded(Mutex::new(s))).collect(),
        }
    }

    #[inline]
    fn shard(fp: u64) -> usize {
        ((fp >> 40) & ((1 << SHARD_BITS) - 1)) as usize
    }

    /// `FPSet.put`: true if `fp` was not in the set.
    #[inline]
    pub fn insert(&self, fp: u64) -> bool {
        lock(&self.shards[Self::shard(fp)].0).insert(fp)
    }

    pub fn contains(&self, fp: u64) -> bool {
        lock(&self.shards[Self::shard(fp)].0).contains(&fp)
    }

    pub fn len(&self) -> usize {
        self.shards.iter().map(|s| lock(&s.0).len()).sum()
    }

    /// All fingerprints (for `FPSet.checkFPs`).
    pub fn all(&self) -> Vec<u64> {
        let mut out = Vec::with_capacity(self.len());
        for s in &self.shards {
            out.extend(lock(&s.0).iter().copied());
        }
        out
    }
}

// ------------------------------------------------------------ state queue

struct QueueInner<T> {
    q: VecDeque<T>,
    /// Workers waiting for a state (`StateQueue.numWaiting`).
    waiting: usize,
    /// `finishAll` was called: every dequeue returns `None`.
    finish: bool,
    /// `suspendAll`: workers wait until `resumeAll`.
    stop: bool,
}

/// `tlc2.tool.queue.StateQueue`: a FIFO shared by the workers. A dequeue
/// blocks while the queue is empty (or suspended); once all workers wait on
/// an empty queue, the search is complete and every dequeue returns `None`.
pub(crate) struct StateQueue<T> {
    inner: Mutex<QueueInner<T>>,
    /// Workers wait here for states (`StateQueue.this`).
    cv: Condvar,
    /// `suspendAll` waits here for the workers to stop (`StateQueue.mu`).
    mu: Condvar,
    workers: usize,
    /// Number of states (readable without the lock).
    len: AtomicU64,
}

impl<T> StateQueue<T> {
    pub fn new(q: VecDeque<T>, workers: usize) -> Self {
        let len = q.len() as u64;
        StateQueue {
            inner: Mutex::new(QueueInner {
                q,
                waiting: 0,
                finish: false,
                stop: false,
            }),
            cv: Condvar::new(),
            mu: Condvar::new(),
            workers,
            len: AtomicU64::new(len),
        }
    }

    pub fn len(&self) -> u64 {
        self.len.load(Ordering::Relaxed)
    }

    /// `sEnqueue` of several states.
    pub fn enqueue_all(&self, items: &mut Vec<T>) {
        if items.is_empty() {
            return;
        }
        let mut g = lock(&self.inner);
        let n = items.len();
        g.q.extend(items.drain(..));
        self.len.fetch_add(n as u64, Ordering::Relaxed);
        if g.waiting > 0 && !g.stop {
            self.cv.notify_all();
        }
    }

    /// Put states back at the head of the queue (a worker stopped before
    /// exploring them), keeping their order.
    pub fn push_front_all(&self, items: &mut VecDeque<T>) {
        if items.is_empty() {
            return;
        }
        let mut g = lock(&self.inner);
        self.len.fetch_add(items.len() as u64, Ordering::Relaxed);
        while let Some(x) = items.pop_back() {
            g.q.push_front(x);
        }
    }

    /// `sDequeue(cnt)`: move up to `max` states into `out` (a share of the
    /// queue, so that the other workers find states too). False once the
    /// search is finished.
    pub fn dequeue_batch(&self, max: usize, out: &mut VecDeque<T>) -> bool {
        let (mut g, avail) = self.wait_avail(lock(&self.inner));
        if !avail {
            return false;
        }
        let n = (g.q.len() / (2 * self.workers)).clamp(1, max.max(1));
        out.extend(g.q.drain(..n));
        self.len.fetch_sub(n as u64, Ordering::Relaxed);
        true
    }

    /// `StateQueue.isAvail`: wait for a state; false once finished.
    fn wait_avail<'a>(
        &'a self,
        mut g: MutexGuard<'a, QueueInner<T>>,
    ) -> (MutexGuard<'a, QueueInner<T>>, bool) {
        if g.finish {
            return (g, false);
        }
        while g.q.is_empty() || g.stop {
            g.waiting += 1;
            if g.waiting >= self.workers {
                if g.q.is_empty() {
                    g.waiting -= 1;
                    return (g, false);
                }
                self.mu.notify_all();
            }
            g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner());
            g.waiting -= 1;
            if g.finish {
                return (g, false);
            }
        }
        (g, true)
    }

    /// `sDequeue` (`isAvail`): `None` once the search is finished.
    #[cfg(test)]
    pub fn dequeue(&self) -> Option<T> {
        let mut out = VecDeque::new();
        if self.dequeue_batch(1, &mut out) {
            out.pop_front()
        } else {
            None
        }
    }

    /// `finishAll`: stop all workers.
    pub fn finish_all(&self) {
        let mut g = lock(&self.inner);
        g.finish = true;
        self.cv.notify_all();
        self.mu.notify_all();
    }

    pub fn is_finished(&self) -> bool {
        lock(&self.inner).finish
    }

    /// `suspendAll`: wait until every worker waits for a state. False if the
    /// search finished in the meantime.
    pub fn suspend_all(&self) -> bool {
        let mut g = lock(&self.inner);
        if g.finish {
            return false;
        }
        g.stop = true;
        while g.waiting < self.workers {
            if g.finish {
                return false;
            }
            g = self.mu.wait(g).unwrap_or_else(|e| e.into_inner());
        }
        !g.finish
    }

    /// Run `f` on the queued states (while the workers are suspended:
    /// `DiskStateQueue.beginChkpt`).
    pub fn with_items<R>(&self, f: impl FnOnce(&VecDeque<T>) -> R) -> R {
        let g = lock(&self.inner);
        f(&g.q)
    }

    /// `resumeAll`.
    pub fn resume_all(&self) {
        let mut g = lock(&self.inner);
        g.stop = false;
        self.cv.notify_all();
    }
}

// ------------------------------------------------------------ trace

/// Bits of a trace index that hold the record's position in its worker's
/// trace; the worker id is stored above them (`TLCState.workerId`/`uid`).
/// Worker 0's indices are plain positions, as with a single worker.
pub(crate) const TRACE_WORKER_SHIFT: u32 = 48;
pub(crate) const TRACE_INDEX_MASK: u64 = (1 << TRACE_WORKER_SHIFT) - 1;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn queue_terminates_when_all_wait() {
        let q = std::sync::Arc::new(StateQueue::new(VecDeque::from(vec![1u32]), 2));
        let q2 = q.clone();
        let t = std::thread::spawn(move || {
            let mut n = 0;
            while let Some(x) = q2.dequeue() {
                n += x;
                if x < 5 {
                    q2.enqueue_all(&mut vec![x + 1]);
                }
            }
            q2.finish_all();
            n
        });
        let mut m = 0;
        while let Some(x) = q.dequeue() {
            m += x;
            if x < 5 {
                q.enqueue_all(&mut vec![x + 1]);
            }
        }
        q.finish_all();
        let n = t.join().unwrap();
        assert_eq!(n + m, 1 + 2 + 3 + 4 + 5);
    }

    #[test]
    fn shards_insert() {
        let s = FpShards::from_set(FpSet::default());
        assert!(s.insert(1 << 45));
        assert!(!s.insert(1 << 45));
        assert!(s.insert(7));
        assert_eq!(s.len(), 2);
        assert!(s.contains(7));
    }
}

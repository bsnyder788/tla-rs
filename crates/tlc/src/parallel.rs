//! Shared structures of breadth-first model checking with several workers:
//! the state queue (`tlc2.tool.queue.StateQueue`), the concurrent
//! fingerprint set (`tlc2.tool.fp.FPSet`, see [`crate::fpset`]) and the per-worker trace files
//! (`ConcurrentTLCTrace` / `Worker.writeState`).
//!
//! With a single worker the checker keeps using its plain (unsynchronized)
//! structures; these are only built when `-workers` is greater than one.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard, TryLockError};

/// Lock `m` (ignoring poisoning). The workers' critical sections are short,
/// so spin briefly before blocking: a blocked thread goes to sleep in the
/// kernel (macOS's mutexes barely spin), and waking it costs far more than
/// the wait.
pub(crate) fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    let mut backoff = 1u32;
    while backoff <= LOCK_SPIN_MAX {
        match m.try_lock() {
            Ok(g) => return g,
            Err(TryLockError::Poisoned(e)) => return e.into_inner(),
            Err(TryLockError::WouldBlock) => {
                for _ in 0..backoff {
                    std::hint::spin_loop();
                }
                backoff *= 2;
            }
        }
    }
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Spin iterations of [`lock`]'s last attempt (about 2 * LOCK_SPIN_MAX in all).
const LOCK_SPIN_MAX: u32 = 256;

/// A value on its own cache line (avoids false sharing of per-worker data).
#[repr(align(128))]
#[derive(Default)]
pub(crate) struct Padded<T>(pub T);

// ------------------------------------------------------------ fingerprints

pub(crate) use crate::fpset::FpShards;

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
            if n == 1 {
                self.cv.notify_one();
            } else {
                self.cv.notify_all();
            }
        }
    }

    /// Push `push` into the queue and dequeue up to `max` states into `out`
    /// under a single lock acquisition (avoids lock-unlock-lock when a
    /// worker's inbox drains).
    pub fn exchange_batch(&self, push: &mut Vec<T>, max: usize, out: &mut VecDeque<T>) -> bool {
        let mut g = lock(&self.inner);
        if !push.is_empty() {
            let n = push.len();
            g.q.extend(push.drain(..));
            self.len.fetch_add(n as u64, Ordering::Relaxed);
            if g.waiting > 0 && !g.stop {
                if n == 1 {
                    self.cv.notify_one();
                } else {
                    self.cv.notify_all();
                }
            }
        }
        let (mut g, avail) = self.wait_avail(g);
        if !avail {
            return false;
        }
        let n = (g.q.len() / (2 * self.workers)).clamp(1, max.max(1));
        out.extend(g.q.drain(..n));
        self.len.fetch_sub(n as u64, Ordering::Relaxed);
        true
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
}

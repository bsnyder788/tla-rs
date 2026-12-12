//! Shared structures of breadth-first model checking with several workers:
//! the state queue (`tlc2.tool.queue.StateQueue`), the concurrent
//! fingerprint set (`tlc2.tool.fp.FPSet`, see [`crate::fpset`]) and the per-worker trace files
//! (`ConcurrentTLCTrace` / `Worker.writeState`).
//!
//! With a single worker the checker keeps using its plain (unsynchronized)
//! structures; these are only built when `-workers` is greater than one.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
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
    /// Takes by returning workers while others waited, since a woken
    /// worker last took states (see [`StateQueue::take`]).
    starved: u32,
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
    /// Mirror of `QueueInner::waiting` (readable without the lock).
    idle: AtomicUsize,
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
                starved: 0,
            }),
            cv: Condvar::new(),
            mu: Condvar::new(),
            workers,
            len: AtomicU64::new(len),
            idle: AtomicUsize::new(0),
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
    /// worker's inbox drains). See [`Self::take`] for the hand-off to
    /// waiting workers.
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
        self.take(g, max, out)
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
        self.take(lock(&self.inner), max, out)
    }

    /// True while some worker waits for a state (read without the lock; a
    /// hint for flushing successors early, like Java's per-successor
    /// `sEnqueue`).
    #[inline]
    pub fn has_waiting(&self) -> bool {
        self.idle.load(Ordering::Relaxed) != 0
    }

    /// `sDequeue(cnt)` with `isAvail`: wait for states and move a share of
    /// them into `out`; false once the search is finished (every worker
    /// waits on an empty queue, or `finishAll`).
    ///
    /// Java's workers `sEnqueue` each successor as soon as it is generated,
    /// so a waiting worker woken by it gets to run while its producer is
    /// still busy. Here a worker pushes its successors and dequeues again
    /// under one lock, and would always take back the states it just pushed
    /// (with a one-state frontier the woken workers would never get any,
    /// e.g. Github866 runs forever). So once returning workers have taken
    /// states [`MAX_STARVED`] times while others waited, a returning worker
    /// leaves one state for each waiting worker (which was notified when
    /// the states were enqueued) and waits itself if nothing remains; a
    /// worker that has been woken takes states unconditionally (and resets
    /// the count), so states are always consumed. (Handing over every state
    /// would cost a thread wake-up per state on a narrow frontier.)
    fn take<'a>(
        &'a self,
        mut g: MutexGuard<'a, QueueInner<T>>,
        max: usize,
        out: &mut VecDeque<T>,
    ) -> bool {
        if g.finish {
            return false;
        }
        let mut woken = false;
        loop {
            if !g.stop && !g.q.is_empty() {
                let len = g.q.len();
                let avail = if woken {
                    g.starved = 0;
                    len
                } else if g.waiting == 0 {
                    len
                } else if g.starved < MAX_STARVED {
                    g.starved += 1;
                    len
                } else {
                    len.saturating_sub(g.waiting)
                };
                if avail > 0 {
                    let n = (len / (2 * self.workers)).clamp(1, max.max(1)).min(avail);
                    out.extend(g.q.drain(..n));
                    self.len.fetch_sub(n as u64, Ordering::Relaxed);
                    return true;
                }
                // Everything is left to the waiting workers; make sure they
                // are awake (cold: only with a frontier narrower than the
                // number of workers).
                self.cv.notify_all();
            }
            g.waiting += 1;
            self.idle.store(g.waiting, Ordering::Relaxed);
            if g.waiting >= self.workers {
                // The last worker to wait notices that all others wait: the
                // search is complete if the queue is empty.
                if g.q.is_empty() {
                    g.waiting -= 1;
                    self.idle.store(g.waiting, Ordering::Relaxed);
                    return false;
                }
                self.mu.notify_all();
            }
            g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner());
            g.waiting -= 1;
            self.idle.store(g.waiting, Ordering::Relaxed);
            if g.finish {
                return false;
            }
            woken = true;
        }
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

/// How many times returning workers may take states while other workers
/// wait before they have to leave states to the waiting ones.
const MAX_STARVED: u32 = 64;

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
    /// A one-state frontier: each worker pushes its single successor and
    /// dequeues again in one `exchange_batch`. The waiting worker must get
    /// states (Github866), and the search must end once the chain ends.
    #[test]
    fn exchange_hands_single_state_to_waiting_worker() {
        use std::sync::atomic::AtomicBool;
        use std::sync::Arc;
        const WORKERS: usize = 4;
        let q = Arc::new(StateQueue::new(VecDeque::from(vec![0u32]), WORKERS));
        let seen: Arc<Vec<AtomicBool>> =
            Arc::new((0..WORKERS).map(|_| AtomicBool::new(false)).collect());
        let handles: Vec<_> = (0..WORKERS)
            .map(|w| {
                let (q, seen) = (q.clone(), seen.clone());
                std::thread::spawn(move || {
                    let (mut push, mut inbox, mut n) = (Vec::new(), VecDeque::new(), 0u32);
                    while q.exchange_batch(&mut push, 64, &mut inbox) {
                        while let Some(x) = inbox.pop_front() {
                            n += 1;
                            seen[w].store(true, Ordering::SeqCst);
                            // Keep going until every worker got a state
                            // (bounded, so a starving queue fails instead
                            // of hanging).
                            if x < 1_000_000 && !seen.iter().all(|s| s.load(Ordering::SeqCst)) {
                                push.push(x + 1);
                            }
                        }
                    }
                    q.finish_all();
                    n
                })
            })
            .collect();
        let total: u32 = handles.into_iter().map(|h| h.join().unwrap()).sum();
        assert!(seen.iter().all(|s| s.load(Ordering::SeqCst)));
        assert!(total < 1_000_000, "{}", total);
        assert_eq!(q.len(), 0);
    }
}

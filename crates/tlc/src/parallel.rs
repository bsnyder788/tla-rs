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
    /// Those of `waiting` that found the queue empty and have not got a
    /// state since (they wait on `StateQueue::cv`; the others, which left
    /// states to them or were suspended, on `StateQueue::cv_idle`).
    hungry: usize,
    /// `notify_one`s on `cv` not yet consumed by a hungry worker.
    signaled: usize,
    /// Workers that have not called [`StateQueue::start`] yet: states are
    /// left to them as to hungry workers.
    unstarted: usize,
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
    /// Hungry workers wait here for states (`StateQueue.this`).
    cv: Condvar,
    /// The other waiting workers (see [`Self::take`]).
    cv_idle: Condvar,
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
                hungry: 0,
                signaled: 0,
                unstarted: workers,
                finish: false,
                stop: false,
                starved: 0,
            }),
            cv: Condvar::new(),
            cv_idle: Condvar::new(),
            mu: Condvar::new(),
            workers,
            len: AtomicU64::new(len),
            idle: AtomicUsize::new(0),
        }
    }

    pub fn len(&self) -> u64 {
        self.len.load(Ordering::Relaxed)
    }

    /// A worker is about to dequeue its first states. Until all workers
    /// have started, states are left to them (the others wait), as if they
    /// waited for states (Java's workers are all created before they start,
    /// and its first states take long enough to explore that the others
    /// are waiting; a worker that starts early would explore alone).
    pub fn start(&self) {
        let mut g = lock(&self.inner);
        g.unstarted = g.unstarted.saturating_sub(1);
        if g.unstarted == 0 && !g.stop {
            self.signal_hungry(&mut g);
        }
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
            self.wake(&mut g);
        }
    }

    /// States were enqueued while workers wait (cold: a narrow frontier).
    /// Hungry workers get one state each, right away (Java's `sEnqueue`
    /// notifies the waiting workers, which run while the producer goes on);
    /// the others are woken once there are more states than the producer
    /// takes back (one with a narrow frontier), so that they help with a
    /// widening frontier without a wake-up per state on a chain.
    #[cold]
    fn wake(&self, g: &mut QueueInner<T>) {
        self.signal_hungry(g);
        if g.waiting > g.hungry && g.q.len().saturating_sub(g.hungry + g.unstarted) >= 2 {
            self.cv_idle.notify_all();
        }
    }

    /// Wake a hungry worker for each state, up to the number of hungry ones.
    fn signal_hungry(&self, g: &mut QueueInner<T>) {
        let want = g.hungry.min(g.q.len());
        while g.signaled < want {
            self.cv.notify_one();
            g.signaled += 1;
        }
    }

    /// Push `push` into the queue and dequeue up to `max` states into `out`
    /// under a single lock acquisition (avoids lock-unlock-lock when a
    /// worker's inbox drains). `flushed`: the worker already enqueued
    /// successors of its last batch. See [`Self::take`] for the hand-off to
    /// waiting workers.
    pub fn exchange_batch(
        &self,
        push: &mut Vec<T>,
        flushed: bool,
        max: usize,
        out: &mut VecDeque<T>,
    ) -> bool {
        let mut g = lock(&self.inner);
        let pushed = flushed || !push.is_empty();
        if !push.is_empty() {
            let n = push.len();
            g.q.extend(push.drain(..));
            self.len.fetch_add(n as u64, Ordering::Relaxed);
            if g.waiting > 0 && !g.stop {
                self.wake(&mut g);
            }
        }
        self.take(g, max, out, pushed)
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
        self.take(lock(&self.inner), max, out, false)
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
    /// e.g. Github866 runs forever). So:
    /// - a returning worker leaves one state for each *hungry* worker (one
    ///   that found the queue empty and has not got a state since), which
    ///   is woken for it, and waits itself if nothing remains: the hand-off
    ///   of Java's `StateQueue`;
    /// - the workers that wait because they left their own successors to
    ///   others (`pushed`) are woken when the frontier widens (see [`Self::wake`]), or else after
    ///   returning workers took states [`MAX_STARVED`] times (a hand-off
    ///   per state would cost a thread wake-up per state on a chain);
    /// - a worker that has been woken takes states unconditionally (and
    ///   resets the count), so states are always consumed.
    fn take<'a>(
        &'a self,
        mut g: MutexGuard<'a, QueueInner<T>>,
        max: usize,
        out: &mut VecDeque<T>,
        pushed: bool,
    ) -> bool {
        if g.finish {
            return false;
        }
        let mut woken = false;
        // Wants a state as soon as one is available: it did not just push
        // states (e.g. a worker that starts, or found no successors), or
        // found the queue empty in this call. A worker that left its own
        // successors and finds nothing after being woken stays on
        // `cv_idle`, so that the losers of a wake-up do not force a
        // hand-off per state.
        let mut hungry = !pushed;
        loop {
            if !g.stop && g.q.is_empty() && !woken {
                hungry = true;
            }
            if !g.stop && !g.q.is_empty() {
                let len = g.q.len();
                let avail = if woken {
                    g.starved = 0;
                    len
                } else if g.waiting == 0 && g.unstarted == 0 {
                    len
                } else if g.hungry + g.unstarted > 0 {
                    len.saturating_sub(g.hungry + g.unstarted)
                } else if g.starved < MAX_STARVED {
                    g.starved += 1;
                    len
                } else {
                    len.saturating_sub(g.waiting)
                };
                if avail < len {
                    // Cold: states are left to waiting workers.
                    if g.hungry + g.unstarted > 0 {
                        self.signal_hungry(&mut g);
                    } else {
                        self.cv_idle.notify_all();
                    }
                }
                if avail > 0 {
                    let n = (len / (2 * self.workers)).clamp(1, max.max(1)).min(avail);
                    out.extend(g.q.drain(..n));
                    self.len.fetch_sub(n as u64, Ordering::Relaxed);
                    return true;
                }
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
                if !g.stop && g.hungry == 0 {
                    // Never all asleep with states queued (with hungry
                    // workers, one of them was signaled above or is about
                    // to run; this is only a safety net).
                    self.cv_idle.notify_all();
                }
            }
            if hungry {
                g.hungry += 1;
                g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner());
                g.hungry -= 1;
                g.signaled = g.signaled.saturating_sub(1);
            } else {
                g = self.cv_idle.wait(g).unwrap_or_else(|e| e.into_inner());
            }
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
        self.cv_idle.notify_all();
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
        self.cv_idle.notify_all();
    }
}

/// How many times returning workers may take states while workers that
/// left states to others wait, before they have to leave states to them.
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
            q2.start();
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
        q.start();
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
    /// dequeues again in one `exchange_batch`. As with Java's `StateQueue`,
    /// each successor goes to a worker that waits for a state (Github866),
    /// and the search ends once the chain ends.
    #[test]
    fn exchange_hands_single_state_to_waiting_worker() {
        use std::sync::atomic::AtomicBool;
        use std::sync::Arc;
        const WORKERS: usize = 4;
        let q = Arc::new(StateQueue::new(VecDeque::new(), WORKERS));
        let seen: Arc<Vec<AtomicBool>> =
            Arc::new((0..WORKERS).map(|_| AtomicBool::new(false)).collect());
        let all_seen = |seen: &[AtomicBool]| seen.iter().all(|s| s.load(Ordering::SeqCst));
        let spawn = |w: usize, mut push: Vec<u32>| {
            let (q, seen) = (q.clone(), seen.clone());
            std::thread::spawn(move || {
                let (mut inbox, mut n) = (VecDeque::new(), 0u32);
                q.start();
                if !push.is_empty() {
                    // The initial state, explored before the queue is used.
                    n += 1;
                    seen[w].store(true, Ordering::SeqCst);
                }
                while q.exchange_batch(&mut push, false, 64, &mut inbox) {
                    while let Some(x) = inbox.pop_front() {
                        n += 1;
                        seen[w].store(true, Ordering::SeqCst);
                        // Keep going until every worker got a state
                        // (bounded, so a starving queue fails instead of
                        // hanging).
                        if x < 1_000_000 && !all_seen(&seen) {
                            push.push(x + 1);
                        }
                    }
                }
                q.finish_all();
                n
            })
        };
        // The other workers wait on the empty queue first.
        let mut handles: Vec<_> = (1..WORKERS).map(|w| spawn(w, Vec::new())).collect();
        while q.idle.load(Ordering::SeqCst) < WORKERS - 1 {
            std::thread::yield_now();
        }
        handles.push(spawn(0, vec![1]));
        let total: u32 = handles.into_iter().map(|h| h.join().unwrap()).sum();
        assert!(all_seen(&seen));
        // One state per worker: the hand-off is immediate.
        assert_eq!(total as usize, WORKERS);
        assert_eq!(q.len(), 0);
    }
}

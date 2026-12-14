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

/// Test seam of the state queue: the port of Java's
/// `IStateQueue.Factory.sq`, through which unit tests (Github971*Test)
/// replace TLC's state queue with one that blocks a worker to force a thread
/// interleaving. While a hook is installed, the workers of a run with
/// several workers dequeue one state at a time (calling [`QueueHook::s_dequeue`]
/// first, like Java's `sDequeue()`) and enqueue every new successor as soon
/// as it is found (then call [`QueueHook::s_enqueue`], like Java's
/// `sEnqueue(state)`). Without a hook (always outside of tests) nothing
/// changes.
pub trait QueueHook: Send + Sync {
    /// A worker is about to take a state from the queue (`sDequeue()`).
    fn s_dequeue(&self);
    /// A worker enqueued a new state (`sEnqueue(state)`, after the state is
    /// in the queue); `lookup` gives the value of a variable of the state
    /// (`state.lookup(name)`). May block the worker.
    fn s_enqueue(&self, lookup: &dyn Fn(&str) -> Option<crate::value::Value>);
}

static QUEUE_HOOK: Mutex<Option<std::sync::Arc<dyn QueueHook>>> = Mutex::new(None);

/// Install (or with `None` remove) the [`QueueHook`] of the next runs.
pub fn set_queue_hook(h: Option<std::sync::Arc<dyn QueueHook>>) {
    *lock(&QUEUE_HOOK) = h;
}

/// The installed [`QueueHook`], read once when a run's workers start.
pub(crate) fn queue_hook() -> Option<std::sync::Arc<dyn QueueHook>> {
    lock(&QUEUE_HOOK).clone()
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

    /// A worker's first dequeue (see [`Self::dequeue_batch`]). Until all
    /// workers have made it, states are left to them as to waiting workers,
    /// except that the `first` worker (worker 0) takes its states right
    /// away: Java's workers are all created, then started in order, and the
    /// first one explores the first states while the others start and wait
    /// (Java's first states take long enough); a worker that started early
    /// would explore alone, and another one than the first would change
    /// what `TLCGet("all")` shows, e.g. Github866's state counts.
    pub fn start(&self, first: bool, max: usize, out: &mut VecDeque<T>) -> bool {
        let mut g = lock(&self.inner);
        g.unstarted = g.unstarted.saturating_sub(1);
        if g.unstarted == 0 && !g.stop {
            self.signal_hungry(&mut g);
        }
        self.take(g, max, out, false, first)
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

    /// Wake a hungry worker for each state (but those left to workers that
    /// have not started), up to the number of hungry ones.
    fn signal_hungry(&self, g: &mut QueueInner<T>) {
        let want = g.hungry.min(g.q.len().saturating_sub(g.unstarted));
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
        self.take(g, max, out, pushed, false)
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
        self.take(lock(&self.inner), max, out, false, false)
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
    ///   others (`pushed`) are woken when the frontier widens (see
    ///   [`Self::wake`]), or else after returning workers took states
    ///   [`MAX_STARVED`] times (a hand-off per state would cost a thread
    ///   wake-up per state on a chain);
    /// - a worker that has been woken takes states unconditionally (and
    ///   resets the count), so states are always consumed.
    fn take<'a>(
        &'a self,
        mut g: MutexGuard<'a, QueueInner<T>>,
        max: usize,
        out: &mut VecDeque<T>,
        pushed: bool,
        first: bool,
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
                let avail = if woken || first {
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

    /// A worker of the tests: `step` explores a state and returns its
    /// successors.
    fn run_worker(
        q: &StateQueue<u32>,
        first: bool,
        max: usize,
        mut step: impl FnMut(u32) -> Vec<u32>,
    ) -> u32 {
        let (mut inbox, mut push, mut n) = (VecDeque::new(), Vec::new(), 0u32);
        let mut got = q.start(first, max, &mut inbox);
        while got {
            while let Some(x) = inbox.pop_front() {
                n += 1;
                push.extend(step(x));
            }
            got = q.exchange_batch(&mut push, false, max, &mut inbox);
        }
        q.finish_all();
        n
    }

    #[test]
    fn queue_terminates_when_all_wait() {
        let q = std::sync::Arc::new(StateQueue::new(VecDeque::from(vec![1u32]), 2));
        let succ = |x: u32| if x < 5 { vec![x + 1] } else { vec![] };
        let q2 = q.clone();
        let t = std::thread::spawn(move || run_worker(&q2, false, 1, succ));
        let m = run_worker(&q, true, 1, succ);
        let n = t.join().unwrap();
        assert_eq!(n + m, 5);
        assert_eq!(q.len(), 0);
    }

    /// A one-state frontier: each worker pushes its single successor and
    /// dequeues again in one `exchange_batch`. As with Java's `StateQueue`,
    /// worker 0 explores the initial state and each successor goes to a
    /// worker that waits for a state (Github866), whatever order the
    /// workers start in, and the search ends once the chain ends.
    #[test]
    fn exchange_hands_single_state_to_waiting_worker() {
        use std::sync::atomic::AtomicBool;
        use std::sync::Arc;
        const WORKERS: usize = 4;
        for round in 0..20 {
            let q = Arc::new(StateQueue::new(VecDeque::from(vec![0u32]), WORKERS));
            let seen: Arc<Vec<AtomicBool>> =
                Arc::new((0..WORKERS).map(|_| AtomicBool::new(false)).collect());
            let wrong_first = Arc::new(AtomicBool::new(false));
            let mut order: Vec<usize> = (0..WORKERS).collect();
            order.rotate_left(round % WORKERS);
            let handles: Vec<_> = order
                .into_iter()
                .map(|w| {
                    let (q, seen, wrong_first) = (q.clone(), seen.clone(), wrong_first.clone());
                    std::thread::spawn(move || {
                        let n = run_worker(&q, w == 0, 64, |x| {
                            if x == 0 && w != 0 {
                                // (A panic here would leave the others
                                // waiting.)
                                wrong_first.store(true, Ordering::SeqCst);
                            }
                            seen[w].store(true, Ordering::SeqCst);
                            // Keep going until every worker got a state
                            // (bounded, so a starving queue fails instead of
                            // hanging).
                            let all = seen.iter().all(|s| s.load(Ordering::SeqCst));
                            if x < 1_000_000 && !all {
                                vec![x + 1]
                            } else {
                                vec![]
                            }
                        });
                        (w, n)
                    })
                })
                .collect();
            for h in handles {
                let (w, n) = h.join().unwrap();
                // One state per worker: the hand-off is immediate.
                assert_eq!(n, 1, "round {}: worker {} explored {} states", round, w, n);
            }
            assert!(
                !wrong_first.load(Ordering::SeqCst),
                "round {}: the initial state goes to worker 0",
                round
            );
            assert_eq!(q.len(), 0);
        }
    }
}

//! The lock-free fingerprint set shared by the workers (the port's counterpart
//! of `tlc2.tool.fp.OffHeapDiskFPSet`'s in-memory table).
//!
//! Fingerprints are spread over shards; each shard is an open-addressing
//! table of `AtomicU64` slots with linear probing. A slot is written at most
//! once, from `EMPTY` to a fingerprint (compare-and-swap), so lookups need no
//! lock and only inserts of new fingerprints write shared memory.
//!
//! Growing a shard: the thread whose insert takes the shard over its load
//! factor freezes the table, turning every `EMPTY` slot into `FROZEN` (with
//! the same compare-and-swap inserts use), copies its fingerprints into a
//! table twice the size and publishes it. Since a fingerprint is always
//! placed in the first empty slot of its probe sequence, an insert that runs
//! into a `FROZEN` slot knows its fingerprint is not in the old table and
//! retries in the new one once it is published; every fingerprint inserted
//! before the freeze reached the slot is copied.
//!
//! Replaced tables may still be read by threads that loaded the old pointer.
//! Every thread has a sequence number of its own (odd while it is inside a set
//! operation, see [`pin`]); a replaced table is freed once each thread that
//! was inside an operation when it was replaced has left it. Nobody waits for
//! that: the check runs when a later table is replaced, and on drop.
//!
//! The values `EMPTY` and `FROZEN` themselves are kept in flags of their own.

use std::alloc::{alloc_zeroed, dealloc, Layout};
use std::cell::Cell;
use std::sync::atomic::{fence, AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering::*};
use std::sync::Mutex;

use crate::parallel::{lock, Padded};

/// log2 of the number of shards.
const SHARD_BITS: u32 = 8;
/// log2 of a shard's initial number of slots.
const MIN_LOG_CAP: u32 = 9;
const EMPTY: u64 = 0;
const FROZEN: u64 = u64::MAX;

/// A shard grows when more than `cap * LOAD_NUM / LOAD_DEN` slots are used.
const LOAD_NUM: usize = 7;
const LOAD_DEN: usize = 10;

// ------------------------------------------------------------ tables

struct Table {
    log_cap: u32,
    slots: *mut AtomicU64,
}

enum Put {
    New,
    Present,
    /// The table is being replaced (or is full, which means a grow is due).
    Frozen,
}

impl Table {
    fn new(log_cap: u32) -> *mut Table {
        let layout = Self::layout(log_cap);
        // Zeroed memory is all `EMPTY` slots (and pages the OS hands out
        // lazily).
        let slots = unsafe { alloc_zeroed(layout) } as *mut AtomicU64;
        if slots.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        Box::into_raw(Box::new(Table { log_cap, slots }))
    }

    fn layout(log_cap: u32) -> Layout {
        Layout::array::<AtomicU64>(1usize << log_cap)
            .and_then(|l| l.align_to(128))
            .expect("fingerprint table size")
    }

    /// Free a table made by [`Table::new`].
    unsafe fn free(t: *mut Table) {
        let t = unsafe { Box::from_raw(t) };
        unsafe { dealloc(t.slots as *mut u8, Self::layout(t.log_cap)) };
    }

    #[inline]
    fn cap(&self) -> usize {
        1 << self.log_cap
    }

    #[inline]
    fn threshold(&self) -> usize {
        self.cap() / LOAD_DEN * LOAD_NUM
    }

    #[inline]
    fn slot(&self, i: usize) -> &AtomicU64 {
        debug_assert!(i < self.cap());
        unsafe { &*self.slots.add(i) }
    }

    #[inline]
    fn home(&self, fp: u64) -> usize {
        (fp.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - self.log_cap)) as usize
    }

    #[inline]
    fn put(&self, fp: u64) -> Put {
        let mask = self.cap() - 1;
        let mut i = self.home(fp);
        for _ in 0..self.cap() {
            let s = self.slot(i);
            let mut v = s.load(Relaxed);
            if v == EMPTY {
                match s.compare_exchange(EMPTY, fp, Relaxed, Relaxed) {
                    Ok(_) => return Put::New,
                    Err(w) => v = w,
                }
            }
            if v == fp {
                return Put::Present;
            }
            if v == FROZEN {
                return Put::Frozen;
            }
            i = (i + 1) & mask;
        }
        Put::Frozen
    }

    #[inline]
    fn contains(&self, fp: u64) -> bool {
        let mask = self.cap() - 1;
        let mut i = self.home(fp);
        for _ in 0..self.cap() {
            match self.slot(i).load(Relaxed) {
                v if v == fp => return true,
                EMPTY | FROZEN => return false,
                _ => i = (i + 1) & mask,
            }
        }
        false
    }

    /// Insert into a table no other thread can see yet.
    fn put_private(&self, fp: u64) {
        let mask = self.cap() - 1;
        let mut i = self.home(fp);
        loop {
            let s = self.slot(i);
            if s.load(Relaxed) == EMPTY {
                s.store(fp, Relaxed);
                return;
            }
            i = (i + 1) & mask;
        }
    }

    fn for_each(&self, mut f: impl FnMut(u64)) {
        for i in 0..self.cap() {
            match self.slot(i).load(Relaxed) {
                EMPTY | FROZEN => {}
                v => f(v),
            }
        }
    }
}

/// The smallest table size whose load-factor threshold leaves room for `n`
/// fingerprints at half the threshold.
fn log_cap_for(n: usize) -> u32 {
    let mut l = MIN_LOG_CAP;
    while ((1usize << l) / LOAD_DEN * LOAD_NUM) / 2 < n {
        l += 1;
    }
    l
}

// ------------------------------------------------------------ pinning

/// A thread's sequence number: odd while the thread is inside a set operation.
struct PinSlot {
    seq: AtomicUsize,
    in_use: AtomicBool,
}

/// The pin slots of all threads that used a set (slots of finished threads
/// are reused).
static PINS: Mutex<Vec<&'static Padded<PinSlot>>> = Mutex::new(Vec::new());

fn acquire_slot() -> &'static PinSlot {
    let mut pins = lock(&PINS);
    for p in pins.iter() {
        if p.0
            .in_use
            .compare_exchange(false, true, Relaxed, Relaxed)
            .is_ok()
        {
            return &p.0;
        }
    }
    let p: &'static Padded<PinSlot> = Box::leak(Box::new(Padded(PinSlot {
        seq: AtomicUsize::new(0),
        in_use: AtomicBool::new(true),
    })));
    pins.push(p);
    &p.0
}

/// Releases the thread's pin slot when the thread ends.
struct ThreadSlot(Cell<Option<&'static PinSlot>>);

impl Drop for ThreadSlot {
    fn drop(&mut self) {
        if let Some(s) = self.0.get() {
            s.in_use.store(false, Release);
        }
    }
}

thread_local! {
    static MY_SLOT: ThreadSlot = const { ThreadSlot(Cell::new(None)) };
}

/// Inside a set operation: tables loaded while a `Pin` lives are not freed.
/// Reentrant: a nested `pin()` while already pinned is a no-op.
pub(crate) struct Pin {
    slot: &'static PinSlot,
    /// The slot was taken for this pin only (thread-local storage is gone).
    temporary: bool,
    /// False if this `Pin` was created while already pinned on this thread.
    active: bool,
}

#[inline]
pub(crate) fn pin() -> Pin {
    let (slot, temporary) = MY_SLOT
        .try_with(|m| match m.0.get() {
            Some(s) => s,
            None => {
                let s = acquire_slot();
                m.0.set(Some(s));
                s
            }
        })
        .map(|s| (s, false))
        .unwrap_or_else(|_| (acquire_slot(), true));
    let seq = slot.seq.load(Relaxed);
    if seq % 2 == 1 {
        return Pin {
            slot,
            temporary: false,
            active: false,
        };
    }
    slot.seq.store(seq.wrapping_add(1), Relaxed);
    // Pairs with the fence in `Shard::grow`: either the grower sees this
    // thread as pinned, or this thread sees the new table.
    fence(SeqCst);
    Pin {
        slot,
        temporary,
        active: true,
    }
}

impl Drop for Pin {
    #[inline]
    fn drop(&mut self) {
        if !self.active {
            return;
        }
        let seq = self.slot.seq.load(Relaxed);
        self.slot.seq.store(seq.wrapping_add(1), Release);
        if self.temporary {
            self.slot.in_use.store(false, Release);
        }
    }
}

/// A replaced table and the pinned threads that may still read it.
struct Retired {
    table: *mut Table,
    pinned: Vec<(&'static PinSlot, usize)>,
}

impl Retired {
    fn freeable(&self) -> bool {
        self.pinned.iter().all(|(s, seq)| s.seq.load(Acquire) != *seq)
    }
}

// ------------------------------------------------------------ the set

struct Shard {
    table: Padded<AtomicPtr<Table>>,
    /// Fingerprints in the shard (written on new inserts only, so on a cache
    /// line apart from `table`, which every operation reads).
    count: Padded<AtomicUsize>,
    growing: AtomicBool,
}

/// The set of seen fingerprints (`FPSet`), safe to use from many threads.
pub(crate) struct FpShards {
    shards: Box<[Shard]>,
    /// Whether `EMPTY` / `FROZEN` are in the set.
    special: [AtomicBool; 2],
    retired: Mutex<Vec<Retired>>,
}

// The raw table pointers are owned by the set and accessed atomically.
unsafe impl Send for FpShards {}
unsafe impl Sync for FpShards {}

impl FpShards {
    pub fn new() -> FpShards {
        Self::with_capacity(0)
    }

    fn with_capacity(n: usize) -> FpShards {
        let log_cap = log_cap_for(n >> SHARD_BITS);
        FpShards {
            shards: (0..1usize << SHARD_BITS)
                .map(|_| Shard {
                    table: Padded(AtomicPtr::new(Table::new(log_cap))),
                    count: Padded(AtomicUsize::new(0)),
                    growing: AtomicBool::new(false),
                })
                .collect(),
            special: [AtomicBool::new(false), AtomicBool::new(false)],
            retired: Mutex::new(Vec::new()),
        }
    }

    /// The fingerprints of `set`.
    pub fn from_set<I: IntoIterator<Item = u64>>(set: I) -> FpShards
    where
        I::IntoIter: ExactSizeIterator,
    {
        let it = set.into_iter();
        let s = Self::with_capacity(it.len());
        for fp in it {
            s.insert(fp);
        }
        s
    }

    #[inline]
    fn shard(&self, fp: u64) -> &Shard {
        &self.shards[((fp >> 40) & ((1 << SHARD_BITS) - 1)) as usize]
    }

    #[inline]
    fn special_flag(fp: u64) -> Option<usize> {
        match fp {
            EMPTY => Some(0),
            FROZEN => Some(1),
            _ => None,
        }
    }

    /// `FPSet.put`: true if `fp` was not in the set.
    #[inline]
    pub fn insert(&self, fp: u64) -> bool {
        let _pin = pin();
        // SAFETY: `_pin` keeps tables alive for the duration of this call.
        unsafe { self.insert_pinned(fp) }
    }

    /// Like [`Self::insert`], when the caller already holds a [`Pin`] on this
    /// thread (avoids a per-insert `fence(SeqCst)` and TLS lookup).
    ///
    /// # Safety
    /// The calling thread must hold a live [`Pin`] for the entire call.
    #[inline]
    pub(crate) unsafe fn insert_pinned(&self, fp: u64) -> bool {
        if let Some(k) = Self::special_flag(fp) {
            return !self.special[k].load(Acquire) && !self.special[k].swap(true, AcqRel);
        }
        let sh = self.shard(fp);
        let mut t = sh.table.0.load(Acquire);
        loop {
            let tr = unsafe { &*t };
            match tr.put(fp) {
                Put::Present => return false,
                Put::New => {
                    let n = sh.count.0.fetch_add(1, Relaxed) + 1;
                    if n > tr.threshold() {
                        self.grow(sh);
                    }
                    return true;
                }
                Put::Frozen => {
                    // Wait for the grower to publish the new table.
                    let mut spins = 0u32;
                    loop {
                        let t2 = sh.table.0.load(Acquire);
                        if t2 != t {
                            t = t2;
                            break;
                        }
                        spins += 1;
                        if spins < 64 {
                            std::hint::spin_loop();
                        } else {
                            std::thread::yield_now();
                        }
                    }
                }
            }
        }
    }

    pub fn contains(&self, fp: u64) -> bool {
        if let Some(k) = Self::special_flag(fp) {
            return self.special[k].load(Acquire);
        }
        let sh = self.shard(fp);
        let _pin = pin();
        unsafe { &*sh.table.0.load(Acquire) }.contains(fp)
    }

    pub fn len(&self) -> usize {
        self.shards
            .iter()
            .map(|s| s.count.0.load(Relaxed))
            .sum::<usize>()
            + self.special.iter().filter(|b| b.load(Relaxed)).count()
    }

    /// All fingerprints (for `FPSet.checkFPs` and checkpoints).
    pub fn all(&self) -> Vec<u64> {
        let mut out = Vec::with_capacity(self.len());
        for (k, &fp) in [EMPTY, FROZEN].iter().enumerate() {
            if self.special[k].load(Acquire) {
                out.push(fp);
            }
        }
        let _pin = pin();
        for sh in self.shards.iter() {
            unsafe { &*sh.table.0.load(Acquire) }.for_each(|fp| out.push(fp));
        }
        out
    }

    /// Replace the shard's table by a larger one while it is over its load
    /// factor. Called while pinned.
    #[cold]
    fn grow(&self, sh: &Shard) {
        // Orders the caller's `count.fetch_add(1, Relaxed)` before reading
        // `growing` (pairs with `growing.store(false, SeqCst)` + `count.load(SeqCst)`).
        fence(SeqCst);
        loop {
            if sh
                .growing
                .compare_exchange(false, true, SeqCst, SeqCst)
                .is_err()
            {
                // The holder re-checks the count after it is done.
                return;
            }
            let old = sh.table.0.load(Acquire);
            let or = unsafe { &*old };
            let n = sh.count.0.load(Relaxed);
            if n > or.threshold() {
                let new = Table::new(log_cap_for(n).max(or.log_cap + 1));
                let nr = unsafe { &*new };
                for i in 0..or.cap() {
                    let s = or.slot(i);
                    let mut v = s.load(Relaxed);
                    if v == EMPTY {
                        match s.compare_exchange(EMPTY, FROZEN, Relaxed, Relaxed) {
                            Ok(_) => continue,
                            Err(w) => v = w,
                        }
                    }
                    nr.put_private(v);
                }
                sh.table.0.store(new, Release);
                // Pairs with the fence in `pin`.
                fence(SeqCst);
                self.retire(old);
            }
            sh.growing.store(false, SeqCst);
            // An insert may have taken the new table over its threshold
            // while the flag was held.
            let t = unsafe { &*sh.table.0.load(Acquire) };
            if sh.count.0.load(SeqCst) <= t.threshold() {
                return;
            }
        }
    }

    /// Free `table` once no thread can be reading it; free earlier tables
    /// that have become unreachable.
    fn retire(&self, table: *mut Table) {
        let pinned: Vec<(&'static PinSlot, usize)> = lock(&PINS)
            .iter()
            .filter_map(|p| {
                let seq = p.0.seq.load(Relaxed);
                (seq % 2 == 1).then_some((&p.0, seq))
            })
            .collect();
        let mut retired = lock(&self.retired);
        retired.push(Retired { table, pinned });
        retired.retain(|r| {
            if r.freeable() {
                unsafe { Table::free(r.table) };
                false
            } else {
                true
            }
        });
    }
}

impl Default for FpShards {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for FpShards {
    fn drop(&mut self) {
        // `&mut self`: no operation is in progress.
        for sh in self.shards.iter() {
            unsafe { Table::free(sh.table.0.load(Relaxed)) };
        }
        for r in lock(&self.retired).drain(..) {
            unsafe { Table::free(r.table) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn insert_contains_len() {
        let s = FpShards::new();
        assert!(s.insert(1 << 45));
        assert!(!s.insert(1 << 45));
        assert!(s.insert(7));
        assert!(s.insert(EMPTY));
        assert!(!s.insert(EMPTY));
        assert!(s.insert(FROZEN));
        assert_eq!(s.len(), 4);
        assert!(s.contains(7) && s.contains(EMPTY) && s.contains(FROZEN));
        assert!(!s.contains(8));
        let mut all = s.all();
        all.sort_unstable();
        assert_eq!(all, vec![EMPTY, 7, 1 << 45, FROZEN]);
    }

    fn mix(x: u64) -> u64 {
        let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[test]
    fn grows() {
        let s = FpShards::new();
        for i in 0..200_000u64 {
            assert!(s.insert(mix(i)));
        }
        for i in 0..200_000u64 {
            assert!(!s.insert(mix(i)));
            assert!(s.contains(mix(i)));
            assert!(!s.contains(mix(i + 1_000_000)));
        }
        assert_eq!(s.len(), 200_000);
        assert_eq!(s.all().len(), 200_000);
        let t = FpShards::from_set(s.all());
        assert_eq!(t.len(), 200_000);
        assert!(t.contains(mix(5)));
    }

    /// Threads insert overlapping ranges while the shards grow: every
    /// fingerprint is reported new exactly once.
    #[test]
    fn concurrent_inserts_are_new_once() {
        const THREADS: u64 = 8;
        const N: u64 = 400_000;
        let s = Arc::new(FpShards::new());
        let news: Vec<u64> = (0..THREADS)
            .map(|t| {
                let s = s.clone();
                std::thread::spawn(move || {
                    let mut new = 0;
                    // Each thread covers all of 0..N, starting at its own offset.
                    for k in 0..N {
                        let i = (k + t * N / THREADS) % N;
                        if s.insert(mix(i)) {
                            new += 1;
                        }
                        if k % 7 == 0 {
                            assert!(s.contains(mix(i)));
                        }
                    }
                    new
                })
            })
            .collect::<Vec<_>>()
            .into_iter()
            .map(|h| h.join().unwrap())
            .collect();
        assert_eq!(news.iter().sum::<u64>(), N);
        assert_eq!(s.len() as u64, N);
        let mut all = s.all();
        all.sort_unstable();
        all.dedup();
        assert_eq!(all.len() as u64, N);
    }
}

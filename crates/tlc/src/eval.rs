//! Expression evaluator (port of `tlc2.tool.impl.Tool.eval*` and the builtin
//! modules in `tlc2.module`).

use crate::builtins::Bi;
use crate::compile::Spec;
use crate::ec;
use crate::ir::*;
use crate::value::*;
use crate::varc::VArc;
use std::sync::{Arc, Mutex, OnceLock};

// ------------------------------------------------------------------ env

const ENV_TAG_SLOTS: usize = 0b001;
const ENV_TAG_IMMORTAL: usize = 0b010;
const ENV_PTR_MASK: usize = !0b111;

/// Compact persistent environment (8-byte tagged pointer):
/// - `0`: empty environment.
/// - tag `0b000`: [`ValNode`] (32 bytes, single value binding — supports in-place
///   [`Env::replace_top`] mutation when uniquely owned in quantifier loops).
/// - tag `0b001`: [`SlotsNodeOf<K>`] (`K` in `1..=4`, multi-slot node for operator
///   calls, thunks, and LET definitions).
/// - bit `0b010`: immortal flag (e.g. `Action.env` — zero atomic refcount ops and
///   zero heap dereferences on `Clone`/`Drop`).
#[derive(Default)]
pub struct Env(usize);

impl std::fmt::Debug for Env {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Env({:#x})", self.0)
    }
}

impl Clone for Env {
    #[inline]
    fn clone(&self) -> Self {
        if self.0 != 0 && (self.0 & ENV_TAG_IMMORTAL) == 0 {
            let rc = (self.0 & ENV_PTR_MASK) as *const std::sync::atomic::AtomicUsize;
            unsafe { (*rc).fetch_add(1, std::sync::atomic::Ordering::Relaxed) };
        }
        Env(self.0)
    }
}

impl Drop for Env {
    #[inline]
    fn drop(&mut self) {
        if self.0 != 0 && (self.0 & ENV_TAG_IMMORTAL) == 0 {
            let rc = (self.0 & ENV_PTR_MASK) as *const std::sync::atomic::AtomicUsize;
            if unsafe { (*rc).fetch_sub(1, std::sync::atomic::Ordering::Release) } == 1 {
                drop_env_slow(self.0);
            }
        }
    }
}

/// Thin reference-counted handle to a `SlotsNode` (used by `Slot::Fwd`).
pub struct SlotsRef(usize);

impl std::fmt::Debug for SlotsRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SlotsRef({:#x})", self.0)
    }
}

impl SlotsRef {
    #[inline]
    unsafe fn from_raw_inc(raw: usize) -> Self {
        debug_assert!(raw != 0 && (raw & ENV_TAG_SLOTS) != 0);
        if (raw & ENV_TAG_IMMORTAL) == 0 {
            let rc = (raw & ENV_PTR_MASK) as *const std::sync::atomic::AtomicUsize;
            unsafe { (*rc).fetch_add(1, std::sync::atomic::Ordering::Relaxed) };
        }
        SlotsRef(raw)
    }

    #[inline]
    fn slot(&self, i: usize) -> &Slot {
        let base = (self.0 & ENV_PTR_MASK) as *const u8;
        unsafe {
            let len = (*base.cast::<SlotsHeader>()).len;
            debug_assert!(i < len);
            let slots = base.add(std::mem::size_of::<SlotsHeader>()).cast::<Slot>();
            &*slots.add(i)
        }
    }
}

impl Clone for SlotsRef {
    #[inline]
    fn clone(&self) -> Self {
        unsafe { Self::from_raw_inc(self.0) }
    }
}

impl Drop for SlotsRef {
    #[inline]
    fn drop(&mut self) {
        if (self.0 & ENV_TAG_IMMORTAL) == 0 {
            let rc = (self.0 & ENV_PTR_MASK) as *const std::sync::atomic::AtomicUsize;
            if unsafe { (*rc).fetch_sub(1, std::sync::atomic::Ordering::Release) } == 1 {
                drop_env_slow(self.0);
            }
        }
    }
}

#[repr(C)]
struct ValNode {
    rc: std::sync::atomic::AtomicUsize,
    next: Env,
    val: Value,
}

#[repr(C)]
struct SlotsHeader {
    rc: std::sync::atomic::AtomicUsize,
    next: Env,
    len: usize,
}

#[repr(C)]
struct SlotsNodeOf<const K: usize> {
    hdr: SlotsHeader,
    slots: [Slot; K],
}

#[cold]
#[inline(never)]
fn drop_env_slow(mut raw: usize) {
    // Iterative drop so deep Env chains cannot overflow the stack.
    loop {
        std::sync::atomic::fence(std::sync::atomic::Ordering::Acquire);
        let ptr = (raw & ENV_PTR_MASK) as *mut u8;
        let next = if (raw & ENV_TAG_SLOTS) == 0 {
            let mut node = unsafe { Box::from_raw(ptr.cast::<ValNode>()) };
            std::mem::replace(&mut node.next, Env(0))
        } else {
            let len = unsafe { (*ptr.cast::<SlotsHeader>()).len };
            match len {
                1 => {
                    let mut n = unsafe { Box::from_raw(ptr.cast::<SlotsNodeOf<1>>()) };
                    std::mem::replace(&mut n.hdr.next, Env(0))
                }
                2 => {
                    let mut n = unsafe { Box::from_raw(ptr.cast::<SlotsNodeOf<2>>()) };
                    std::mem::replace(&mut n.hdr.next, Env(0))
                }
                3 => {
                    let mut n = unsafe { Box::from_raw(ptr.cast::<SlotsNodeOf<3>>()) };
                    std::mem::replace(&mut n.hdr.next, Env(0))
                }
                4 => {
                    let mut n = unsafe { Box::from_raw(ptr.cast::<SlotsNodeOf<4>>()) };
                    std::mem::replace(&mut n.hdr.next, Env(0))
                }
                _ => unreachable!("invalid SlotsNode len"),
            }
        };
        let next_raw = next.0;
        std::mem::forget(next);
        if next_raw == 0 || (next_raw & ENV_TAG_IMMORTAL) != 0 {
            return;
        }
        let next_rc = (next_raw & ENV_PTR_MASK) as *const std::sync::atomic::AtomicUsize;
        if unsafe { (*next_rc).fetch_sub(1, std::sync::atomic::Ordering::Release) } != 1 {
            return;
        }
        raw = next_raw;
    }
}

#[derive(Debug)]
pub enum Slot {
    Val(Value),
    /// A lazily evaluated operator argument (TLC's `LazyValue`), stored inline
    /// in its environment node.
    Thunk(Thunk),
    /// j-th definition of a LET group (`defs`).
    Let(Arc<Vec<LetDef>>, usize, LetCache),
    /// The same argument as the `Thunk` slot it points to (node, index): an
    /// argument passed straight through to another operator, sharing its
    /// cache like a shared `LazyValue`. Never points at a `Fwd`.
    Fwd(SlotsRef, u32),
}

/// Borrowed view of a resolved environment slot (with `Fwd` already followed).
#[derive(Clone, Copy, Debug)]
pub enum SlotRef<'a> {
    Val(&'a Value),
    Thunk(&'a Thunk),
    Let(&'a Arc<Vec<LetDef>>, usize, &'a LetCache),
}

impl Slot {
    /// The slot, following a `Fwd` to the argument it shares.
    #[inline]
    pub fn resolved(&self) -> SlotRef<'_> {
        match self {
            Slot::Val(v) => SlotRef::Val(v),
            Slot::Thunk(t) => SlotRef::Thunk(t),
            Slot::Let(defs, j, cache) => SlotRef::Let(defs, *j, cache),
            Slot::Fwd(n, i) => match n.slot(*i as usize) {
                Slot::Val(v) => SlotRef::Val(v),
                Slot::Thunk(t) => SlotRef::Thunk(t),
                Slot::Let(defs, j, cache) => SlotRef::Let(defs, *j, cache),
                Slot::Fwd(..) => unreachable!("Fwd never points at Fwd"),
            },
        }
    }
}

#[derive(Debug)]
pub struct Thunk {
    pub ir: IrRef,
    pub env: Env,
    pub cache: OnceLock<Value>,
    /// The cost model of the call site (`LazyValue.cm`; coverage only).
    pub cm: u32,
}

const _: () = assert!(std::mem::size_of::<Env>() == 8);
const _: () = assert!(std::mem::size_of::<ValNode>() == 32);
const _: () = assert!(std::mem::size_of::<SlotsHeader>() == 24);
const _: () = assert!(std::mem::size_of::<Slot>() <= 56);
const _: () = assert!(std::mem::offset_of!(SlotsNodeOf<1>, slots) == 24);
const _: () = assert!(std::mem::align_of::<ValNode>() >= 8);
const _: () = assert!(std::mem::align_of::<SlotsNodeOf<1>>() >= 8);

/// The cached value of a LET definition, and the cost model of the LET
/// expression (`LazyValue.cm`; coverage only).
#[derive(Debug)]
pub struct LetCache {
    cell: OnceLock<Value>,
    pub cm: u32,
}

impl LetCache {
    pub fn new() -> Self {
        LetCache {
            cell: OnceLock::new(),
            cm: crate::coverage::NONE,
        }
    }
    #[inline]
    pub fn get(&self) -> Option<&Value> {
        self.cell.get()
    }
    #[inline]
    pub fn set(&self, v: Value) -> Result<(), Value> {
        self.cell.set(v)
    }
}

impl Default for LetCache {
    fn default() -> Self {
        Self::new()
    }
}

/// The current cost model if coverage is enabled.
#[inline]
fn cur_cm() -> u32 {
    if crate::coverage::on() {
        crate::coverage::cur()
    } else {
        crate::coverage::NONE
    }
}

impl Env {
    #[inline]
    pub fn empty() -> Env {
        Env(0)
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0 == 0
    }
    /// Mark this environment immortal so cloning/dropping it (and any clones
    /// derived from it, such as `Action.env` across workers) performs zero
    /// atomic refcount operations.
    pub fn make_immortal(&mut self) {
        if self.0 != 0 && (self.0 & ENV_TAG_IMMORTAL) == 0 {
            // `self` already owns 1 reference count; setting TAG_IMMORTAL
            // leaks that count so the node (and its `next` chain) stays alive
            // forever without any shared mutation.
            self.0 |= ENV_TAG_IMMORTAL;
        }
    }
    #[inline]
    pub fn push(&self, v: Value) -> Env {
        let p = Box::into_raw(Box::new(ValNode {
            rc: std::sync::atomic::AtomicUsize::new(1),
            next: self.clone(),
            val: v,
        }));
        Env(p as usize)
    }
    /// Replace the value in the top `ValNode` in place if uniquely owned (rc == 1),
    /// avoiding heap allocation and `next` refcount traffic across quantifier iterations.
    /// Falls back to allocating a fresh `ValNode` if a closure/thunk captured `self`.
    #[inline]
    pub fn replace_top(&mut self, v: Value) {
        debug_assert!(self.0 != 0 && (self.0 & ENV_TAG_SLOTS) == 0);
        if (self.0 & ENV_TAG_IMMORTAL) == 0 {
            let ptr = (self.0 & ENV_PTR_MASK) as *mut ValNode;
            if unsafe { (*ptr).rc.load(std::sync::atomic::Ordering::Acquire) } == 1 {
                unsafe { (*ptr).val = v };
                return;
            }
        }
        let next = unsafe { &*((self.0 & ENV_PTR_MASK) as *const ValNode) }
            .next
            .clone();
        *self = next.push(v);
    }
    #[inline]
    pub fn push_slot(&self, slot: Slot) -> Env {
        match slot {
            Slot::Val(v) => self.push(v),
            other => self.push_array([other]),
        }
    }
    /// Push `K` slots (`K` in `1..=4`, outermost first) as one node.
    #[inline]
    fn push_array<const K: usize>(&self, slots: [Slot; K]) -> Env {
        debug_assert!((1..=4).contains(&K));
        let p = Box::into_raw(Box::new(SlotsNodeOf {
            hdr: SlotsHeader {
                rc: std::sync::atomic::AtomicUsize::new(1),
                next: self.clone(),
                len: K,
            },
            slots,
        }));
        Env((p as usize) | ENV_TAG_SLOTS)
    }
    /// Push `slots` (outermost first) as one node (several nodes for long lists).
    pub fn push_slots(&self, mut slots: Vec<Slot>) -> Env {
        match slots.len() {
            0 => self.clone(),
            1 => self.push_slot(slots.pop().unwrap()),
            2 => {
                let b = slots.pop().unwrap();
                let a = slots.pop().unwrap();
                self.push_array([a, b])
            }
            3 => {
                let c = slots.pop().unwrap();
                let b = slots.pop().unwrap();
                let a = slots.pop().unwrap();
                self.push_array([a, b, c])
            }
            4 => {
                let d = slots.pop().unwrap();
                let c = slots.pop().unwrap();
                let b = slots.pop().unwrap();
                let a = slots.pop().unwrap();
                self.push_array([a, b, c, d])
            }
            _ => {
                let rest = slots.split_off(4);
                self.push_slots(slots).push_slots(rest)
            }
        }
    }
    /// Slot `k` (0 = innermost), following a `Fwd` to the argument it shares.
    #[inline]
    pub fn resolved(&self, mut k: usize) -> SlotRef<'_> {
        let mut cur = self.0;
        loop {
            debug_assert!(cur != 0, "env underflow");
            if (cur & ENV_TAG_SLOTS) == 0 {
                let node = unsafe { &*((cur & ENV_PTR_MASK) as *const ValNode) };
                if k == 0 {
                    return SlotRef::Val(&node.val);
                }
                k -= 1;
                cur = node.next.0;
            } else {
                let base = (cur & ENV_PTR_MASK) as *const u8;
                let hdr = unsafe { &*base.cast::<SlotsHeader>() };
                let n = hdr.len;
                if k < n {
                    let slot = unsafe {
                        &*base
                            .add(std::mem::size_of::<SlotsHeader>())
                            .cast::<Slot>()
                            .add(n - 1 - k)
                    };
                    return slot.resolved();
                }
                k -= n;
                cur = hdr.next.0;
            }
        }
    }
    /// Slot `k` (0 = innermost), as stored (alias for `resolved` since callers
    /// only inspect `Val`/`Thunk`/`Let`).
    #[inline]
    pub fn slot(&self, k: usize) -> SlotRef<'_> {
        self.resolved(k)
    }
    /// Slot `k` if it exists (resolved).
    pub fn try_slot(&self, mut k: usize) -> Option<SlotRef<'_>> {
        let mut cur = self.0;
        while cur != 0 {
            if (cur & ENV_TAG_SLOTS) == 0 {
                let node = unsafe { &*((cur & ENV_PTR_MASK) as *const ValNode) };
                if k == 0 {
                    return Some(SlotRef::Val(&node.val));
                }
                k -= 1;
                cur = node.next.0;
            } else {
                let base = (cur & ENV_PTR_MASK) as *const u8;
                let hdr = unsafe { &*base.cast::<SlotsHeader>() };
                let n = hdr.len;
                if k < n {
                    let slot = unsafe {
                        &*base
                            .add(std::mem::size_of::<SlotsHeader>())
                            .cast::<Slot>()
                            .add(n - 1 - k)
                    };
                    return Some(slot.resolved());
                }
                k -= n;
                cur = hdr.next.0;
            }
        }
        None
    }
    /// A slot for re-pushing slot `k` elsewhere (sharing a lazy argument's
    /// cache instead of copying it).
    pub fn share(&self, mut k: usize) -> Slot {
        let mut cur = self.0;
        loop {
            debug_assert!(cur != 0, "env underflow");
            if (cur & ENV_TAG_SLOTS) == 0 {
                let node = unsafe { &*((cur & ENV_PTR_MASK) as *const ValNode) };
                if k == 0 {
                    return Slot::Val(node.val.clone());
                }
                k -= 1;
                cur = node.next.0;
            } else {
                let base = (cur & ENV_PTR_MASK) as *const u8;
                let hdr = unsafe { &*base.cast::<SlotsHeader>() };
                let n = hdr.len;
                if k < n {
                    let i = n - 1 - k;
                    let slot = unsafe {
                        &*base
                            .add(std::mem::size_of::<SlotsHeader>())
                            .cast::<Slot>()
                            .add(i)
                    };
                    return match slot {
                        Slot::Val(v) => Slot::Val(v.clone()),
                        Slot::Thunk(_) => {
                            Slot::Fwd(unsafe { SlotsRef::from_raw_inc(cur) }, i as u32)
                        }
                        Slot::Fwd(t, j) => Slot::Fwd(t.clone(), *j),
                        Slot::Let(..) => unreachable!("LET slots are not re-pushed"),
                    };
                }
                k -= n;
                cur = hdr.next.0;
            }
        }
    }
    /// Raw node address (0 if empty), for cache keys / debugger identity.
    #[inline]
    pub fn raw_ptr(&self) -> usize {
        self.0 & ENV_PTR_MASK
    }
    /// If `self` is `base` with nodes pushed on top, the number of slots pushed.
    pub fn slots_above(&self, base: &Env) -> Option<usize> {
        let target = base.0 & ENV_PTR_MASK;
        let mut n = 0usize;
        let mut cur = self.0;
        loop {
            if (cur & ENV_PTR_MASK) == target {
                return Some(n);
            }
            if cur == 0 {
                return None;
            }
            if (cur & ENV_TAG_SLOTS) == 0 {
                let node = unsafe { &*((cur & ENV_PTR_MASK) as *const ValNode) };
                n += 1;
                cur = node.next.0;
            } else {
                let hdr = unsafe { &*((cur & ENV_PTR_MASK) as *const SlotsHeader) };
                n += hdr.len;
                cur = hdr.next.0;
            }
        }
    }
    /// All slots, innermost first.
    pub fn iter_slots(&self) -> impl Iterator<Item = SlotRef<'_>> {
        let mut cur = self.0;
        let mut i = if cur == 0 {
            0
        } else if (cur & ENV_TAG_SLOTS) == 0 {
            1
        } else {
            unsafe { (*((cur & ENV_PTR_MASK) as *const SlotsHeader)).len }
        };
        std::iter::from_fn(move || loop {
            if cur == 0 {
                return None;
            }
            if (cur & ENV_TAG_SLOTS) == 0 {
                let node = unsafe { &*((cur & ENV_PTR_MASK) as *const ValNode) };
                cur = node.next.0;
                i = if cur == 0 {
                    0
                } else if (cur & ENV_TAG_SLOTS) == 0 {
                    1
                } else {
                    unsafe { (*((cur & ENV_PTR_MASK) as *const SlotsHeader)).len }
                };
                return Some(SlotRef::Val(&node.val));
            }
            let base = (cur & ENV_PTR_MASK) as *const u8;
            if i > 0 {
                i -= 1;
                let slot = unsafe {
                    &*base
                        .add(std::mem::size_of::<SlotsHeader>())
                        .cast::<Slot>()
                        .add(i)
                };
                return Some(slot.resolved());
            }
            let hdr = unsafe { &*base.cast::<SlotsHeader>() };
            cur = hdr.next.0;
            i = if cur == 0 {
                0
            } else if (cur & ENV_TAG_SLOTS) == 0 {
                1
            } else {
                unsafe { (*((cur & ENV_PTR_MASK) as *const SlotsHeader)).len }
            };
        })
    }
    /// All slots with their node's raw address, innermost first (for the debugger).
    pub fn iter_slots_with_ptr(&self) -> impl Iterator<Item = (usize, SlotRef<'_>)> {
        let mut cur = self.0;
        let mut i = if cur == 0 {
            0
        } else if (cur & ENV_TAG_SLOTS) == 0 {
            1
        } else {
            unsafe { (*((cur & ENV_PTR_MASK) as *const SlotsHeader)).len }
        };
        std::iter::from_fn(move || loop {
            if cur == 0 {
                return None;
            }
            let addr = cur & ENV_PTR_MASK;
            if (cur & ENV_TAG_SLOTS) == 0 {
                let node = unsafe { &*(addr as *const ValNode) };
                cur = node.next.0;
                i = if cur == 0 {
                    0
                } else if (cur & ENV_TAG_SLOTS) == 0 {
                    1
                } else {
                    unsafe { (*((cur & ENV_PTR_MASK) as *const SlotsHeader)).len }
                };
                return Some((addr, SlotRef::Val(&node.val)));
            }
            let base = addr as *const u8;
            if i > 0 {
                i -= 1;
                let slot = unsafe {
                    &*base
                        .add(std::mem::size_of::<SlotsHeader>())
                        .cast::<Slot>()
                        .add(i)
                };
                return Some((addr, slot.resolved()));
            }
            let hdr = unsafe { &*base.cast::<SlotsHeader>() };
            cur = hdr.next.0;
            i = if cur == 0 {
                0
            } else if (cur & ENV_TAG_SLOTS) == 0 {
                1
            } else {
                unsafe { (*((cur & ENV_PTR_MASK) as *const SlotsHeader)).len }
            };
        })
    }
    /// Record the addresses of the top nodes covering `n` slots (for the debugger).
    pub fn push_node_ptrs(&self, n: usize, out: &mut Vec<usize>) -> usize {
        let mut k = 0;
        let mut pushed = 0;
        let mut cur = self.0;
        while cur != 0 && k < n {
            out.push(cur & ENV_PTR_MASK);
            pushed += 1;
            if (cur & ENV_TAG_SLOTS) == 0 {
                let node = unsafe { &*((cur & ENV_PTR_MASK) as *const ValNode) };
                k += 1;
                cur = node.next.0;
            } else {
                let hdr = unsafe { &*((cur & ENV_PTR_MASK) as *const SlotsHeader) };
                k += hdr.len;
                cur = hdr.next.0;
            }
        }
        pushed
    }
    /// Environment with the top `k` entries dropped. `k` must end on a node
    /// boundary (it does for every use: LET groups are pushed one slot per
    /// node, and argument nodes are only ever dropped as a whole).
    pub fn drop_n(&self, mut k: usize) -> Env {
        let mut cur = self;
        while k > 0 {
            debug_assert!(cur.0 != 0, "env underflow");
            if (cur.0 & ENV_TAG_SLOTS) == 0 {
                let node = unsafe { &*((cur.0 & ENV_PTR_MASK) as *const ValNode) };
                k -= 1;
                cur = &node.next;
            } else {
                let hdr = unsafe { &*((cur.0 & ENV_PTR_MASK) as *const SlotsHeader) };
                assert!(k >= hdr.len, "drop_n into the middle of an env node");
                k -= hdr.len;
                cur = &hdr.next;
            }
        }
        cur.clone()
    }
}

// --------------------------------------------------------------- states

/// View of a (possibly partial) state.
#[derive(Clone, Copy)]
pub enum StateView<'a> {
    None,
    Full(&'a [Value]),
    Partial(&'a [Option<Value>]),
}

impl<'a> StateView<'a> {
    #[inline]
    pub fn get(&self, i: usize) -> Option<&'a Value> {
        match self {
            StateView::None => None,
            StateView::Full(s) => s.get(i),
            StateView::Partial(s) => s.get(i).and_then(|x| x.as_ref()),
        }
    }
    fn snapshot(&self) -> Option<Arc<Vec<Option<Value>>>> {
        match self {
            StateView::None => None,
            StateView::Full(s) => Some(Arc::new(s.iter().cloned().map(Some).collect())),
            StateView::Partial(s) => Some(Arc::new(s.to_vec())),
        }
    }
}

/// `TLCGet("level")`: the level of the state the current thread explores.
/// Java keeps it in the worker's `TLCState`, so it is per thread (each TLC
/// worker has its own); the atomic-like API keeps the call sites unchanged.
pub struct ThreadLevel;

thread_local! {
    static LEVEL: std::cell::Cell<i64> = const { std::cell::Cell::new(0) };
}

impl ThreadLevel {
    #[inline]
    pub fn load(&self, _: std::sync::atomic::Ordering) -> i64 {
        LEVEL.with(|l| l.get())
    }
    #[inline]
    pub fn store(&self, v: i64, _: std::sync::atomic::Ordering) {
        LEVEL.with(|l| l.set(v))
    }
    #[inline]
    pub fn swap(&self, v: i64, _: std::sync::atomic::Ordering) -> i64 {
        LEVEL.with(|l| l.replace(v))
    }
}

/// Global TLC registers and runtime statistics accessible via TLCGet/TLCSet.
pub struct Runtime {
    /// `TLCSet(i, v)` registers, one vector per worker (`IdThread.localValues`).
    pub registers: Mutex<Vec<Vec<Value>>>,
    /// Named registers (`TLCSet("s:..", v)`), one map per worker.
    pub named_registers: Mutex<Vec<std::collections::HashMap<String, Value>>>,
    pub level: ThreadLevel,
    pub generated: std::sync::atomic::AtomicI64,
    pub distinct: std::sync::atomic::AtomicI64,
    pub queue: std::sync::atomic::AtomicI64,
    pub diameter: std::sync::atomic::AtomicI64,
    pub start: std::time::Instant,
    pub rng: Mutex<u64>,
    /// `TLCGet("config")` record (AbstractChecker.createConfig).
    pub config: Mutex<Option<Value>>,
    /// `TLCGet("spec")` record (TLCGetSet, set by the driver).
    pub spec_info: Mutex<Option<Value>>,
    /// Recomputes `TLCGet("spec")` (with coverage: the current counts).
    #[allow(clippy::type_complexity)]
    pub spec_info_fn: Mutex<Option<Arc<dyn Fn() -> Value + Send + Sync>>>,
    /// `TLCGlobals.mainChecker != null`: false while the spec is processed
    /// (constant definitions), where checker statistics are undefined.
    pub checker: std::sync::atomic::AtomicBool,
}

pub fn runtime() -> &'static Runtime {
    static R: OnceLock<Runtime> = OnceLock::new();
    R.get_or_init(|| Runtime {
        registers: Mutex::new(vec![vec![]]),
        named_registers: Mutex::new(vec![Default::default()]),
        level: ThreadLevel,
        generated: 0.into(),
        distinct: 0.into(),
        queue: 0.into(),
        diameter: 0.into(),
        start: std::time::Instant::now(),
        rng: Mutex::new(0x2545F4914F6CDD1D),
        config: Mutex::new(None),
        spec_info: Mutex::new(None),
        spec_info_fn: Mutex::new(None),
        checker: std::sync::atomic::AtomicBool::new(false),
    })
}

pub struct Ctx<'a> {
    pub spec: &'a Arc<Spec>,
    pub s0: StateView<'a>,
    pub s1: StateView<'a>,
    /// Evaluating inside a prime (`e'`): no caching of lazy values.
    pub primed: bool,
}

impl<'a> Ctx<'a> {
    pub fn new(spec: &'a Arc<Spec>, s0: StateView<'a>, s1: StateView<'a>) -> Self {
        Ctx {
            spec,
            s0,
            s1,
            primed: false,
        }
    }
}

/// Errors raised by the evaluator (Tool's `Assert.fail(msg, expr, c)`) are
/// `TLCRuntimeException`s (`TLCDetailedRuntimeException`) in Java, not
/// `EvalException`s: `ECGeneralMsg` reports them as `java.lang.RuntimeException`
/// and `ModelChecker.doNextFailed` reports them with `EC.GENERAL`.
fn gen_err(msg: impl Into<String>) -> EvalError {
    EvalError::new(msg)
}

// ---------------------------------------------------------- closures

#[derive(Debug)]
struct Closure {
    spec: Arc<Spec>,
    kind: ClosureKind,
    s0: Option<Arc<Vec<Option<Value>>>>,
    s1: Option<Arc<Vec<Option<Value>>>>,
}

#[derive(Debug)]
enum ClosureKind {
    Op(OpId),
    Builtin(Bi),
    /// (arity, body, env, the LAMBDA's location)
    Lambda(usize, IrRef, Env, tla_front::ast::Span),
    /// LET operator: (defs, index, definition env).
    Let(Arc<Vec<LetDef>>, usize, Env),
}

impl Closure {
    fn with_ctx<R>(&self, f: impl FnOnce(&Ctx) -> R) -> R {
        let s0 = match &self.s0 {
            Some(s) => StateView::Partial(s),
            None => StateView::None,
        };
        let s1 = match &self.s1 {
            Some(s) => StateView::Partial(s),
            None => StateView::None,
        };
        let ctx = Ctx::new(&self.spec, s0, s1);
        f(&ctx)
    }
}

impl OpFn for Closure {
    fn arity(&self) -> usize {
        match &self.kind {
            ClosureKind::Op(id) => self.spec.ops[*id].own_params,
            ClosureKind::Builtin(b) => b.arity(),
            ClosureKind::Lambda(n, ..) => *n,
            ClosureKind::Let(d, j, _) => d[*j].arity,
        }
    }
    fn call(&self, args: &[Value]) -> VResult<Value> {
        if crate::coverage::on() {
            // OpLambdaValue.eval(Value[], int): evaluated without a cost model.
            return crate::coverage::with_cur(crate::coverage::NONE, || self.call0(args));
        }
        self.call0(args)
    }
    fn name(&self) -> String {
        self.name0()
    }
    /// `OpLambdaValue.toString`: `<Operator name>` for a user-defined
    /// operator (a LAMBDA is named `LAMBDA`).
    fn display(&self) -> String {
        match &self.kind {
            ClosureKind::Builtin(_) => self.name0(),
            _ => format!("<Operator {}>", self.name0()),
        }
    }
    fn call_lazy(&self, outer: &Ctx, args: &[IrRef], env: &Env) -> Option<VResult<Value>> {
        if let Err(e) = crate::stack::check() {
            return Some(Err(e));
        }
        let base = match &self.kind {
            ClosureKind::Op(_) => Env::empty(),
            ClosureKind::Lambda(_, _, e, _) | ClosureKind::Let(_, _, e) => e.clone(),
            ClosureKind::Builtin(_) => return None,
        };
        let e = match bind_args_onto(outer, args, env, &base, false) {
            Ok(e) => e,
            Err(err) => return Some(Err(err)),
        };
        // Java's context of the body is the caller's plus the parameters.
        let dbg = HOOKS.load(std::sync::atomic::Ordering::Relaxed) & HOOK_DEBUG != 0;
        if dbg {
            crate::debug::dynamic_call(Some(args.len()));
        }
        // Tool.evalAppl on an OpDefNode: the body is evaluated in the
        // caller's states (`eval(opDef.getBody(), c1, s0, s1, control)`),
        // not the ones captured with the closure (those are an
        // OpLambdaValue's, used when the operator is applied to values).
        let body = |ctx: &Ctx| match &self.kind {
            ClosureKind::Op(id) => eval(ctx, self.spec.ops[*id].body.as_ref().unwrap(), &e),
            ClosureKind::Lambda(_, body, _, _) => eval(ctx, body, &e),
            ClosureKind::Let(defs, j, _) => eval(ctx, &defs[*j].body, &e),
            ClosureKind::Builtin(_) => unreachable!(),
        };
        let r = if Arc::ptr_eq(outer.spec, &self.spec) {
            body(outer)
        } else {
            self.with_ctx(body)
        };
        if dbg {
            crate::debug::dynamic_call(None);
        }
        Some(r)
    }
    fn source(&self) -> Option<(bool, u32, tla_front::ast::Span)> {
        match &self.kind {
            ClosureKind::Op(id) => {
                let op = &self.spec.ops[*id];
                Some((false, op.module, op.span))
            }
            ClosureKind::Lambda(_, body, _, sp) => Some((true, body.module, *sp)),
            _ => None,
        }
    }
}

impl Closure {
    fn call0(&self, args: &[Value]) -> VResult<Value> {
        crate::stack::check()?;
        self.with_ctx(|ctx| match &self.kind {
            ClosureKind::Op(id) => {
                let mut env = Env::empty();
                for a in args {
                    env = env.push(a.clone());
                }
                eval(ctx, self.spec.ops[*id].body.as_ref().unwrap(), &env)
            }
            ClosureKind::Builtin(b) => crate::modules::eval_builtin(ctx, *b, args),
            ClosureKind::Lambda(_, body, env, _) => {
                let mut env = env.clone();
                for a in args {
                    env = env.push(a.clone());
                }
                eval(ctx, body, &env)
            }
            ClosureKind::Let(defs, j, env) => {
                let mut env = env.clone();
                for a in args {
                    env = env.push(a.clone());
                }
                eval(ctx, &defs[*j].body, &env)
            }
        })
    }
    fn name0(&self) -> String {
        match &self.kind {
            ClosureKind::Op(id) => self.spec.ops[*id].name.clone(),
            ClosureKind::Builtin(b) if b.user_level().is_some() => {
                crate::overrides::user_op(&self.spec, *b).name().to_string()
            }
            ClosureKind::Builtin(b) => b.name().to_string(),
            ClosureKind::Lambda(..) => "LAMBDA".to_string(),
            ClosureKind::Let(d, j, _) => d[*j].name.clone(),
        }
    }
}

/// Lazily evaluated function `[x \in S |-> e]` / recursive function definition.
#[derive(Debug)]
struct LambdaFcn {
    spec: Arc<Spec>,
    domain: Value,
    bounds: Vec<BoundIr>,
    body: IrRef,
    env: Env,
    s0: Option<Arc<Vec<Option<Value>>>>,
    s1: Option<Arc<Vec<Option<Value>>>>,
    /// Created inside a prime (`FcnLambdaValue.control` is primed): the body is
    /// evaluated primed too, i.e. without using cached lazy arguments.
    primed: bool,
    /// EXCEPT overrides (FcnLambdaValue.excepts), latest last.
    excepts: Vec<(Value, Value)>,
    /// `FcnLambdaValue.cm` (coverage).
    cm: u32,
    /// `FcnLambdaValue.control` has KeepLazy (coverage, [`HOOK_EAGER`]).
    keep_lazy: bool,
    /// With the debugger: the values computed when the function was
    /// constructed (`toFcnRcd`), by domain element.
    memo: Option<Arc<Vec<(Value, Value)>>>,
    /// A recursive function definition: applying it checks the remaining
    /// stack (`crate::stack`).
    recursive: bool,
    /// `FcnLambdaValue.fcnRcd`: the converted function (not with hooks,
    /// whose observable per-evaluation effects stay as they are).
    cache: crate::value::FcnCache,
}

impl FcnFn for LambdaFcn {
    fn domain(&self) -> &Value {
        &self.domain
    }
    fn keeps_lambda(&self) -> bool {
        let reducible = |v: &Value| match v {
            Value::Set(_) | Value::Interval(..) => true,
            Value::Lazy(l) => matches!(&**l, LazySet::Unnorm(_)),
            _ => false,
        };
        let rec = crate::ir::param_names(&self.body).is_some_and(|p| p.1);
        if rec {
            return true;
        }
        if self.bounds.len() == 1
            && matches!(self.bounds[0], BoundIr::Names(1, _) | BoundIr::Tuple(..))
        {
            return !reducible(&self.domain);
        }
        match &self.domain {
            Value::Lazy(l) => match &**l {
                LazySet::SetOfTuples(sets) => !sets.iter().all(reducible),
                _ => true,
            },
            _ => true,
        }
    }
    /// `[" + params + " |-> <expression " + body + ">]` (FcnParams.toString
    /// prints the first name of `a, b \in S` only).
    fn terse_string(&self) -> Option<String> {
        let pn = crate::ir::param_names(&self.body)?;
        let names = &pn.0;
        if names.len() != self.bounds.len() {
            return None;
        }
        // The domain of each bound.
        let doms: Vec<Value> = if self.bounds.len() == 1
            && matches!(self.bounds[0], BoundIr::Names(1, _) | BoundIr::Tuple(..))
        {
            vec![self.domain.clone()]
        } else {
            let Value::Lazy(l) = &self.domain else {
                return None;
            };
            let LazySet::SetOfTuples(sets) = &**l else {
                return None;
            };
            let mut out = vec![];
            let mut i = 0;
            for b in &self.bounds {
                out.push(sets.get(i)?.clone());
                i += match b {
                    BoundIr::Names(n, _) => *n,
                    BoundIr::Tuple(..) => 1,
                };
            }
            out
        };
        let mut sb = String::from("[");
        for (i, ((tuple, ns), d)) in names.iter().zip(doms.iter()).enumerate() {
            if i > 0 {
                sb.push_str(", ");
            }
            if *tuple {
                sb.push_str("<<");
                sb.push_str(&ns.join(", "));
                sb.push_str(">>");
            } else {
                sb.push_str(ns.first()?);
            }
            sb.push_str(" \\in ");
            d.write_tlc(&mut sb);
        }
        sb.push_str(" |-> <expression ");
        sb.push_str(&crate::checker::location(&self.spec, &self.body));
        sb.push_str(">]");
        Some(sb)
    }
    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
    /// `FcnLambdaValue.toFcnRcd` evaluates the body for each element of the
    /// domain (without `apply`'s domain checks).
    fn fcn_parts(&self) -> VResult<(Vec<Value>, Vec<Value>)> {
        if !self.excepts.is_empty()
            || self.memo.is_some()
            || !self.bounds.iter().all(|b| matches!(b, BoundIr::Names(..)))
        {
            return crate::value::lambda_parts(self);
        }
        // FcnLambdaValue.toFcnRcd sizes the domain first.
        self.domain.set_size()?;
        let d = self.domain.to_set_vec()?;
        if self.recursive {
            crate::stack::check()?;
        }
        let mut vals = Vec::with_capacity(d.len());
        for x in d.iter() {
            vals.push(self.eval_body(x)?);
        }
        Ok(((*d).clone(), vals))
    }
    fn cache(&self) -> Option<&crate::value::FcnCache> {
        if HOOKS.load(std::sync::atomic::Ordering::Relaxed) != 0 {
            return None;
        }
        Some(&self.cache)
    }
    fn apply(&self, arg: &Value) -> VResult<Value> {
        if self.recursive {
            crate::stack::check()?;
        }
        for (k, v) in self.excepts.iter().rev() {
            if k.equals(arg)? {
                return Ok(v.clone());
            }
        }
        self.check_arg(arg)?;
        if let Some(m) = &self.memo {
            for (k, v) in m.iter() {
                if k.equals(arg)? {
                    return Ok(v.clone());
                }
            }
        }
        self.eval_body(arg)
    }
}

impl LambdaFcn {
    /// The body with the parameters bound to `arg`.
    #[inline]
    fn eval_body(&self, arg: &Value) -> VResult<Value> {
        let s0 = self
            .s0
            .as_ref()
            .map(|s| StateView::Partial(s))
            .unwrap_or(StateView::None);
        let s1 = self
            .s1
            .as_ref()
            .map(|s| StateView::Partial(s))
            .unwrap_or(StateView::None);
        let mut ctx = Ctx::new(&self.spec, s0, s1);
        ctx.primed = self.primed;
        let env = bind_fcn_arg(&self.bounds, &self.env, arg)?;
        let body = || {
            let hooks = HOOKS.load(std::sync::atomic::Ordering::Relaxed);
            if hooks & HOOK_COVERAGE != 0 {
                // FcnLambdaValue.select evaluates the body with its control.
                return with_keep_lazy_as(self.keep_lazy, || {
                    crate::coverage::with_cur(self.cm, || eval(&ctx, &self.body, &env))
                });
            }
            if hooks & HOOK_EAGER != 0 {
                // toFcnRcd/select: the body with its control (`f[x]` passes
                // the caller's, see `eval_eager`).
                return with_keep_lazy_as(self.keep_lazy, || eval(&ctx, &self.body, &env));
            }
            eval(&ctx, &self.body, &env)
        };
        if HOOKS.load(std::sync::atomic::Ordering::Relaxed) & HOOK_DEBUG != 0 {
            LAMBDA_DEPTH.with(|d| d.set(d.get() + 1));
            let r = body();
            LAMBDA_DEPTH.with(|d| d.set(d.get() - 1));
            return r;
        }
        body()
    }
}

/// With the debugger: Java converts `[x \in S |-> e]` to a `FcnRcdValue`
/// when it is constructed (Tool.evalAppl OPCODE_nrfs), so the body is
/// evaluated for each element then (its frames are the constructor's
/// children). The port keeps the lazy representation (its messages) but
/// remembers the values. `None` if `v` is not a lazily represented
/// function constructor or its domain is not enumerable.
pub fn lambda_memoized(v: &Value) -> Option<VResult<Value>> {
    let Value::FcnLambda(fl) = v else { return None };
    let l = fl.as_any().downcast_ref::<LambdaFcn>()?;
    if !l.excepts.is_empty() || l.memo.is_some() {
        return None;
    }
    let dom = l.domain.elements().ok()?;
    let mut memo = Vec::with_capacity(dom.len());
    for d in dom.iter() {
        match l.apply(d) {
            Ok(x) => memo.push((d.clone(), x)),
            Err(e) => return Some(Err(e)),
        }
    }
    Some(Ok(Value::fcn_lambda(LambdaFcn {
        spec: l.spec.clone(),
        domain: l.domain.clone(),
        bounds: l.bounds.clone(),
        body: l.body.clone(),
        env: l.env.clone(),
        s0: l.s0.clone(),
        s1: l.s1.clone(),
        primed: l.primed,
        excepts: vec![],
        cm: l.cm,
        keep_lazy: l.keep_lazy,
        memo: Some(Arc::new(memo)),
        recursive: l.recursive,
        cache: Default::default(),
    })))
}

thread_local! {
    /// With the debugger: the depth of lazily represented functions being
    /// applied.
    static LAMBDA_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Is a lazily represented function being applied (the debugger converts
/// function constructors eagerly only outside of those, where Java's
/// recursive functions keep their values lazy)?
pub fn in_lambda_apply() -> bool {
    LAMBDA_DEPTH.with(|d| d.get() > 0)
}

/// Tool.getInitStates/getNextStates OPCODE_fa: when `f` is a (not yet
/// materialized) FcnLambdaValue, TLC enumerates the function's body with the
/// parameter bound (`getFcnContext`) instead of evaluating `f[arg]`.
pub(crate) fn lambda_body_env(f: &Value, arg: &Value) -> VResult<Option<(IrRef, Env)>> {
    let Value::FcnLambda(fl) = f else {
        return Ok(None);
    };
    let Some(l) = fl.as_any().downcast_ref::<LambdaFcn>() else {
        return Ok(None);
    };
    l.check_arg(arg)?;
    let env = bind_fcn_arg(&l.bounds, &l.env, arg)?;
    Ok(Some((l.body.clone(), env)))
}

impl LambdaFcn {
    /// `Values.ppr(FcnLambdaValue.toString())`: the expanded function
    /// (`toFcnRcd`), or the symbolic form if it cannot be computed.
    fn java_string(&self) -> String {
        thread_local! {
            static IN_TO_FCN_RCD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
        }
        // Formatting the error of an application inside toFcnRcd formats
        // this function again: Java recurses until a StackOverflowError,
        // which the innermost toString swallows (the symbolic form).
        if IN_TO_FCN_RCD.with(|c| c.get()) {
            return self
                .terse_string()
                .unwrap_or_else(|| fcn_desc(&self.domain));
        }
        // `if (TLCGlobals.expand || this.params == null)`: with -terse the
        // symbolic form, without trying toFcnRcd.
        if !crate::value::expand() {
            if let Some(t) = self.terse_string() {
                return t;
            }
        }
        IN_TO_FCN_RCD.with(|c| c.set(true));
        let explicit = (|| -> VResult<Value> {
            let dom = self.domain.elements()?;
            let mut vals = Vec::with_capacity(dom.len());
            for d in dom.iter() {
                vals.push(self.apply(d)?);
            }
            if let Value::Interval(lo, hi) = self.domain {
                if lo <= hi {
                    return Ok(crate::value::make_interval_fcn(lo, vals));
                }
            }
            crate::value::make_fcn(dom.to_vec(), vals)
        })();
        IN_TO_FCN_RCD.with(|c| c.set(false));
        match explicit {
            Ok(v) => ppr(&v),
            // FcnLambdaValue.toString: the symbolic form.
            Err(_) => self
                .terse_string()
                .unwrap_or_else(|| fcn_desc(&self.domain)),
        }
    }

    /// The domain checks of `FcnLambdaValue.apply` (Assert.fail messages).
    fn check_arg(&self, arg: &Value) -> VResult<()> {
        let fail = |what: String| -> VResult<()> {
            Err(EvalError::new(format!(
                "In applying the function\n{},\n{}",
                self.java_string(),
                what
            )))
        };
        let total: usize = self
            .bounds
            .iter()
            .map(|b| match b {
                BoundIr::Names(n, _) => *n,
                BoundIr::Tuple(..) => 1,
            })
            .sum();
        if total == 1 {
            if !self.domain.member(arg)? {
                return fail(format!(
                    "the first argument is:\n{}\nwhich is not in its domain.\n",
                    ppr(arg)
                ));
            }
            if matches!(self.bounds[0], BoundIr::Tuple(..)) && arg.as_seq()?.is_none() {
                return fail(format!(
                    "the first argument is:\n{}\nwhich does not match its formal parameter.\n",
                    ppr(arg)
                ));
            }
            return Ok(());
        }
        let Some(elems) = arg.as_seq()? else {
            return fail(format!(
                "the argument list is:\n{}\nwhich does not match its formal parameter.\n",
                ppr(arg)
            ));
        };
        let Value::Lazy(l) = &self.domain else {
            return Ok(());
        };
        let LazySet::SetOfTuples(sets) = &**l else {
            return Ok(());
        };
        let mut argn = 0;
        for b in &self.bounds {
            match b {
                BoundIr::Tuple(n, _) => {
                    let Some(e) = elems.get(argn) else {
                        return Ok(());
                    };
                    if !sets[argn].member(e)? {
                        return fail(format!(
                            "the argument number {} is:\n{}\nwhich is not in its domain.\n",
                            argn + 1,
                            ppr(e)
                        ));
                    }
                    argn += 1;
                    match e.as_seq()? {
                        Some(t) if t.len() == *n => {}
                        _ => {
                            return fail(format!(
                                "the argument number {} is:\n{}\nwhich does not match its formal parameter.\n",
                                argn,
                                ppr(e)
                            ))
                        }
                    }
                }
                BoundIr::Names(n, _) => {
                    for _ in 0..*n {
                        let Some(e) = elems.get(argn) else {
                            return Ok(());
                        };
                        if !sets[argn].member(e)? {
                            return fail(format!(
                                "the argument number {} is:\n{}\nwhich is not in the function's domain {}.\n",
                                argn + 1,
                                ppr(e),
                                self.domain
                            ));
                        }
                        argn += 1;
                    }
                }
            }
        }
        Ok(())
    }
}

fn fcn_desc(d: &Value) -> String {
    format!("[x \\in {} |-> ...]", ppr(d))
}

fn bind_fcn_arg(bounds: &[BoundIr], env: &Env, arg: &Value) -> VResult<Env> {
    let total: usize = bounds.iter().map(|b| b.slots()).sum();
    let mut env = env.clone();
    if bounds.len() == 1 {
        match &bounds[0] {
            BoundIr::Names(1, _) => return Ok(env.push(arg.clone())),
            BoundIr::Tuple(n, _) | BoundIr::Names(n, _) => {
                let t = arg.as_seq()?.ok_or_else(|| {
                    gen_err(format!("Expected a tuple argument, got {}", ppr(arg)))
                })?;
                if t.len() != *n {
                    return Err(gen_err(format!("Wrong number of arguments: {}", ppr(arg))));
                }
                for v in t.iter() {
                    env = env.push(v.clone());
                }
                return Ok(env);
            }
        }
    }
    // Each name and each tuple pattern is one component of the argument tuple.
    let components: usize = bounds
        .iter()
        .map(|b| match b {
            BoundIr::Names(n, _) => *n,
            BoundIr::Tuple(..) => 1,
        })
        .sum();
    let _ = total;
    let t = arg
        .as_seq()?
        .ok_or_else(|| gen_err(format!("Expected a tuple argument, got {}", ppr(arg))))?;
    if t.len() != components {
        return Err(gen_err(format!("Wrong number of arguments: {}", ppr(arg))));
    }
    let mut i = 0;
    for b in bounds {
        match b {
            BoundIr::Names(n, _) => {
                for _ in 0..*n {
                    env = env.push(t[i].clone());
                    i += 1;
                }
            }
            BoundIr::Tuple(n, _) => {
                let inner = t[i].as_seq()?.ok_or_else(|| gen_err("Expected tuple"))?;
                i += 1;
                for k in 0..*n {
                    env = env.push(inner[k].clone());
                }
            }
        }
    }
    Ok(env)
}

#[derive(Debug)]
struct FilterPred {
    spec: Arc<Spec>,
    body: IrRef,
    tuple: Option<usize>,
    env: Env,
    s0: Option<Arc<Vec<Option<Value>>>>,
    s1: Option<Arc<Vec<Option<Value>>>>,
    /// Created inside a prime (`SetPredValue.control`), see `LambdaFcn::primed`.
    primed: bool,
    /// `SetPredValue.cm` (coverage).
    cm: u32,
}

impl PredFn for FilterPred {
    fn test(&self, v: &Value) -> VResult<bool> {
        self.eval_pred(v, false)
    }
    fn test_member(&self, v: &Value) -> VResult<bool> {
        self.eval_pred(v, true)
    }
    fn describe(&self) -> String {
        crate::checker::location(&self.spec, &self.body)
    }
    /// SetPredValue.toString: `{" + vars + " \\in " + inVal + " : <expression
    /// " + pred + "> }`, the names of a tuple pattern separated by ", ".
    fn terse_string(&self, domain: &Value) -> Option<String> {
        let pn = crate::ir::param_names(&self.body)?;
        let [(_, names)] = &pn.0[..] else {
            return None;
        };
        let mut sb = String::from("{");
        sb.push_str(&names.join(", "));
        sb.push_str(" \\in ");
        domain.write_tlc(&mut sb);
        sb.push_str(" : <expression ");
        sb.push_str(&self.describe());
        sb.push_str("> }");
        Some(sb)
    }
}

/// SetOfTuplesValue-style membership in a tuple-pattern filter failed.
#[cold]
#[inline(never)]
fn not_tuple_member_err(v: &Value, n: usize) -> EvalError {
    gen_err(format!(
        "Attempted to check if the value:\n{}\nis an element of a set of {}-tuples.",
        ppr(v),
        n
    ))
}

/// The predicate of `{x \in S : P}` yielded a non-boolean.
#[cold]
#[inline(never)]
fn filter_non_bool_err(spec: &Spec, body: &IrRef, member: bool) -> EvalError {
    gen_err(format!(
        "{} {} yielded non-Boolean value.",
        if member {
            "The evaluation of predicate"
        } else {
            "Evaluating predicate"
        },
        node_string(spec, body)
    ))
}

impl FilterPred {
    /// `SetPredValue.member` (`member`) / its enumerator: the predicate of `v`.
    fn eval_pred(&self, v: &Value, member: bool) -> VResult<bool> {
        let s0 = self
            .s0
            .as_ref()
            .map(|s| StateView::Partial(s))
            .unwrap_or(StateView::None);
        let s1 = self
            .s1
            .as_ref()
            .map(|s| StateView::Partial(s))
            .unwrap_or(StateView::None);
        let mut ctx = Ctx::new(&self.spec, s0, s1);
        ctx.primed = self.primed;
        let env = match self.tuple {
            None => self.env.push(v.clone()),
            Some(n) => {
                let t = match v.as_seq()? {
                    Some(t) if t.len() == n => t,
                    _ => return Err(not_tuple_member_err(v, n)),
                };
                let mut e = self.env.clone();
                for k in 0..n {
                    e = e.push(t[k].clone());
                }
                e
            }
        };
        let r = if crate::coverage::on() {
            crate::coverage::with_cur(self.cm, || eval(&ctx, &self.body, &env))
        } else {
            eval(&ctx, &self.body, &env)
        }?;
        match r {
            Value::Bool(b) => Ok(b),
            _ => Err(filter_non_bool_err(&self.spec, &self.body, member)),
        }
    }
}

// ------------------------------------------------------------- eval

pub fn eval_bool(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<bool> {
    match eval(ctx, ir, env)? {
        Value::Bool(b) => Ok(b),
        v => Err(gen_err(format!(
            "A non-boolean expression ({}) was used as a formula.\n{}",
            v.type_name(),
            ppr(&v)
        ))),
    }
}

/// Tool OPCODE_ite: the condition of `IF` (`ir`) must be a boolean.
#[inline]
fn if_cond(ctx: &Ctx, ir: &IrRef, v: Value) -> VResult<bool> {
    match v {
        Value::Bool(b) => Ok(b),
        v => Err(gen_err(format!(
            "A non-boolean expression ({}) was used as the condition of an IF.\n{}",
            kind_string(&v),
            crate::checker::location(ctx.spec, ir)
        ))),
    }
}

/// Tool OPCODE_case: a guard `g` must be a boolean.
#[inline]
fn case_guard(ctx: &Ctx, g: &IrRef, v: Value) -> VResult<bool> {
    match v {
        Value::Bool(b) => Ok(b),
        v => Err(gen_err(format!(
            "A non-boolean expression ({}) was used as a condition of a CASE. {}",
            kind_string(&v),
            node_string(ctx.spec, g)
        ))),
    }
}

/// `SemanticNode.toString()`: the location, except for a `NumeralNode`,
/// which prints its image (a decimal literal spans exactly its digits).
fn node_string(spec: &Spec, ir: &IrRef) -> String {
    if let IrKind::Lit(Value::Int(n)) = &ir.kind {
        let sp = ir.span;
        let image = n.to_string();
        if sp.line == sp.end_line && (sp.end_col - sp.col) as usize == image.len() {
            return image;
        }
    }
    crate::checker::location(spec, ir)
}

/// Is `ir` (an `And`/`Or`) an infix `P /\ Q` / `P \/ Q` (OPCODE_land /
/// OPCODE_lor) rather than a junction list (OPCODE_cl / OPCODE_dl)? An infix
/// operation starts where its left operand does, a list at its bullet.
fn is_infix_junction(ir: &IrRef, items: &[IrRef]) -> bool {
    if items.len() != 2 {
        return false;
    }
    if (items[0].span.line, items[0].span.col) == (ir.span.line, ir.span.col) {
        return true;
    }
    // A parenthesized left operand: a two-item list has its items aligned
    // on separate lines.
    !(items[1].span.line > items[0].span.line && items[1].span.col == items[0].span.col)
}

/// Tool OPCODE_land / OPCODE_lor / OPCODE_cl / OPCODE_dl: item `i` of the
/// `And`/`Or` `ir` evaluated to the non-boolean `v`.
#[cold]
#[inline(never)]
fn junction_err(
    ctx: &Ctx,
    ir: &IrRef,
    items: &[IrRef],
    i: usize,
    v: &Value,
    conj: bool,
) -> EvalError {
    if is_infix_junction(ir, items) {
        gen_err(format!(
            "Attempted to evaluate an expression of form P {} Q when {} was\n{}.\n{}",
            if conj { "/\\" } else { "\\/" },
            if i == 0 { "P" } else { "Q" },
            kind_string(v),
            crate::checker::location(ctx.spec, ir)
        ))
    } else {
        gen_err(format!(
            "A non-boolean expression ({}) was used as a formula in a {}.\n{}",
            kind_string(v),
            if conj { "conjunction" } else { "disjunction" },
            node_string(ctx.spec, &items[i])
        ))
    }
}

/// Tool OPCODE_lnot.
#[cold]
#[inline(never)]
fn not_err(ctx: &Ctx, ir: &IrRef, v: &Value) -> EvalError {
    gen_err(format!(
        "Attempted to apply the operator ~ to a non-boolean\n({})\n{}",
        kind_string(v),
        crate::checker::location(ctx.spec, ir)
    ))
}

/// Tool OPCODE_implies: `P` (`left`) or `Q` evaluated to the non-boolean `v`.
#[cold]
#[inline(never)]
fn implies_err(ctx: &Ctx, ir: &IrRef, left: bool, v: &Value) -> EvalError {
    gen_err(format!(
        "Attempted to evaluate an expression of form P => Q when {} was\n{}.\n{}",
        if left { "P" } else { "Q" },
        kind_string(v),
        crate::checker::location(ctx.spec, ir)
    ))
}

/// Tool OPCODE_be / OPCODE_bf / OPCODE_bc: the body of the quantifier or
/// CHOOSE `ir` is not a boolean (`TLC_EXPECTED_VALUE`).
#[cold]
#[inline(never)]
fn expected_bool_err(ctx: &Ctx, ir: &IrRef) -> EvalError {
    EvalError::assert_code(
        crate::ec::TLC_EXPECTED_VALUE,
        vec!["boolean".into(), crate::checker::location(ctx.spec, ir)],
    )
}

/// OPCODE_equiv: `P <=> Q` with P or Q not a boolean.
#[cold]
#[inline(never)]
fn equiv_err(ctx: &Ctx, ir: &IrRef) -> EvalError {
    gen_err(format!(
        "Attempted to evaluate an expression of form P <=> Q when P or Q was not a boolean.\n{}",
        crate::checker::location(ctx.spec, ir)
    ))
}

/// OPCODE_sa / OPCODE_aa: `[A]_e` / `<A>_e` with A not a boolean.
#[cold]
#[inline(never)]
fn sub_action_err(ctx: &Ctx, ir: &IrRef, box_: bool) -> EvalError {
    gen_err(format!(
        "Attempted to evaluate an expression of form {}, but A was not a boolean.\n{}",
        if box_ { "[A]_e" } else { "<A>_e" },
        crate::checker::location(ctx.spec, ir)
    ))
}

/// The action of `[A]_e` / `<A>_e` (`ir`): a boolean or `sub_action_err`.
#[inline]
fn sub_action(ctx: &Ctx, ir: &IrRef, a: &IrRef, env: &Env, box_: bool) -> VResult<bool> {
    match eval(ctx, a, env)? {
        Value::Bool(b) => Ok(b),
        _ => Err(sub_action_err(ctx, ir, box_)),
    }
}

#[inline]
fn quant_body(ctx: &Ctx, ir: &IrRef, v: Value) -> VResult<bool> {
    match v {
        Value::Bool(b) => Ok(b),
        _ => Err(expected_bool_err(ctx, ir)),
    }
}

/// Tool OPCODE_sso: the predicate `p` of `{x \in S : P}` is not a boolean.
#[cold]
#[inline(never)]
pub(crate) fn filter_pred_err(spec: &Spec, p: &IrRef, v: &Value) -> EvalError {
    gen_err(format!(
        "Attempted to evaluate an expression of form {{x \\in S : P(x)}} when P was {}.\n{}",
        kind_string(v),
        node_string(spec, p)
    ))
}

/// Look up a local slot, forcing thunks / LET definitions.
pub fn lookup(ctx: &Ctx, env: &Env, k: usize) -> VResult<Value> {
    match env.resolved(k) {
        SlotRef::Val(v) => Ok(v.clone()),
        SlotRef::Thunk(t) => {
            // TLC's LazyValue also caches a constant-level argument while the
            // initial states are computed (visible in the coverage counts).
            let constant = crate::coverage::on()
                && !t.ir.uses_state()
                && !t.ir.is_primed()
                && t.env.is_empty();
            // Inside a prime the argument must be re-evaluated in the next state.
            if !ctx.primed || constant {
                if let Some(v) = t.cache.get() {
                    if !is_nocache(v) {
                        return Ok(v.clone());
                    }
                }
            }
            let v = if crate::coverage::on() {
                crate::coverage::with_cur(t.cm, || eval(ctx, &t.ir, &t.env))?
            } else {
                eval(ctx, &t.ir, &t.env)?
            };
            if (!t.ir.is_primed() && !ctx.primed) || constant {
                let _ = t.cache.set(v.clone());
            }
            Ok(v)
        }
        SlotRef::Let(defs, j, cache) => {
            if !ctx.primed {
                if let Some(v) = cache.get() {
                    if !is_nocache(v) {
                        return Ok(v.clone());
                    }
                }
            }
            let d = &defs[j];
            if d.recursive {
                crate::stack::check()?;
            }
            let n = defs.len();
            let def_env = env.drop_n(k - (n - 1 - j));
            let v = crate::coverage::with_cur(cache.cm, || match &d.fcn {
                Some((bounds, body)) => {
                    if crate::coverage::on() {
                        let c =
                            crate::coverage::get_tagged(cache.cm, body, crate::coverage::TAG_FCN);
                        crate::coverage::inc(c);
                        return crate::coverage::with_cur(c, || {
                            make_lambda_fcn(ctx, bounds, body, &def_env, d.recursive)
                        });
                    }
                    make_lambda_fcn(ctx, bounds, body, &def_env, d.recursive)
                }
                None => {
                    if crate::coverage::on() {
                        let c = crate::coverage::lazy_cm(cache.cm, &d.body);
                        return crate::coverage::with_cur(c, || eval(ctx, &d.body, &def_env));
                    }
                    eval(ctx, &d.body, &def_env)
                }
            })?;
            if !d.body.is_primed() && !ctx.primed {
                let _ = cache.set(v.clone());
            }
            Ok(v)
        }
    }
}

fn make_lambda_fcn(
    ctx: &Ctx,
    bounds: &[BoundIr],
    body: &IrRef,
    env: &Env,
    recursive: bool,
) -> VResult<Value> {
    let domain = fcn_domain(ctx, bounds, env)?;
    let hooks = HOOKS.load(std::sync::atomic::Ordering::Relaxed);
    // Inside a prime, lazy arguments in `env` are not cached (see `lookup`) and
    // must be re-evaluated in the (primed) state the function was created in.
    let st = ctx.primed || body.uses_state() || env_needs_state(env);
    Ok(Value::fcn_lambda(LambdaFcn {
        spec: ctx.spec.clone(),
        domain,
        bounds: bounds.to_vec(),
        body: body.clone(),
        env: env.clone(),
        s0: if st { ctx.s0.snapshot() } else { None },
        s1: if st { ctx.s1.snapshot() } else { None },
        primed: ctx.primed,
        excepts: vec![],
        cm: cur_cm(),
        keep_lazy: hooks & HOOK_COVERAGE != 0 && KEEP_LAZY.with(|k| k.get()),
        memo: None,
        recursive,
        cache: Default::default(),
    }))
    .and_then(|v| {
        if hooks & HOOK_EAGER != 0 {
            eager_lambda(v)
        } else {
            Ok(v)
        }
    })
}

/// [`HOOK_EAGER`] (`Tool.evalAppl` OPCODE_nrfs/OPCODE_rfs): a function
/// constructor whose parameter domains are all `Reducible` (enumerated sets,
/// intervals) is converted to a `FcnRcdValue` when it is constructed
/// (`fval.toFcnRcd()`), its body evaluated for every argument right away,
/// unless the control has KeepLazy (the function of an application) or the
/// function is recursive (`makeRecursive` adds KeepLazy to its control).
#[cold]
#[inline(never)]
fn eager_lambda(v: Value) -> VResult<Value> {
    let Value::FcnLambda(fl) = &v else {
        return Ok(v);
    };
    let Some(l) = fl.as_any().downcast_ref::<LambdaFcn>() else {
        return Ok(v);
    };
    let rec = crate::ir::param_names(&l.body).is_some_and(|p| p.1);
    let keep = KEEP_LAZY.with(|k| k.get());
    if !keep && !l.keeps_lambda() {
        return v.to_explicit_fcn();
    }
    Ok(lambda_with_control(l, keep || rec))
}

/// `l` with `FcnLambdaValue.control` KeepLazy set to `keep_lazy`.
fn lambda_with_control(l: &LambdaFcn, keep_lazy: bool) -> Value {
    Value::fcn_lambda(LambdaFcn {
        spec: l.spec.clone(),
        domain: l.domain.clone(),
        bounds: l.bounds.clone(),
        body: l.body.clone(),
        env: l.env.clone(),
        s0: l.s0.clone(),
        s1: l.s1.clone(),
        primed: l.primed,
        excepts: l.excepts.clone(),
        cm: l.cm,
        keep_lazy,
        recursive: l.recursive,
        memo: l.memo.clone(),
        cache: Default::default(),
    })
}

/// The form of `v` stored in a state: TLC stores the value as evaluated and
/// normalizes in place what `fingerPrint` normalizes (unnormalized
/// enumerated sets, records); lazy sets stay lazy (see `normalize_deep`).
/// The value TLC computes for a constant definition: a function
/// constructor over a `Reducible` domain is an explicit `FcnRcdValue`
/// (its range evaluated when it is constructed), also inside tuples and
/// records; the port's lazy functions are made explicit like that.
pub fn eager_constant_value(v: Value) -> VResult<Value> {
    Ok(match &v {
        Value::FcnLambda(f) if !f.keeps_lambda() => eager_constant_value(v.to_explicit_fcn()?)?,
        Value::Tuple(t) if t.iter().any(has_eager_lambda) => Value::tuple(
            t.iter()
                .map(|x| eager_constant_value(x.clone()))
                .collect::<VResult<Vec<_>>>()?,
        ),
        Value::Record(r) if r.values.iter().any(has_eager_lambda) => Value::record(
            r.names
                .iter()
                .zip(r.values.iter())
                .map(|(n, x)| Ok((*n, eager_constant_value(x.clone())?)))
                .collect::<VResult<Vec<_>>>()?,
        ),
        _ => v,
    })
}

fn has_eager_lambda(v: &Value) -> bool {
    match v {
        Value::FcnLambda(f) => !f.keeps_lambda(),
        Value::Tuple(t) => t.iter().any(has_eager_lambda),
        Value::Record(r) => r.values.iter().any(has_eager_lambda),
        _ => false,
    }
}

pub fn state_value(v: Value) -> VResult<Value> {
    Ok(normalize_deep(&v)?.unwrap_or(v))
}

/// Like [`state_value`], borrowing `v` so callers avoid cloning `v` when
/// nothing changes or on error.
#[inline]
pub fn normalize_state_value(v: &Value) -> VResult<Option<Value>> {
    normalize_deep(v)
}

/// Deeply normalize enumerated sets and records and convert lazy functions
/// into explicit ones. Returns `None` if nothing changes (avoids
/// reallocation).
fn normalize_deep(v: &Value) -> VResult<Option<Value>> {
    Ok(match v {
        Value::Bool(_)
        | Value::Int(_)
        | Value::Str(_)
        | Value::Model(_)
        | Value::Interval(..)
        | Value::Op(_) => None,
        Value::FcnLambda(f) => {
            let e = v.to_explicit_fcn()?;
            let e = normalize_deep(&e)?.unwrap_or(e);
            // TLC stores the FcnLambdaValue, which prints symbolically
            // with -terse: remember that form for the explicit function.
            if !crate::value::expand() && f.keeps_lambda() {
                if let Some(t) = f.terse_string() {
                    crate::value::register_terse(&e, t);
                }
            }
            Some(e)
        }
        // TLC keeps lazily represented sets (SubsetValue, SetOfFcnsValue,
        // SetPredValue, ...) in states as they are: they are fingerprinted,
        // written and compared through their (cached) enumeration and print
        // as Java prints them. Only an unnormalized enumerated set
        // (SetEnumValue with isNorm == false) is normalized, as its
        // fingerPrint does in place.
        Value::Lazy(l) => match &**l {
            LazySet::Unnorm(_) => {
                let elems = v.to_set_vec()?;
                let mut out = Vec::with_capacity(elems.len());
                for e in elems.iter() {
                    out.push(normalize_deep(e)?.unwrap_or_else(|| e.clone()));
                }
                Some(Value::set_sorted(out))
            }
            _ => None,
        },
        Value::Set(elems) => map_changed(elems)?.map(Value::set_sorted),
        Value::Tuple(elems) => map_changed(elems)?.map(Value::tuple),
        // RecordValue.normalize (done in place when TLC fingerprints a
        // state): fields in intern order, which is also how it then prints.
        Value::Record(r) => {
            let changed = map_changed(&r.values)?;
            if changed.is_none() && r.is_normalized() {
                None
            } else {
                let base = crate::value::Record {
                    names: r.names.clone(),
                    values: changed.unwrap_or_else(|| r.values.clone()),
                    order: r.order.clone(),
                    fcn: r.fcn,
                };
                Some(Value::Record(VArc::new(base.sorted().into_owned())))
            }
        }
        Value::Fcn(f) => map_changed(&f.values)?.map(|values| {
            let domain = match &f.domain {
                FcnDomain::Interval(a, b) => FcnDomain::Interval(*a, *b),
                FcnDomain::Values(d) => FcnDomain::Values(d.clone()),
            };
            Value::Fcn(VArc::new(Fcn { domain, values }))
        }),
    })
}

fn map_changed(elems: &[Value]) -> VResult<Option<Vec<Value>>> {
    let mut out: Option<Vec<Value>> = None;
    for (i, e) in elems.iter().enumerate() {
        if let Some(n) = normalize_deep(e)? {
            let o = out.get_or_insert_with(|| elems[..i].to_vec());
            o.push(n);
        } else if let Some(o) = out.as_mut() {
            o.push(e.clone());
        }
    }
    Ok(out)
}

/// Domain of `[x \in S, y \in T |-> e]`.
fn fcn_domain(ctx: &Ctx, bounds: &[BoundIr], env: &Env) -> VResult<Value> {
    let mut sets = vec![];
    for b in bounds {
        let s = eval(ctx, b.set(), env)?;
        match b {
            BoundIr::Names(n, _) => {
                for _ in 0..*n {
                    sets.push(s.clone());
                }
            }
            BoundIr::Tuple(..) => sets.push(s),
        }
    }
    // A single bound (`x \in S` or `<<a, b>> \in S`) has domain S itself.
    if sets.len() == 1 && matches!(bounds[0], BoundIr::Names(1, _) | BoundIr::Tuple(..)) {
        return Ok(sets.pop().unwrap());
    }
    Ok(Value::lazy(LazySet::SetOfTuples(sets)))
}

/// `getNonEnumerableErrorMsg` of Naturals/Integers/Sequences.
fn non_enumerable_bound_msg(ctx: &Ctx, set: &Value, bound: &IrRef) -> Option<String> {
    let Value::Lazy(l) = set else { return None };
    let v = ppr(set);
    let loc = crate::checker::location(ctx.spec, bound);
    let head = format!(
        "TLC encountered the non-enumerable quantifier bound\n{}\n{}\n",
        v, loc
    );
    let body = match &**l {
        LazySet::Seq(_) => format!(
            "In TLA+, Seq(S) represents the set of all finite sequences whose elements come from the set S. Even when S\n\
is a finite set, the number of possible sequences in Seq(S) is unbounded because sequences can have any\n\
finite length (e.g., length 0, 1, 2, and so on). As a result, TLC cannot evaluate expressions that\n\
universally (\\A) or existentially (\\E) quantify over {}, because this would require checking an\n\
infinite number of cases. Note that for a finite set of sequences s, TLC handles s \\subseteq Seq(S).\n\
See https://explain.tlapl.us/seq-unenumerable for additional details.",
            v
        ),
        LazySet::Nat | LazySet::Int => {
            let n = if matches!(**l, LazySet::Nat) { "Nat" } else { "Int" };
            format!(
                "The set {} contains infinitely many elements. As a result, TLC cannot evaluate expressions that\n\
universally (\\A) or existentially (\\E) quantify over {}, because this would require checking an\n\
infinite number of cases. Note that TLC handles set membership like T \\subseteq {} for any finite set T.",
                n, v, n
            )
        }
        _ => return None,
    };
    Some(head + &body)
}

thread_local! {
    /// The bound of the CHOOSE being evaluated (its address) and the
    /// CHOOSE's location: a non-enumerable bound is reported with CHOOSE's
    /// own message.
    static CHOOSE_BOUND: std::cell::Cell<(usize, tla_front::ast::Span, u32)> =
        const { std::cell::Cell::new((0, tla_front::ast::Span { line: 0, col: 0, end_line: 0, end_col: 0 }, 0)) };
}

/// The elements of the quantifier bound `set` (the value of `bound`):
/// Tool.contexts fails with `getNonEnumerableErrorMsg` (OPCODE_bc: its own
/// message) if it is not `Enumerable`.
fn force_set(ctx: &Ctx, set: &Value, bound: &IrRef) -> VResult<VArc<Vec<Value>>> {
    if !set.is_set() || !set.is_enumerable() {
        return Err(non_enumerable_bound_err(ctx, set, bound));
    }
    match set.to_set_vec() {
        Ok(v) => Ok(v),
        Err(e) => bound_elems_failed(set, e),
    }
}

/// The enumeration of a quantifier bound failed. `SubsetValue.elements(Ordering)`
/// is its `elements()`, which turns the failure into a `FingerprintException`
/// when the set has a source; other sets enumerate with `toSetEnum()`, which
/// does not.
#[cold]
#[inline(never)]
fn bound_elems_failed(set: &Value, e: EvalError) -> VResult<VArc<Vec<Value>>> {
    if let Value::Lazy(l) = set {
        if matches!(&**l, LazySet::Subset(_)) {
            return fpsrc::wrap(set, Err(e));
        }
    }
    Err(e)
}

#[cold]
#[inline(never)]
fn non_enumerable_bound_err(ctx: &Ctx, set: &Value, bound: &IrRef) -> EvalError {
    let (b, span, module) = CHOOSE_BOUND.with(|c| c.get());
    if b == Arc::as_ptr(bound) as usize {
        let loc = Ir::new(IrKind::Lit(Value::Bool(true)), span, module);
        return gen_err(format!(
            "Attempted to compute the value of an expression of\nform CHOOSE x \\in S: P, but S was not enumerable.\n{}",
            crate::checker::location(ctx.spec, &loc)
        ));
    }
    if let Some(msg) = non_enumerable_bound_msg(ctx, set, bound) {
        return gen_err(msg);
    }
    // Value.getNonEnumerableErrorMsg
    gen_err(format!(
        "TLC encountered a non-enumerable quantifier bound\n{}.\n{}",
        ppr(set),
        node_string(ctx.spec, bound)
    ))
}

/// [`force_set`] in `elements()` order (`Ordering.UNDEFINED`).
#[cold]
fn force_set_undefined(ctx: &Ctx, set: &Value, bound: &IrRef) -> VResult<VArc<Vec<Value>>> {
    if !set.is_set() || !set.is_enumerable() {
        return Err(non_enumerable_bound_err(ctx, set, bound));
    }
    Ok(VArc::new(set.elements()?))
}

/// Enumerate all bindings of `bounds`, calling `f` with the extended env.
/// `f` returns Ok(true) to continue, Ok(false) to stop. Returns false if stopped.
/// Elements of a single bound's set, with the same checks as
/// `for_each_binding` (non-enumerable bounds, non-set bounds).
pub(crate) fn bound_elems(ctx: &Ctx, b: &BoundIr, env: &Env) -> VResult<VArc<Vec<Value>>> {
    let set = eval(ctx, b.set(), env)?;
    bound_set_elems(ctx, b, &set)
}

/// [`bound_elems`] of an evaluated bound set.
pub(crate) fn bound_set_elems(ctx: &Ctx, b: &BoundIr, set: &Value) -> VResult<VArc<Vec<Value>>> {
    force_set(ctx, set, b.set())
}

pub fn for_each_binding(
    ctx: &Ctx,
    bounds: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
) -> VResult<bool> {
    if bounds.is_empty() {
        return f(env);
    }
    if crate::coverage::on() && crate::coverage::cur() != crate::coverage::NONE {
        return for_each_binding_cov(ctx, bounds, env, f);
    }
    for_each_binding0(ctx, bounds, env, f, None, false)
}

/// `contexts(Ordering.UNDEFINED, ...)` (`OpDefEvaluator.contexts`): like
/// [`for_each_binding`], but each bound set is enumerated in its
/// `elements()` order (a lazy set is not converted to an enumerated one).
pub fn for_each_binding_undefined(
    ctx: &Ctx,
    bounds: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
) -> VResult<bool> {
    if bounds.is_empty() {
        return f(env);
    }
    for_each_binding0(ctx, bounds, env, f, None, true)
}

thread_local! {
    /// The next [`for_each_binding`] enumerates its bound like CHOOSE (no
    /// `ContextEnumerator`).
    static DIRECT_ENUM: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// [`for_each_binding`] with coverage: the bounds' enumerations count like
/// TLC's `ContextEnumerator` (or CHOOSE's enumeration).
fn for_each_binding_cov(
    ctx: &Ctx,
    bounds: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
) -> VResult<bool> {
    let direct = DIRECT_ENUM.with(|c| c.replace(false));
    let nvars: usize = bounds
        .iter()
        .map(|b| if let BoundIr::Names(n, _) = b { *n } else { 1 })
        .sum();
    let mut sets: Vec<Value> = vec![];
    let mut consumed = 0u64;
    let mut stopped = false;
    let r = {
        let mut g = |e: &Env| -> VResult<bool> {
            consumed += 1;
            let r = f(e);
            if !matches!(r, Ok(true)) {
                stopped = true;
            }
            r
        };
        for_each_binding0(ctx, bounds, env, &mut g, Some(&mut sets), false)
    };
    if sets.len() == nvars {
        if direct && nvars == 1 {
            crate::covcost::direct(&sets[0], true, consumed + !stopped as u64);
        } else {
            crate::covcost::context(&sets, consumed);
        }
    }
    r
}

/// Evaluate a CHOOSE's bound with [`for_each_binding`].
pub(crate) fn for_each_binding_direct(
    ctx: &Ctx,
    bounds: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
) -> VResult<bool> {
    if crate::coverage::on() {
        DIRECT_ENUM.with(|c| c.set(true));
    }
    let r = for_each_binding(ctx, bounds, env, f);
    DIRECT_ENUM.with(|c| c.set(false));
    r
}

/// `sets`: the bound set of each variable (coverage).
#[inline(always)]
fn for_each_binding0(
    ctx: &Ctx,
    bounds: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
    sets: Option<&mut Vec<Value>>,
    undefined: bool,
) -> VResult<bool> {
    let nvars: usize = bounds
        .iter()
        .map(|b| if let BoundIr::Names(n, _) = b { *n } else { 1 })
        .sum();
    if nvars > 1 {
        return for_each_binding_multi(ctx, bounds, env, f, sets, undefined);
    }
    let b = &bounds[0];
    let set = eval(ctx, b.set(), env)?;
    let elems = if undefined {
        force_set_undefined(ctx, &set, b.set())?
    } else {
        force_set(ctx, &set, b.set())?
    };
    if let Some(sets) = sets {
        crate::coverage::elements_created(&set, &elems);
        sets.push(set.clone());
    }
    match b {
        BoundIr::Names(n, _) => bind_names(ctx, *n, &elems, &bounds[1..], env, f),
        BoundIr::Tuple(n, set) => {
            for e in elems.iter() {
                let t = tuple_binding(ctx, set, e, *n)?;
                let mut env2 = env.clone();
                for v in t.iter() {
                    env2 = env2.push(v.clone());
                }
                if !for_each_binding(ctx, &bounds[1..], &env2, f)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

/// Several bound variables (`\E x, y \in S, <<a, b>> \in T : ...`): like
/// TLC's `ContextEnumerator`, all domains are evaluated first and the
/// *first* variable varies fastest.
fn for_each_binding_multi(
    ctx: &Ctx,
    bounds: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
    mut sets: Option<&mut Vec<Value>>,
    undefined: bool,
) -> VResult<bool> {
    // (domain, tuple arity or 0 for a plain name)
    let mut doms: Vec<(VArc<Vec<Value>>, usize)> = vec![];
    let mut bsets: Vec<Value> = vec![];
    for b in bounds {
        let set = eval(ctx, b.set(), env)?;
        let elems = if undefined {
            force_set_undefined(ctx, &set, b.set())?
        } else {
            force_set(ctx, &set, b.set())?
        };
        match b {
            BoundIr::Names(n, _) => {
                for _ in 0..*n {
                    doms.push((elems.clone(), 0));
                    if sets.is_some() {
                        bsets.push(set.clone());
                    }
                }
            }
            BoundIr::Tuple(n, _) => {
                doms.push((elems, *n));
                if sets.is_some() {
                    bsets.push(set.clone());
                }
            }
        }
    }
    if let Some(s) = sets.as_mut() {
        s.extend(bsets);
    }
    if doms.iter().any(|(d, _)| d.is_empty()) {
        return Ok(true);
    }
    let mut idx = vec![0usize; doms.len()];
    loop {
        let mut env2 = env.clone();
        for (k, (d, arity)) in doms.iter().enumerate() {
            let e = &d[idx[k]];
            if *arity == 0 {
                env2 = env2.push(e.clone());
            } else {
                let t = tuple_binding(ctx, multi_bound(bounds, k), e, *arity)?;
                for v in t.iter() {
                    env2 = env2.push(v.clone());
                }
            }
        }
        if !f(&env2)? {
            return Ok(false);
        }
        let mut k = 0;
        loop {
            idx[k] += 1;
            if idx[k] < doms[k].0.len() {
                break;
            }
            idx[k] = 0;
            k += 1;
            if k == doms.len() {
                return Ok(true);
            }
        }
    }
}

/// The bound expression of the `k`-th variable slot of `bounds` (a name
/// of `Names(n, _)` takes one slot each, a tuple pattern one).
fn multi_bound(bounds: &[BoundIr], k: usize) -> &IrRef {
    let mut i = 0;
    for b in bounds {
        let n = match b {
            BoundIr::Names(n, _) => *n,
            BoundIr::Tuple(..) => 1,
        };
        if k < i + n {
            return b.set();
        }
        i += n;
    }
    bounds[bounds.len() - 1].set()
}

/// The components of the element `e` of the bound `bound` of a tuple
/// pattern `<<x1, ..., xN>> \in S`: `ContextEnumerator` requires a
/// `TupleValue` of N elements (`TLC_ARGUMENT_MISMATCH`), CHOOSE
/// (OPCODE_bc) anything `toTuple` turns into one.
#[inline]
fn tuple_binding(ctx: &Ctx, bound: &IrRef, e: &Value, n: usize) -> VResult<VArc<Vec<Value>>> {
    // A tuple of the pattern's length binds in both cases below.
    if let Value::Tuple(t) = e {
        if t.len() == n {
            return Ok(t.clone());
        }
    }
    tuple_binding_slow(ctx, bound, e, n)
}

#[cold]
#[inline(never)]
fn tuple_binding_slow(ctx: &Ctx, bound: &IrRef, e: &Value, n: usize) -> VResult<VArc<Vec<Value>>> {
    let (b, span, module) = CHOOSE_BOUND.with(|c| c.get());
    if b == Arc::as_ptr(bound) as usize {
        if let Some(t) = e.as_seq()? {
            if t.len() == n {
                return Ok(t);
            }
        }
        let loc = Ir::new(IrKind::Lit(Value::Bool(true)), span, module);
        return Err(gen_err(format!(
            "Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\n{}",
            crate::checker::location(ctx.spec, &loc)
        )));
    }
    match e {
        Value::Tuple(t) if t.len() == n => Ok(t.clone()),
        _ => Err(EvalError::assert_code(
            crate::ec::TLC_ARGUMENT_MISMATCH,
            vec![String::new()],
        )),
    }
}

fn bind_names(
    ctx: &Ctx,
    n: usize,
    elems: &VArc<Vec<Value>>,
    rest: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
) -> VResult<bool> {
    if n == 0 {
        return for_each_binding(ctx, rest, env, f);
    }
    let mut iter = elems.iter();
    let Some(first) = iter.next() else {
        return Ok(true);
    };
    let mut env2 = env.push(first.clone());
    if !bind_names(ctx, n - 1, elems, rest, &env2, f)? {
        return Ok(false);
    }
    for e in iter {
        env2.replace_top(e.clone());
        if !bind_names(ctx, n - 1, elems, rest, &env2, f)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Bind call arguments lazily (like TLC's LazyValue).
pub fn bind_args(ctx: &Ctx, args: &[IrRef], env: &Env) -> VResult<Env> {
    bind_args_onto(ctx, args, env, &Env::empty(), false)
}

/// Bind call arguments (evaluated in `env`) as one node on top of `base`.
/// With `nocache`, argument thunks never cache their values.
pub fn bind_args_onto(
    ctx: &Ctx,
    args: &[IrRef],
    env: &Env,
    base: &Env,
    nocache: bool,
) -> VResult<Env> {
    let f = |a: &IrRef| arg_slot(ctx, a, env, nocache);
    // Built directly per arity (left to right), without a temporary buffer.
    Ok(match args {
        [] => base.clone(),
        [a] => base.push_slot(f(a)?),
        [a, b] => {
            let (x, y) = (f(a)?, f(b)?);
            base.push_array([x, y])
        }
        [a, b, c] => {
            let (x, y, z) = (f(a)?, f(b)?, f(c)?);
            base.push_array([x, y, z])
        }
        [a, b, c, d] => {
            let (x, y, z, w) = (f(a)?, f(b)?, f(c)?, f(d)?);
            base.push_array([x, y, z, w])
        }
        _ => base.push_slots(args.iter().map(f).collect::<VResult<Vec<_>>>()?),
    })
}

/// The slot for one call argument (see `bind_args_onto`). Inlined so the
/// (large) slot is built in place in the new node.
#[inline(always)]
fn arg_slot(ctx: &Ctx, a: &IrRef, env: &Env, nocache: bool) -> VResult<Slot> {
    let thunk = |ir: &IrRef, cache: OnceLock<Value>| -> Slot {
        let cache = if nocache {
            let c = OnceLock::new();
            let _ = c.set(nocache_marker().clone());
            c
        } else {
            cache
        };
        Slot::Thunk(Thunk {
            ir: ir.clone(),
            env: env.clone(),
            cache,
            cm: cur_cm(),
        })
    };
    if cur_cm() != crate::coverage::NONE
        || HOOKS.load(std::sync::atomic::Ordering::Relaxed) & HOOK_DEBUG != 0
    {
        // Like TLC's LazyValue: every argument that is an OpApplNode is
        // evaluated (and counted) in the call site's cost model (and, with
        // the debugger, shown as a frame when it is forced).
        return Ok(match &a.kind {
            IrKind::Lit(v) if !crate::coverage::is_appl(a) => Slot::Val(v.clone()),
            IrKind::Local(k) => match env.resolved(*k) {
                SlotRef::Val(v) if nocache => Slot::Val(v.clone()),
                // A passed-through primed argument must not be cached.
                _ if slot_primed(env, *k, 0) => {
                    let c = OnceLock::new();
                    let _ = c.set(nocache_marker().clone());
                    thunk(a, c)
                }
                _ => thunk(a, OnceLock::new()),
            },
            _ => thunk(a, OnceLock::new()),
        });
    }
    Ok(match &a.kind {
        IrKind::Lit(v) => Slot::Val(v.clone()),
        IrKind::Local(k) => match env.resolved(*k) {
            SlotRef::Val(v) => Slot::Val(v.clone()),
            // Keep thunks and LET definitions lazy (they may denote
            // not-yet-assigned or primed variables); a passed-through
            // argument shares the original's cache.
            SlotRef::Thunk(t) if nocache => thunk(&t.ir, OnceLock::new()).with_env(t.env.clone()),
            SlotRef::Thunk(_) => env.share(*k),
            SlotRef::Let(..) => thunk(a, OnceLock::new()),
        },
        // A state variable argument stays an expression (it may be primed
        // in the body, e.g. `Foo(a) == a' = ...`); its current value is
        // pre-cached for unprimed uses.
        IrKind::Var(i) => {
            let cache = OnceLock::new();
            // Once assigned, a variable's value is fixed for the lifetime of
            // this thunk (also during Init enumeration).
            if let Some(v) = ctx.s0.get(*i) {
                let _ = cache.set(v.clone());
            }
            thunk(a, cache)
        }
        IrKind::OpRef(_) | IrKind::BuiltinRef(_) | IrKind::LocalOpRef(_) | IrKind::Lambda(..) => {
            Slot::Val(eval(ctx, a, env)?)
        }
        _ => thunk(a, OnceLock::new()),
    })
}

/// Does local slot `k` (transitively) stand for a primed expression?
fn slot_primed(env: &Env, k: usize, depth: usize) -> bool {
    if depth > 64 {
        return true;
    }
    match env.try_slot(k) {
        Some(SlotRef::Thunk(t)) => {
            t.ir.is_primed()
                || match &t.ir.kind {
                    IrKind::Local(k2) => slot_primed(&t.env, *k2, depth + 1),
                    _ => false,
                }
        }
        Some(SlotRef::Let(defs, j, _)) => {
            let n = defs.len();
            let b = &defs[j].body;
            b.is_primed()
                || match &b.kind {
                    IrKind::Local(k2) => slot_primed(&env.drop_n(k - (n - 1 - j)), *k2, depth + 1),
                    _ => false,
                }
        }
        _ => false,
    }
}

impl Slot {
    /// A thunk slot with its environment replaced.
    fn with_env(self, e: Env) -> Slot {
        match self {
            Slot::Thunk(t) => Slot::Thunk(Thunk { env: e, ..t }),
            s => s,
        }
    }
}

/// Port of `tlc2.tool.CallStack` / `CallStackTool`: when enabled (only while
/// re-running a failed evaluation), every evaluated expression is pushed on
/// entry and popped on success, so after an error the stack holds the nested
/// expressions being evaluated.
pub mod callstack {
    use crate::ir::IrRef;
    use std::cell::RefCell;
    use std::sync::atomic::Ordering;

    thread_local! {
        static STACK: RefCell<Vec<IrRef>> = const { RefCell::new(Vec::new()) };
        /// CallStack.frozen: set by the first error; later pops are ignored.
        /// (Java stops evaluating once the exception propagates; where the
        /// port swallows an error and continues, pushes are ignored too.)
        static FROZEN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    #[inline]
    pub fn enabled() -> bool {
        super::HOOKS.load(Ordering::Relaxed) & super::HOOK_CALLSTACK != 0
    }

    type InstFrames = std::collections::HashMap<usize, IrRef>;
    static INST_FRAMES: std::sync::RwLock<Option<std::sync::Arc<InstFrames>>> =
        std::sync::RwLock::new(None);

    /// Register the expressions TLC evaluates as the body of a `SubstInNode`
    /// (the definitions of an INSTANCE'd module with declarations, and the
    /// properties found inside them, `Specs.addSubsts`), with the location
    /// of the INSTANCE: `CallStackTool` records the `SubstInNode` as a frame
    /// of its own around the body.
    pub fn set_inst_frames(
        spec: &crate::compile::Spec,
        preds: &std::collections::HashMap<usize, Option<(tla_front::ast::Span, u32)>>,
    ) {
        let mut frames: std::collections::HashMap<(tla_front::ast::Span, u32), IrRef> =
            std::collections::HashMap::new();
        let mut frame = |sp: tla_front::ast::Span, m: u32| {
            frames
                .entry((sp, m))
                .or_insert_with(|| {
                    crate::ir::Ir::new(
                        crate::ir::IrKind::Lit(crate::value::Value::Bool(true)),
                        sp,
                        m,
                    )
                })
                .clone()
        };
        let mut map = InstFrames::new();
        for op in &spec.ops {
            if let (Some((_, sp, m)), Some(b)) = (&op.inst_action, &op.body) {
                if op.fcn.is_none() {
                    map.insert(
                        std::sync::Arc::as_ptr(b) as *const u8 as usize,
                        frame(*sp, *m),
                    );
                }
            }
        }
        for (&k, l) in preds {
            if let Some((sp, m)) = l {
                map.entry(k).or_insert_with(|| frame(*sp, *m));
            }
        }
        *INST_FRAMES.write().unwrap_or_else(|e| e.into_inner()) = Some(std::sync::Arc::new(map));
    }

    /// The `SubstInNode` frame around `ir` (see [`set_inst_frames`]).
    #[cold]
    pub fn inst_frame(ir: &IrRef) -> Option<IrRef> {
        let g = INST_FRAMES.read().unwrap_or_else(|e| e.into_inner());
        g.as_ref()?
            .get(&(std::sync::Arc::as_ptr(ir) as *const u8 as usize))
            .cloned()
    }
    pub fn start() {
        STACK.with(|s| s.borrow_mut().clear());
        FROZEN.with(|f| f.set(false));
        super::fpsrc::clear();
        super::HOOKS.fetch_or(super::HOOK_CALLSTACK, Ordering::Relaxed);
    }
    /// Is anything on the (frozen) call stack? (`CallStackTool.hasCallStack`)
    pub fn has_stack() -> bool {
        STACK.with(|s| !s.borrow().is_empty())
    }
    #[inline]
    pub fn push(ir: &IrRef) {
        if !FROZEN.with(|f| f.get()) {
            STACK.with(|s| s.borrow_mut().push(ir.clone()));
        }
    }
    #[inline]
    pub fn pop() {
        if !FROZEN.with(|f| f.get()) {
            STACK.with(|s| {
                s.borrow_mut().pop();
            });
        }
    }
    /// CallStack.freeze (on the first error).
    #[inline]
    pub fn freeze() {
        FROZEN.with(|f| f.set(true));
    }
    /// `CallStackTool`'s handling of an exception leaving a frame: a
    /// `TLCRuntimeException`, `EvalException` or `FingerprintException`
    /// freezes the stack; any other exception (e.g. `ValueVec`'s
    /// `WrongInvocationException`) just pops the frame (`finally`).
    #[cold]
    pub fn on_error(e: &crate::value::EvalError) {
        if e.is_stateful() || super::fpsrc::has_frames() {
            freeze();
        } else {
            pop();
        }
    }
    /// Stop tracking and render the stack like `CallStack.toString()`.
    pub fn take(spec: &crate::compile::Spec) -> String {
        take_with(spec, &[])
    }
    /// Like `take`, with `extra` frames pushed on top
    /// (`CallStack.freeze(FingerprintException)` pushes the exception's trace).
    pub fn take_with(spec: &crate::compile::Spec, extra: &[IrRef]) -> String {
        super::HOOKS.fetch_and(!super::HOOK_CALLSTACK, Ordering::Relaxed);
        let mut stack = STACK.with(|s| std::mem::take(&mut *s.borrow_mut()));
        stack.extend(extra.iter().cloned());
        // Nodes the port synthesized (no location) are no frames, e.g. the
        // conjunction of Java's separate init Actions
        // (`checker::java_init_preds`).
        stack.retain(|e| e.span.line != 0);
        if stack.is_empty() {
            return "    The error call stack is empty.\n".into();
        }
        let mut out = String::new();
        let mut depth = 0;
        let mut prev: Option<&IrRef> = None;
        for e in &stack {
            if let Some(p) = prev {
                if std::sync::Arc::ptr_eq(p, e) {
                    continue;
                }
            }

            prev = Some(e);
            let sp = e.span;
            out.push_str(&format!(
                "{}. Line {}, column {} to line {}, column {} in {}\n",
                depth,
                sp.line,
                sp.col,
                sp.end_line,
                sp.end_col.saturating_sub(1),
                spec.module_names
                    .get(e.module as usize)
                    .map(|s| s.as_str())
                    .unwrap_or("?")
            ));
            depth += 1;
        }
        out.push('\n');
        out
    }
}

/// Value sources (`Value.setSource`), which Java only records in the
/// `CallStackTool` replay after an error. A runtime error inside a method of
/// a value that has a source becomes a `FingerprintException` whose trace
/// lists the sources of the values it propagated through.
pub mod fpsrc {
    use super::{IrKind, IrRef, Value};
    use crate::builtins::Bi;
    use crate::varc::VArc;
    use std::cell::RefCell;
    use std::collections::HashMap;

    thread_local! {
        static SOURCES: RefCell<HashMap<usize, (Value, IrRef)>> = RefCell::new(HashMap::new());
        static FRAMES: RefCell<Vec<IrRef>> = const { RefCell::new(Vec::new()) };
    }

    pub fn clear() {
        SOURCES.with(|s| s.borrow_mut().clear());
        FRAMES.with(|f| f.borrow_mut().clear());
    }

    fn key(v: &Value) -> Option<usize> {
        Some(match v {
            Value::Set(a) | Value::Tuple(a) => VArc::as_ptr(a) as *const u8 as usize,
            Value::Record(r) => VArc::as_ptr(r) as *const u8 as usize,
            Value::Fcn(f) => VArc::as_ptr(f) as *const u8 as usize,
            Value::Lazy(l) => crate::value::LazyVal::as_ptr(l) as *const u8 as usize,
            Value::FcnLambda(f) => std::sync::Arc::as_ptr(f) as *const u8 as usize,
            _ => return None,
        })
    }

    /// The expression kinds for which `Tool.eval` calls `setSource`.
    fn sourced(ir: &IrRef) -> bool {
        matches!(
            &ir.kind,
            IrKind::Builtin(
                Bi::Subset | Bi::Union | Bi::Domain | Bi::Cup | Bi::Cap | Bi::SetMinus,
                _
            ) | IrKind::Times(_)
                | IrKind::SetEnum(_)
                | IrKind::SetMap(..)
                | IrKind::SetFilter(..)
                | IrKind::FunDef(..)
                | IrKind::FunSet(..)
                | IrKind::Record(..)
                | IrKind::RecordSet(..)
                | IrKind::Tuple(_)
        )
    }

    /// Record `v`'s source (only called while the call stack is tracked).
    pub fn record(ir: &IrRef, v: &Value) {
        if !sourced(ir) {
            return;
        }
        // CallStackTool.eval returns a copy of a SetPredValue or
        // FcnLambdaValue (`new SetPredValue(value, this)`), which has no
        // source.
        match v {
            Value::FcnLambda(_) => return,
            Value::Lazy(l) if matches!(&**l, crate::value::LazySet::Pred(..)) => return,
            _ => {}
        }
        if let Some(k) = key(v) {
            // Value.setSource replaces the source (e.g. DOMAIN f returns f's
            // domain object, whose source becomes the DOMAIN expression).
            SOURCES.with(|s| {
                s.borrow_mut().insert(k, (v.clone(), ir.clone()));
            });
        }
    }

    pub fn source(v: &Value) -> Option<IrRef> {
        if !super::callstack::enabled() {
            return None;
        }
        let k = key(v)?;
        SOURCES.with(|s| s.borrow().get(&k).map(|(_, ir)| ir.clone()))
    }

    /// A method of `v` failed: like `FingerprintException.getNewHead(v, e)`.
    pub fn wrap<T>(v: &Value, r: super::VResult<T>) -> super::VResult<T> {
        if r.is_err() {
            if let Some(src) = source(v) {
                FRAMES.with(|f| f.borrow_mut().push(src));
            }
        }
        r
    }

    /// Has `wrap` recorded a frame (the error became a FingerprintException)?
    pub fn has_frames() -> bool {
        FRAMES.with(|f| !f.borrow().is_empty())
    }

    /// Frames recorded by `wrap` (outermost value first, as `asTrace`).
    pub fn take_frames() -> Vec<IrRef> {
        let mut v = FRAMES.with(|f| std::mem::take(&mut *f.borrow_mut()));
        v.reverse();
        v
    }

    fn components(v: &Value) -> Vec<Value> {
        use crate::value::{FcnDomain, LazySet};
        match v {
            Value::Set(a) | Value::Tuple(a) => a.to_vec(),
            Value::Record(r) => r.values.clone(),
            Value::Fcn(f) => {
                let mut out = match &f.domain {
                    FcnDomain::Values(d) => d.to_vec(),
                    _ => vec![],
                };
                out.extend(f.values.iter().cloned());
                out
            }
            Value::Lazy(l) => match &**l {
                LazySet::SetOfFcns(a, b)
                | LazySet::Cup(a, b)
                | LazySet::Cap(a, b)
                | LazySet::Diff(a, b) => {
                    vec![a.clone(), b.clone()]
                }
                LazySet::SetOfRcds(_, vs) | LazySet::SetOfTuples(vs) => vs.clone(),
                LazySet::Subset(a)
                | LazySet::KSubset(_, a)
                | LazySet::Union(a)
                | LazySet::Seq(a) => vec![a.clone()],
                LazySet::Pred(a, _) => vec![a.clone()],
                LazySet::Unnorm(vs) => vs.clone(),
                _ => vec![],
            },
            _ => vec![],
        }
    }

    /// `FingerprintException.getTrace()` for a value whose fingerprint
    /// failed: the sources of the nested values the failure propagated
    /// through (each failing component, outermost first), rendered innermost
    /// first as `N) <location>`.
    pub fn fingerprint_trace(
        spec: &crate::compile::Spec,
        fp64: &crate::fp64::Fp64,
        v: &Value,
    ) -> String {
        let mut frames: Vec<IrRef> = vec![];
        let mut cur = v.clone();
        loop {
            if let Some(src) = source(&cur) {
                if !matches!(frames.last(), Some(l) if std::sync::Arc::ptr_eq(l, &src)) {
                    frames.push(src);
                }
            }
            let next = components(&cur)
                .into_iter()
                .find(|c| c.fingerprint(fp64, 0).is_err());
            match next {
                Some(c) => cur = c,
                None => break,
            }
        }
        let mut out = String::new();
        for (i, f) in frames.iter().enumerate().rev() {
            out.push_str(&format!("{}) {}\n", i, crate::checker::location(spec, f)));
        }
        out
    }
}

/// Evaluation hooks: [`HOOK_CALLSTACK`] (`CallStackTool`, takes precedence),
/// [`HOOK_DEBUG`] (`DebugTool`), [`HOOK_COVERAGE`] (`-coverage`) and
/// [`HOOK_EAGER`] (the REPL). Zero in normal model checking, so the evaluator
/// pays one relaxed load and branch.
pub static HOOKS: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
pub const HOOK_CALLSTACK: u8 = 1;
pub const HOOK_DEBUG: u8 = 2;
pub const HOOK_COVERAGE: u8 = 4;
/// TLC's construction-time conversion of function constructors
/// (`Tool.evalAppl` OPCODE_nrfs `toFcnRcd()` unless `EvalControl.KeepLazy`,
/// which OPCODE_fa sets for the function it applies), which the model
/// checker's evaluator replaces by lazily represented functions. Used by the
/// REPL (`tlc2.REPL`), where the difference shows: errors in a nested
/// function's body and the order of side effects.
pub const HOOK_EAGER: u8 = 8;

#[inline]
pub fn eval(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    let hooks = HOOKS.load(std::sync::atomic::Ordering::Relaxed);
    if hooks != 0 {
        return eval_hooked(ctx, ir, env, hooks);
    }
    eval_inner(ctx, ir, env)
}

#[cold]
#[inline(never)]
fn eval_hooked(ctx: &Ctx, ir: &IrRef, env: &Env, hooks: u8) -> VResult<Value> {
    if hooks & HOOK_CALLSTACK != 0 {
        return eval_callstack(ctx, ir, env);
    }
    if hooks & HOOK_DEBUG != 0 {
        return crate::debug::eval(ctx, ir, env);
    }
    if crate::coverage::cur() != crate::coverage::NONE {
        return eval_cov(ctx, ir, env);
    }
    if hooks & HOOK_EAGER != 0 {
        return eval_eager(ctx, ir, env);
    }
    eval_inner(ctx, ir, env)
}

/// [`eval`] with [`HOOK_EAGER`]: `Tool.evalAppl` OPCODE_fa evaluates the
/// function with KeepLazy (a function constructor stays a FcnLambdaValue),
/// then the argument, and applies the function with the caller's control
/// (`fcn.apply(argVal, control)`). Function constructors themselves are
/// converted by `make_lambda_fcn`.
#[cold]
#[inline(never)]
fn eval_eager(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    let IrKind::FunApp(f, a) = &ir.kind else {
        return eval_inner(ctx, ir, env);
    };
    if matches!(f.kind, IrKind::RecFcn(_)) {
        return eval_inner(ctx, ir, env);
    }
    // OPCODE_rs (`r.a`, an application to a string literal spanning the
    // whole expression) evaluates the record with the caller's control.
    let rs = matches!(a.kind, IrKind::Lit(Value::Str(_))) && a.span == ir.span;
    let fv = if rs {
        eval(ctx, f, env)?
    } else {
        with_keep_lazy(|| eval(ctx, f, env))?
    };
    let arg = eval(ctx, a, env)?;
    let keep = KEEP_LAZY.with(|k| k.get());
    let fv = match &fv {
        Value::FcnLambda(fl) => match fl.as_any().downcast_ref::<LambdaFcn>() {
            Some(l) if l.keep_lazy != keep => lambda_with_control(l, keep),
            _ => fv,
        },
        _ => fv,
    };
    apply_value(ctx, ir, fv, &arg)
}

/// [`eval`] recording the call stack (`CallStackTool`).
#[cold]
#[inline(never)]
fn eval_callstack(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    let subst = callstack::inst_frame(ir);
    if let Some(f) = &subst {
        callstack::push(f);
    }
    callstack::push(ir);
    // The CallStackTool replay counts too (it shares the cost model).
    let r = if crate::coverage::on() && crate::coverage::cur() != crate::coverage::NONE {
        eval_cov(ctx, ir, env)
    } else {
        eval_inner(ctx, ir, env)
    };
    match &r {
        Ok(v) => {
            fpsrc::record(ir, v);
            callstack::pop();
            if subst.is_some() {
                callstack::pop();
            }
        }
        Err(e) => {
            callstack::on_error(e);
            if subst.is_some() {
                callstack::on_error(e);
            }
        }
    }
    r
}

/// [`eval`] without the debugger hook (`DebugTool` delegating to `Tool`).
pub fn eval_nohook(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    if crate::coverage::on() && crate::coverage::cur() != crate::coverage::NONE {
        return eval_cov(ctx, ir, env);
    }
    eval_inner(ctx, ir, env)
}

/// `Tool.eval` with coverage: an `OpApplNode` is counted in the wrapper the
/// current cost model has for it (`cm.getAndIncrement(expr)`), which is the
/// cost model of its subexpressions.
#[inline(never)]
fn eval_cov(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    use crate::coverage as cov;
    use IrKind::*;
    let saved = cov::cur();
    if saved == cov::NONE || !cov::is_appl(ir) {
        return eval_cov_inner(ctx, ir, env);
    }
    let c = cov::get_and_inc(saved, ir);
    cov::set_cur(c);
    let r = eval_cov_inner(ctx, ir, env);
    cov::set_cur(saved);
    if let Ok(v) = &r {
        // `setSource(expr, new XValue(..., cm))`: the constructors of
        // Tool.evalAppl remember their cost model (UNION and \cup decide in
        // modules.rs).
        let ctor = matches!(
            &ir.kind,
            SetEnum(_)
                | SetMap(..)
                | SetFilter(..)
                | Times(_)
                | RecordSet(..)
                | FunSet(..)
                | Tuple(_)
                | Record(..)
                | Builtin(crate::builtins::Bi::Subset, _)
        );
        if ctor {
            cov::register_value(v, c);
        }
    }
    r
}

/// The evaluation rules that differ when coverage is enabled (TLC's
/// evaluation order and laziness, which the counts reveal).
fn eval_cov_inner(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    use crate::coverage as cov;
    use IrKind::*;
    match &ir.kind {
        // Tool.evalAppl OPCODE_fa: evaluate the function (no fast path).
        FunApp(f, a) if matches!(f.kind, RecFcn(_)) => {
            let fv = with_keep_lazy(|| eval(ctx, f, env))?;
            let arg = eval(ctx, a, env)?;
            fv.apply(&arg)
        }
        Call(id, _)
            if ctx.spec.ops[*id].constant || {
                // A constant-level function definition (processConstantDefns).
                let op = &ctx.spec.ops[*id];
                match &op.fcn {
                    Some((bs, body)) => {
                        op.nargs == 0
                            && !body.uses_state()
                            && !body.is_primed()
                            && bs.iter().all(|b| !b.set().uses_state())
                    }
                    None => false,
                }
            } =>
        {
            // SpecProcessor.processConstantDefns: evaluated before the cost
            // model exists.
            cov::with_cur(cov::NONE, || eval_inner(ctx, ir, env))
        }
        // OPCODE_sa / OPCODE_aa: the subscript is evaluated in both states.
        BoxAction(a, v) | AngleAction(a, v) => {
            let box_ = matches!(ir.kind, BoxAction(..));
            let r = sub_action(ctx, ir, a, env, box_)?;
            if r == box_ {
                return Ok(Value::Bool(box_));
            }
            // eval(args[1], c, s0, TLCState.Empty, ...)
            let c1 = Ctx {
                spec: ctx.spec,
                s0: ctx.s0,
                s1: StateView::None,
                primed: ctx.primed,
            };
            let before = eval(&c1, v, env)?;
            let c2 = Ctx {
                spec: ctx.spec,
                s0: ctx.s1,
                s1: StateView::None,
                primed: true,
            };
            let after = eval(&c2, v, env)?;
            let same = before.equals(&after)?;
            Ok(Value::Bool(if box_ { same } else { !same }))
        }
        SubstPrime(name, e, Some(sr)) if cov::cur() != cov::NONE => {
            // `v'` for a substituted variable `v`: TLC evaluates the prime,
            // then `v` (an OpApplNode) and its LazyValue.
            if let Some(v) = enabled_binding(name) {
                return Ok(v);
            }
            let c = cov::get_and_inc(cov::cur(), e);
            let c2 = Ctx {
                spec: ctx.spec,
                s0: ctx.s1,
                s1: StateView::None,
                primed: true,
            };
            cov::with_cur(c, || eval(&c2, sr, env))
        }
        SubstRef(name, e) => {
            // The LazyValue of the substitution, in the root's cost model.
            let key = cov::subst_key(name, e);
            if let Some(v) = subst_cached(ctx, key) {
                return Ok(v);
            }
            let s = cov::subst(cov::cur(), name, e);
            let r = if s != cov::NONE && cov::is_appl(e) {
                // Every reference has its own copy of the substituted
                // expression; they share the substitution's wrapper.
                cov::inc(s);
                cov::with_cur(s, || eval_cov_inner(ctx, e, env))
            } else {
                cov::with_cur(s, || eval(ctx, e, env))
            };
            if let Ok(v) = &r {
                subst_cache(ctx, key, v);
            }
            r
        }
        // The body of a definition of an INSTANCE with substitutions is a
        // SubstInNode: its substitutions are LazyValues (cachable).
        Call(id, _) if ctx.spec.ops[*id].inst_action.is_some() => {
            let (_, sp, m) = ctx.spec.ops[*id].inst_action.clone().unwrap();
            with_subst_frame((sp, m), || eval_inner(ctx, ir, env))
        }
        CallLocal(k, args) => {
            // An operator argument (LAMBDA or operator name) is applied like a
            // definition: lazy arguments, the body in the call's cost model.
            if let Some((body, benv)) = op_arg_body(ctx, env, *k) {
                let e = bind_args_onto(ctx, args, env, &benv, false)?;
                return eval(ctx, &body, &e);
            }
            eval_inner(ctx, ir, env)
        }
        // OPCODE_eq / OPCODE_noteq: arg1.equals(arg2).
        Eq(a, b) | Neq(a, b) => {
            let x = eval(ctx, a, env)?;
            let y = eval(ctx, b, env)?;
            crate::covcost::equals(&x, &y);
            let r = x.equals(&y)?;
            Ok(Value::Bool(if matches!(ir.kind, Eq(..)) { r } else { !r }))
        }
        // OPCODE_fa: the function is evaluated with EvalControl.KeepLazy.
        FunApp(f, a) if !matches!(f.kind, RecFcn(_)) => {
            if (HOOKS.load(std::sync::atomic::Ordering::Relaxed) & (HOOK_CALLSTACK | HOOK_DEBUG))
                == HOOK_DEBUG
            {
                // Tool.evalAppl OPCODE_fa: the function first, then the argument.
                let fv = with_keep_lazy(|| eval(ctx, f, env))?;
                let arg = eval(ctx, a, env)?;
                return apply_value(ctx, ir, fv, &arg);
            }
            let arg = eval(ctx, a, env)?;
            let fv = with_keep_lazy(|| eval(ctx, f, env))?;
            apply_value(ctx, ir, fv, &arg)
        }
        // OPCODE_fc: [x \in S |-> e] over Reducible domains is converted
        // to a FcnRcdValue at once (unless KeepLazy).
        FunDef(..) => {
            let keep = KEEP_LAZY.with(|k| k.get());
            let v = eval_inner(ctx, ir, env)?;
            if !keep {
                if let Some((dom, cm)) = lambda_dom_cm(&v) {
                    let reducible = match &dom {
                        Value::Set(_) | Value::Interval(..) => true,
                        Value::Lazy(l) => matches!(&**l, LazySet::Unnorm(_)),
                        _ => false,
                    };
                    if reducible && cm != cov::NONE {
                        // toFcnRcd: the domain is enumerated and the body
                        // evaluated for each element.
                        crate::covcost::lambda_to_fcn(&v, &dom, cm);
                        let e = v.to_explicit_fcn()?;
                        cov::register_value(&e, cm);
                        return Ok(e);
                    }
                }
            }
            Ok(v)
        }
        Case(arms, other) => {
            let cm = cov::cur();
            for (c, r) in arms {
                let p = cov::get_tagged(cm, c, cov::TAG_PAIR);
                let b = cov::with_cur(p, || eval(ctx, c, env))?;
                if case_guard(ctx, c, b)? {
                    return cov::with_cur(p, || eval(ctx, r, env));
                }
            }
            match other {
                Some(o) => {
                    let p = cov::get_tagged(cm, o, cov::TAG_PAIR);
                    cov::with_cur(p, || eval(ctx, o, env))
                }
                None => Err(gen_err(format!(
                    "Attempted to evaluate a CASE with no conditions true.\n{}",
                    crate::checker::location(ctx.spec, ir)
                ))),
            }
        }
        Record(shape, vals) => {
            let cm = cov::cur();
            let mut values = Vec::with_capacity(vals.len());
            for v in vals {
                let p = cov::get_tagged(cm, v, cov::TAG_PAIR);
                values.push(cov::with_cur(p, || eval(ctx, v, env))?);
            }
            crate::value::record_value_clinit();
            Ok(Value::Record(VArc::new(crate::value::Record::with_shape(
                shape, values,
            ))))
        }
        RecordSet(names, vals) => {
            let cm = cov::cur();
            let mut fs: Vec<(IStr, Value)> = Vec::with_capacity(names.len());
            for (n, v) in names.iter().zip(vals.iter()) {
                let p = cov::get_tagged(cm, v, cov::TAG_PAIR);
                fs.push((*n, cov::with_cur(p, || eval(ctx, v, env))?));
            }
            fs.sort_by_key(|a| a.0);
            let (ns, vs) = fs.into_iter().unzip();
            Ok(Value::lazy(LazySet::SetOfRcds(ns, vs)))
        }
        _ => eval_inner(ctx, ir, env),
    }
}

/// Evaluate `ir` in the current cost model without counting it (TLC's
/// `OpValue.eval` of a standard-module operator in getInitStates /
/// getNextStates, which counts the arguments only).
pub fn eval_uncounted(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    eval_cov_inner(ctx, ir, env)
}

/// The cached value of a substitution's LazyValue (`LazyValue.cache`).
struct SubstCache {
    s0: Option<Arc<Vec<Option<Value>>>>,
    s1: Option<Arc<Vec<Option<Value>>>>,
    primed: bool,
    val: Value,
}

/// The LazyValues of the substitutions of one evaluation of a SubstInNode
/// (coverage: a cached value is not evaluated, so not counted).
struct SubstFrame {
    inst: (tla_front::ast::Span, u32),
    cache: std::collections::HashMap<usize, SubstCache>,
}

thread_local! {
    static SUBST_FRAMES: std::cell::RefCell<Vec<SubstFrame>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Evaluate `f` in the SubstInNode of the INSTANCE at `inst` (a new one
/// unless already inside it).
pub fn with_subst_frame<R>(inst: (tla_front::ast::Span, u32), f: impl FnOnce() -> R) -> R {
    let inside = SUBST_FRAMES.with(|fs| fs.borrow().last().map(|x| x.inst) == Some(inst));
    if inside {
        return f();
    }
    SUBST_FRAMES.with(|fs| {
        fs.borrow_mut().push(SubstFrame {
            inst,
            cache: Default::default(),
        })
    });
    let r = f();
    SUBST_FRAMES.with(|fs| fs.borrow_mut().pop());
    r
}

/// `TLCState.isSubset(cur, cached)`.
fn state_subset(cur: &StateView, cached: &Option<Arc<Vec<Option<Value>>>>) -> bool {
    match cached {
        None => true,
        Some(c) => c.iter().enumerate().all(|(i, v)| match v {
            None => true,
            Some(v) => match cur.get(i) {
                Some(x) => x.equals(v).unwrap_or(false),
                None => false,
            },
        }),
    }
}

/// `LazyValue.getCachedValue` of the substitution `e`.
fn subst_cached(ctx: &Ctx, key: usize) -> Option<Value> {
    SUBST_FRAMES.with(|fs| {
        let fs = fs.borrow();
        let c = fs.last()?.cache.get(&key)?;
        (c.primed == ctx.primed && state_subset(&ctx.s0, &c.s0) && state_subset(&ctx.s1, &c.s1))
            .then(|| c.val.clone())
    })
}

/// `LazyValue.getValue` caches the value it computed.
fn subst_cache(ctx: &Ctx, key: usize, v: &Value) {
    SUBST_FRAMES.with(|fs| {
        if let Some(f) = fs.borrow_mut().last_mut() {
            f.cache.insert(
                key,
                SubstCache {
                    s0: ctx.s0.snapshot(),
                    s1: ctx.s1.snapshot(),
                    primed: ctx.primed,
                    val: v.clone(),
                },
            );
        }
    })
}

thread_local! {
    /// EvalControl.KeepLazy (coverage): the function of an application is
    /// being evaluated.
    static KEEP_LAZY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn with_keep_lazy<R>(f: impl FnOnce() -> R) -> R {
    with_keep_lazy_as(true, f)
}

/// Evaluate with (or without) EvalControl.KeepLazy, which, like TLC's
/// `control`, reaches everything evaluated in the meantime.
fn with_keep_lazy_as<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let saved = KEEP_LAZY.with(|k| k.replace(on));
    let r = f();
    KEEP_LAZY.with(|k| k.set(saved));
    r
}

/// Tool OPCODE_fa (or OPCODE_rs for `r.a`, compiled to an application to a
/// string literal spanning the whole expression): `fv` is not a function.
#[cold]
#[inline(never)]
fn non_fcn_err(ctx: &Ctx, ir: &IrRef, fv: &Value) -> EvalError {
    if let IrKind::FunApp(_, a) = &ir.kind {
        if let IrKind::Lit(f @ Value::Str(_)) = &a.kind {
            if a.span == ir.span {
                return gen_err(format!(
                    "Attempted to select field {} from a non-record value {}\n{}",
                    ppr(f),
                    ppr(fv),
                    crate::checker::location(ctx.spec, ir)
                ));
            }
        }
    }
    gen_err(format!(
        "A non-function ({}) was applied as a function.\n{}",
        kind_string(fv),
        crate::checker::location(ctx.spec, ir)
    ))
}

/// Tool.evalAppl OPCODE_fa: apply `fv` to `arg`.
fn apply_value(ctx: &Ctx, ir: &IrRef, fv: Value, arg: &Value) -> VResult<Value> {
    if !fv.is_fcn_like() {
        return Err(non_fcn_err(ctx, ir, &fv));
    }
    fv.apply(arg).map_err(|e| select_err(ctx, ir, &fv, e))
}

/// `RecordValue.apply`'s error for a missing field `a` of the record `fv`.
#[cold]
#[inline(never)]
fn record_miss(fv: &Value, a: &IrKind) -> EvalError {
    match a {
        IrKind::Lit(v) => match fv.apply(v) {
            Err(e) => e,
            Ok(_) => unreachable!("record_miss of an existing field"),
        },
        _ => unreachable!(),
    }
}

/// The error `e` of applying `fv` in `ir`: Tool OPCODE_rs (`r.a`, compiled
/// to an application to a string literal spanning the whole expression)
/// reports a missing field of a record itself, with the location (not of a
/// `FcnRcdValue` kept as a record, [`Record::fcn`]: `FcnRcdValue.apply`'s
/// error).
#[cold]
#[inline(never)]
pub(crate) fn select_err(ctx: &Ctx, ir: &IrRef, fv: &Value, e: EvalError) -> EvalError {
    if let (Value::Record(r), IrKind::FunApp(_, a)) = (fv, &ir.kind) {
        if let IrKind::Lit(f @ Value::Str(s)) = &a.kind {
            // A FcnRcdValue (`r.fcn`) reports FcnRcdValue.apply's error.
            if a.span == ir.span && !r.fcn && !r.names.contains(s) {
                return gen_err(format!(
                    "Attempted to select nonexistent field {} from the record\n{}\n{}",
                    ppr(f),
                    ppr(fv),
                    crate::checker::location(ctx.spec, ir)
                ));
            }
        }
    }
    e
}

/// The domain and cost model of a lazily represented function without
/// EXCEPTs.
fn lambda_dom_cm(v: &Value) -> Option<(Value, u32)> {
    if let Value::FcnLambda(fl) = v {
        if let Some(l) = fl.as_any().downcast_ref::<LambdaFcn>() {
            if l.excepts.is_empty() {
                return Some((l.domain.clone(), l.cm));
            }
        }
    }
    None
}

/// The cost model of a lazily represented function (`FcnLambdaValue.cm`).
pub fn lambda_cm(v: &Value) -> u32 {
    if let Value::FcnLambda(fl) = v {
        if let Some(l) = fl.as_any().downcast_ref::<LambdaFcn>() {
            return l.cm;
        }
    }
    crate::coverage::NONE
}

/// `FcnLambdaValue.toFcnRcd` when a state is normalized: the function's
/// cost model counts its domain, whose enumeration is counted too.
pub fn cov_normalize_cost(v: &Value) {
    if let Value::FcnLambda(fl) = v {
        if let Some(l) = fl.as_any().downcast_ref::<LambdaFcn>() {
            if l.cm != crate::coverage::NONE && l.excepts.is_empty() {
                crate::covcost::lambda_to_fcn(v, &l.domain, l.cm);
            }
        }
    }
}

/// The definition an operator argument in slot `k` stands for: (body,
/// environment of the body without the arguments).
fn op_arg_body(ctx: &Ctx, env: &Env, k: usize) -> Option<(IrRef, Env)> {
    let _ = ctx;
    let (ir, e) = match env.resolved(k) {
        SlotRef::Thunk(t) => (t.ir.clone(), t.env.clone()),
        _ => return None,
    };
    op_arg_ir(&ir, &e, 0)
}

fn op_arg_ir(ir: &IrRef, env: &Env, depth: usize) -> Option<(IrRef, Env)> {
    if depth > 64 {
        return None;
    }
    match &ir.kind {
        IrKind::Lambda(_, body) => Some((body.clone(), env.clone())),
        IrKind::Local(k) => match env.resolved(*k) {
            SlotRef::Thunk(t) => op_arg_ir(&t.ir.clone(), &t.env.clone(), depth + 1),
            _ => None,
        },
        _ => None,
    }
}

/// Hot node kinds, kept small so the (recursive) evaluator's stack frame
/// stays small; everything else, and every error path, is in `eval_cold`.
/// Each arm either completes or hands the node to `eval_cold` before
/// evaluating anything, so no subexpression is evaluated twice.
#[inline]
fn eval_inner(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    use IrKind::*;
    match &ir.kind {
        Lit(v) => Ok(v.clone()),
        Var(i) => match ctx.s0.get(*i) {
            Some(v) => Ok(v.clone()),
            None => eval_cold(ctx, ir, env),
        },
        PrimedVar(i) => match ctx.s1.get(*i) {
            Some(v) => Ok(v.clone()),
            None => eval_cold(ctx, ir, env),
        },
        Local(k) => lookup(ctx, env, *k),
        Call(id, args) => eval_call(ctx, *id, args, env),
        Builtin(b, args) => eval_builtin_ir(ctx, ir, *b, args, env),
        And(items) => {
            for (i, it) in items.iter().enumerate() {
                match eval(ctx, it, env)? {
                    Value::Bool(true) => {}
                    Value::Bool(false) => return Ok(FALSE),
                    v => return Err(junction_err(ctx, ir, items, i, &v, true)),
                }
            }
            Ok(TRUE)
        }
        Or(items) => {
            for (i, it) in items.iter().enumerate() {
                match eval(ctx, it, env)? {
                    Value::Bool(false) => {}
                    Value::Bool(true) => return Ok(TRUE),
                    v => return Err(junction_err(ctx, ir, items, i, &v, false)),
                }
            }
            Ok(FALSE)
        }
        Not(a) => match eval(ctx, a, env)? {
            Value::Bool(b) => Ok(Value::Bool(!b)),
            v => Err(not_err(ctx, ir, &v)),
        },
        Eq(a, b) => Ok(Value::Bool(eval(ctx, a, env)?.equals(&eval(ctx, b, env)?)?)),
        Neq(a, b) => Ok(Value::Bool(
            !eval(ctx, a, env)?.equals(&eval(ctx, b, env)?)?,
        )),
        In(a, b) => Ok(Value::Bool(eval_in(ctx, a, b, env)?)),
        NotIn(a, b) => Ok(Value::Bool(!eval_in(ctx, a, b, env)?)),
        If(c, a, b) => {
            if if_cond(ctx, ir, eval(ctx, c, env)?)? {
                eval(ctx, a, env)
            } else {
                eval(ctx, b, env)
            }
        }
        FunApp(f, a) => eval_fun_app(ctx, ir, f, a, env),
        _ => eval_cold(ctx, ir, env),
    }
}

/// Hot path for `f[a]` (and record field access `r.field`): kept out of
/// `eval_inner`'s stack frame (`#[inline(never)]`) while avoiding `eval_cold`'s
/// large 35-arm frame, and borrowing `f` (`Var`) + `a` (`Lit`/`ValNode`) without
/// cloning when hooks/coverage are off.
#[inline(never)]
fn eval_fun_app(ctx: &Ctx, ir: &IrRef, f: &IrRef, a: &IrRef, env: &Env) -> VResult<Value> {
    use IrKind::*;
    if HOOKS.load(std::sync::atomic::Ordering::Relaxed) == 0 {
        // Fast path: borrow `f` when it's a state variable (`pc[self]`, `rmState[rm]`)
        // or a value local (`m.type`, `m.rm`, `f[x]`), and borrow `a` when it's a
        // literal or value local.
        let borrowed_f = match &f.kind {
            Var(i) => ctx.s0.get(*i),
            Local(k) => match env.resolved(*k) {
                SlotRef::Val(v) => Some(v),
                _ => None,
            },
            _ => None,
        };
        if let Some(fv) = borrowed_f {
            if let Lit(Value::Str(field)) = &a.kind {
                if let Value::Record(r) = fv {
                    if let Some(i) = r.names.iter().position(|n| n == field) {
                        return Ok(r.values[i].clone());
                    }
                    return Err(select_err(ctx, ir, fv, record_miss(fv, &a.kind)));
                }
            }
            if fv.is_fcn_like() {
                match &a.kind {
                    Lit(v) => return fv.apply(v),
                    Local(k) => {
                        if let SlotRef::Val(v) = env.resolved(*k) {
                            return fv.apply(v);
                        }
                    }
                    _ => {}
                }
                let arg = eval(ctx, a, env)?;
                return fv.apply(&arg);
            }
        }
        if matches!(f.kind, RecFcn(_)) {
            return eval_cold(ctx, ir, env);
        }
        if let Lit(v) = &a.kind {
            let fv = eval(ctx, f, env)?;
            if let Value::Str(field) = v {
                if let Value::Record(r) = &fv {
                    if let Some(i) = r.names.iter().position(|n| n == field) {
                        return Ok(r.values[i].clone());
                    }
                    return Err(select_err(ctx, ir, &fv, record_miss(&fv, &a.kind)));
                }
            }
            if !fv.is_fcn_like() {
                return Err(non_fcn_err(ctx, ir, &fv));
            }
            return fv.apply(v);
        }
        let arg = eval(ctx, a, env)?;
        let fv = eval(ctx, f, env)?;
        if !fv.is_fcn_like() {
            return Err(non_fcn_err(ctx, ir, &fv));
        }
        return fv.apply(&arg);
    }
    eval_cold(ctx, ir, env)
}

/// `a \in b`, without building `b` when it need not exist: a set of literals is built once
/// (see `Ir::literal_set`), and `x \in [D -> R]` is tested on D and R (evaluated as
/// building `[D -> R]` would, in the same order) instead of allocating the set of functions
/// for each test (TypeOK's conjuncts, for every new state).
#[inline]
fn eval_in(ctx: &Ctx, a: &IrRef, b: &IrRef, env: &Env) -> VResult<bool> {
    let x = eval(ctx, a, env)?;
    if let Some(s) = b.literal_set() {
        return s.member(&x);
    }
    if let IrKind::FunSet(da, ra) = &b.kind {
        if HOOKS.load(std::sync::atomic::Ordering::Relaxed) == 0 {
            let d = eval(ctx, da, env)?;
            let r = eval(ctx, ra, env)?;
            let whole = || Value::lazy(LazySet::SetOfFcns(d.clone(), r.clone()));
            return match crate::value::fcn_set_member(&x, &d, &r, whole) {
                Ok(b) => Ok(b),
                // As `Value::member` reports it: with the set of functions as the source.
                Err(e) => fpsrc::wrap(&whole(), Err(e)),
            };
        }
    }
    eval(ctx, b, env)?.member(&x)
}

/// User-defined operator application.
#[inline(never)]
fn eval_call(ctx: &Ctx, id: OpId, args: &[IrRef], env: &Env) -> VResult<Value> {
    let op = &ctx.spec.ops[id];
    if op.special {
        if op.constant {
            if let Some(v) = op.cached.get() {
                return Ok(v.clone());
            }
            if let Some(sa) = &op.subst_of {
                return eval_subst_alias(ctx, op, sa);
            }
            crate::stack::check()?;
            let v = eval(ctx, op.body.as_ref().unwrap(), &Env::empty())?;
            // SpecProcessor.evalConstantDefn deep-normalizes constant definitions.
            let v = v.deep_normalize().unwrap_or(v);
            // Evaluated once and used by every worker for the rest of the run.
            v.make_immortal();
            let _ = op.cached.set(v.clone());
            return Ok(v);
        }
        // A RECURSIVE operator.
        crate::stack::check()?;
    }
    let env2 = bind_args(ctx, args, env)?;
    match &op.body {
        Some(b) => eval(ctx, b, &env2),
        None => Err(gen_err(format!("Operator {} has no body", op.name))),
    }
}

/// A reference `c` to `c <- d` whose alias may cache (see
/// `compile::SubstAlias`): `d`'s body, evaluated afresh (Tool.evalAppl, no
/// deep normalization); the first result is kept if it is stateless.
#[cold]
#[inline(never)]
fn eval_subst_alias(
    ctx: &Ctx,
    op: &crate::compile::OpInfo,
    sa: &crate::compile::SubstAlias,
) -> VResult<Value> {
    use std::sync::atomic::Ordering::Relaxed;
    let v = eval(ctx, op.body.as_ref().unwrap(), &Env::empty())?;
    if !sa.no_cache.load(Relaxed) {
        if v.is_stateless() {
            // (Its sets normalized: an unnormalized one would be sorted again
            // at every use.)
            let c = v.normalize_sets()?;
            c.make_immortal();
            let _ = op.cached.set(c);
        } else {
            sa.no_cache.store(true, Relaxed);
        }
    }
    Ok(v)
}

#[inline(never)]
fn eval_cold(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    use IrKind::*;
    if HOOKS.load(std::sync::atomic::Ordering::Relaxed) == 0 {
        if let Some(v) = ir.folded.get() {
            return Ok(v.clone());
        }
    }
    match &ir.kind {
        Lit(v) => Ok(v.clone()),
        Var(i) => match ctx.s0.get(*i) {
            Some(v) => Ok(v.clone()),
            // Tool.evalAppl: an undefined variable under EvalControl.Primed (but
            // not Enabled) is a WF_v(A)/SF_v(A) whose A leaves part of v unspecified.
            None if PRIMED_CONTROL.with(|c| c.get()) => Err(EvalError::assert_code(
                crate::ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE,
                vec![ctx.spec.vars[*i].to_string(), crate::checker::location(ctx.spec, ir)],
            )),
            None => Err(EvalError::assert_code(
                crate::ec::TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR,
                vec![ctx.spec.vars[*i].to_string(), crate::checker::location(ctx.spec, ir)],
            )),
        },
        PrimedVar(i) => match ctx.s1.get(*i) {
            Some(v) => Ok(v.clone()),
            // Tool.evalPrime evaluates the variable (located without the
            // prime) in the next state.
            None => {
                let name = ctx.spec.vars[*i].to_string();
                let sp = ir.span;
                let var = crate::ir::Ir::new(
                    Lit(Value::Bool(true)),
                    tla_front::ast::Span {
                        line: sp.line,
                        col: sp.col,
                        end_line: sp.line,
                        end_col: sp.col + name.chars().count() as u32,
                    },
                    ir.module,
                );
                Err(EvalError::assert_code(
                    crate::ec::TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR,
                    vec![name, crate::checker::location(ctx.spec, &var)],
                ))
            }
        },
        Prime(e) => {
            let c2 = Ctx { spec: ctx.spec, s0: ctx.s1, s1: StateView::None, primed: true };
            eval(&c2, e, env)
        }
        Local(k) => lookup(ctx, env, *k),
        Closed(e, cenv) => eval(ctx, e, cenv),
        SubstPrime(name, e, _) => match enabled_binding(name) {
            Some(v) => Ok(v),
            None => eval(ctx, e, env),
        },
        SubstRef(name, e) => {
            if ctx.primed {
                if let Some(v) = enabled_binding(name) {
                    return Ok(v);
                }
            }
            eval(ctx, e, env)
        }
        Call(id, args) => eval_call(ctx, *id, args, env),
        RecFcn(id) => {
            let op = &ctx.spec.ops[*id];
            // A constant function definition evaluated at startup
            // (SpecProcessor.processConstantDefns).
            if let Some(v) = op.cached.get() {
                return Ok(v.clone());
            }
            let (bounds, body) = op.fcn.as_ref().unwrap();
            make_lambda_fcn(ctx, bounds, body, &Env::empty(), op.recursive)
        }
        CallLocal(k, args) => call_local(ctx, env, *k, args),
        ApplyOp(f, args) => {
            let fv = eval(ctx, f, env)?;
            if !matches!(fv, Value::Op(_)) {
                // Tool.evalAppl: a non-OpValue (see call_local) is the result.
                return Ok(fv);
            }
            // Like Java, a user-defined operator (or LAMBDA) argument is an
            // OpDefNode whose application binds its arguments as LazyValues
            // (Tool.evalAppl: getOpContext), so `v'` of a parameter `v`
            // re-evaluates the argument primed (with the debugger: frames in
            // the order Java pushes).
            if let Value::Op(o) = &fv {
                if let Some(r) = o.call_lazy(ctx, args, env) {
                    return r;
                }
            }
            let vals = args.iter().map(|a| eval(ctx, a, env)).collect::<VResult<Vec<_>>>()?;
            match fv {
                Value::Op(o) => o.call(&vals),
                v => Err(gen_err(format!("Attempted to apply non-operator {}", ppr(&v)))),
            }
        }
        Builtin(b, args) => eval_builtin_ir(ctx, ir, *b, args, env),
        OpRef(id) => Ok(Value::op(Closure {
            spec: ctx.spec.clone(),
            kind: ClosureKind::Op(*id),
            s0: ctx.s0.snapshot(),
            s1: ctx.s1.snapshot(),
        })),
        BuiltinRef(b) => Ok(Value::op(Closure {
            spec: ctx.spec.clone(),
            kind: ClosureKind::Builtin(*b),
            s0: None,
            s1: None,
        })),
        LocalOpRef(k) => {
            match env.slot(*k) {
                SlotRef::Let(defs, j, _) => {
                    let n = defs.len();
                    let def_env = env.drop_n(*k - (n - 1 - j));
                    Ok(Value::op(Closure {
                        spec: ctx.spec.clone(),
                        kind: ClosureKind::Let(defs.clone(), j, def_env),
                        s0: ctx.s0.snapshot(),
                        s1: ctx.s1.snapshot(),
                    }))
                }
                _ => lookup(ctx, env, *k),
            }
        }
        Lambda(n, body) => Ok(Value::op(Closure {
            spec: ctx.spec.clone(),
            kind: ClosureKind::Lambda(*n, body.clone(), env.clone(), ir.span),
            s0: ctx.s0.snapshot(),
            s1: ctx.s1.snapshot(),
        })),
        And(items) => {
            for (i, it) in items.iter().enumerate() {
                match eval(ctx, it, env)? {
                    Value::Bool(true) => {}
                    Value::Bool(false) => return Ok(FALSE),
                    v => return Err(junction_err(ctx, ir, items, i, &v, true)),
                }
            }
            Ok(TRUE)
        }
        Or(items) => {
            for (i, it) in items.iter().enumerate() {
                match eval(ctx, it, env)? {
                    Value::Bool(false) => {}
                    Value::Bool(true) => return Ok(TRUE),
                    v => return Err(junction_err(ctx, ir, items, i, &v, false)),
                }
            }
            Ok(FALSE)
        }
        Not(a) => match eval(ctx, a, env)? {
            Value::Bool(b) => Ok(Value::Bool(!b)),
            v => Err(not_err(ctx, ir, &v)),
        },
        Implies(a, b) => {
            match eval(ctx, a, env)? {
                Value::Bool(false) => return Ok(TRUE),
                Value::Bool(true) => {}
                v => return Err(implies_err(ctx, ir, true, &v)),
            }
            match eval(ctx, b, env)? {
                Value::Bool(y) => Ok(Value::Bool(y)),
                v => Err(implies_err(ctx, ir, false, &v)),
            }
        }
        Equiv(a, b) => {
            // OPCODE_equiv: both sides are evaluated before they are checked.
            let x = eval(ctx, a, env)?;
            let y = eval(ctx, b, env)?;
            match (x, y) {
                (Value::Bool(x), Value::Bool(y)) => Ok(Value::Bool(x == y)),
                _ => Err(equiv_err(ctx, ir)),
            }
        }
        Eq(a, b) => Ok(Value::Bool(eval(ctx, a, env)?.equals(&eval(ctx, b, env)?)?)),
        Neq(a, b) => Ok(Value::Bool(!eval(ctx, a, env)?.equals(&eval(ctx, b, env)?)?)),
        In(a, b) => Ok(Value::Bool(eval_in(ctx, a, b, env)?)),
        NotIn(a, b) => Ok(Value::Bool(!eval_in(ctx, a, b, env)?)),
        If(c, a, b) => {
            if if_cond(ctx, ir, eval(ctx, c, env)?)? {
                eval(ctx, a, env)
            } else {
                eval(ctx, b, env)
            }
        }
        Case(arms, other) => {
            for (c, r) in arms {
                if case_guard(ctx, c, eval(ctx, c, env)?)? {
                    return eval(ctx, r, env);
                }
            }
            match other {
                Some(o) => eval(ctx, o, env),
                None => Err(gen_err(format!(
                    "Attempted to evaluate a CASE with no conditions true.\n{}",
                    crate::checker::location(ctx.spec, ir)
                ))),
            }
        }
        Let(defs, body) => {
            let env2 = push_let(env, defs);
            eval(ctx, body, &env2)
        }
        Forall(bounds, body) => {
            let mut res = true;
            for_each_binding(ctx, bounds, env, &mut |e| {
                if !quant_body(ctx, ir, eval(ctx, body, e)?)? {
                    res = false;
                    return Ok(false);
                }
                Ok(true)
            })?;
            Ok(Value::Bool(res))
        }
        Exists(bounds, body) => {
            let mut res = false;
            for_each_binding(ctx, bounds, env, &mut |e| {
                if quant_body(ctx, ir, eval(ctx, body, e)?)? {
                    res = true;
                    return Ok(false);
                }
                Ok(true)
            })?;
            Ok(Value::Bool(res))
        }
        Choose(b, body) => {
            let mut found = None;
            CHOOSE_BOUND.with(|c| c.set((Arc::as_ptr(b.set()) as usize, ir.span, ir.module)));
            for_each_binding_direct(ctx, std::slice::from_ref(b), env, &mut |e| {
                if quant_body(ctx, ir, eval(ctx, body, e)?)? {
                    // Recover the bound value(s).
                    found = Some(match b {
                        BoundIr::Names(1, _) => lookup(ctx, e, 0)?,
                        BoundIr::Names(n, _) | BoundIr::Tuple(n, _) => {
                            let mut v = vec![];
                            for k in (0..*n).rev() {
                                v.push(lookup(ctx, e, k)?);
                            }
                            Value::tuple(v)
                        }
                    });
                    return Ok(false);
                }
                Ok(true)
            })?;
            match found {
                Some(v) => Ok(v),
                None => Err(gen_err(format!(
                    "Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no element of S satisfied P.\n{}",
                    crate::checker::location(ctx.spec, ir)
                ))),
            }
        }
        Fail(m) => Err(EvalError::new(m.clone())),
        StackOverflow(call) => eval_cyclic_redefinition(ctx, call.as_ref(), env),
        ChooseUnbounded(_) => Err(gen_err(format!(
            "TLC attempted to evaluate an unbounded CHOOSE.\nMake sure that the expression is of form CHOOSE x \\in S: P(x).\n{}",
            crate::checker::location(ctx.spec, ir)
        ))),
        SetEnum(items) => {
            if let Some(v) = ir.literal_set() {
                return Ok(v.clone());
            }
            let v = items.iter().map(|i| eval(ctx, i, env)).collect::<VResult<Vec<_>>>()?;
            // Tool OPCODE_se: new SetEnumValue(vals, false).
            Ok(Value::set_enum(v, false))
        }
        SetFilter(b, p) => {
            let set = eval(ctx, b.set(), env)?;
            // Tool OPCODE_sso: a Reducible S (enumerated set / interval) is
            // filtered eagerly in S's enumeration order; anything else becomes a
            // lazy SetPredValue (membership evaluates P only for that element).
            let reducible = match &set {
                Value::Set(_) | Value::Interval(..) => true,
                Value::Lazy(l) => matches!(&**l, LazySet::Unnorm(_)),
                _ => false,
            };
            if reducible {
                let mut out = vec![];
                // new ValueVec()
                let lim = crate::value::vv_limit(crate::value::VV_DEFAULT);
                if crate::coverage::on() {
                    // OPCODE_sso: inVal.elements() to the end.
                    crate::covcost::direct(&set, false, u64::MAX);
                }
                let mut env_slot: Option<Env> = None;
                for x in set.elements()? {
                    let pv = match b {
                        BoundIr::Names(..) => {
                            let e = match env_slot.as_mut() {
                                Some(e) => {
                                    e.replace_top(x.clone());
                                    e
                                }
                                None => env_slot.insert(env.push(x.clone())),
                            };
                            eval(ctx, p, e)?
                        }
                        BoundIr::Tuple(n, _) => {
                            let t = x.as_seq()?.ok_or_else(|| {
                                gen_err(format!("Attempted to bind a tuple pattern to non-tuple {}", ppr(&x)))
                            })?;
                            if t.len() != *n {
                                return Err(gen_err(format!("Tuple pattern of length {} bound to {}", n, ppr(&x))));
                            }
                            let mut e = env.clone();
                            for v in t.iter() {
                                e = e.push(v.clone());
                            }
                            eval(ctx, p, &e)?
                        }
                    };
                    let Value::Bool(pb) = pv else {
                        return Err(filter_pred_err(ctx.spec, p, &pv));
                    };
                    if pb {
                        crate::value::vv_push(&mut out, x, lim)?;
                    }
                }
                // Tool OPCODE_sso: new SetEnumValue(vals, inVal.isNormalized()).
                return Ok(Value::set_enum(out, set.is_normalized()));
            }
            let st = ctx.primed || p.uses_state() || env_needs_state(env);
            Ok(Value::lazy(LazySet::Pred(
                set,
                Arc::new(FilterPred {
                    spec: ctx.spec.clone(),
                    body: p.clone(),
                    tuple: match b {
                        BoundIr::Tuple(n, _) => Some(*n),
                        _ => None,
                    },
                    env: env.clone(),
                    s0: if st { ctx.s0.snapshot() } else { None },
                    s1: if st { ctx.s1.snapshot() } else { None },
                    primed: ctx.primed,
                    cm: cur_cm(),
                }),
            )))
        }
        SetMap(body, bounds) => {
            let mut out = vec![];
            // Tool OPCODE_soa: new ValueVec()
            let lim = crate::value::vv_limit(crate::value::VV_DEFAULT);
            for_each_binding(ctx, bounds, env, &mut |e| {
                let v = eval(ctx, body, e)?;
                crate::value::vv_push(&mut out, v, lim)?;
                Ok(true)
            })?;
            // Tool OPCODE_soa: new SetEnumValue(vals, false).
            Ok(Value::set_enum(out, false))
        }
        Tuple(items) => Ok(Value::tuple(items.iter().map(|i| eval(ctx, i, env)).collect::<VResult<Vec<_>>>()?)),
        // TLC represents [x \in S |-> e] lazily (FcnLambdaValue): entries are
        // only computed when applied or when the function is normalized.
        FunDef(bounds, body) => make_lambda_fcn(ctx, bounds, body, env, false),
        FunSet(a, b) => {
            let d = eval(ctx, a, env)?;
            let r = eval(ctx, b, env)?;
            Ok(Value::lazy(LazySet::SetOfFcns(d, r)))
        }
        FunApp(f, a)
            if (HOOKS.load(std::sync::atomic::Ordering::Relaxed)
                & (HOOK_CALLSTACK | HOOK_DEBUG))
                == HOOK_DEBUG =>
        {
            // Tool.evalAppl OPCODE_fa: the function first, then the argument.
            let fv = eval(ctx, f, env)?;
            let arg = eval(ctx, a, env)?;
            apply_value(ctx, ir, fv, &arg)
        }
        FunApp(f, a) => {
            let arg = eval(ctx, a, env)?;
            // A state variable (`pc[self]`) is applied where it is, not cloned (which would
            // update its reference count) and dropped again.
            if let Var(i) = &f.kind {
                if let Some(fv) = ctx.s0.get(*i) {
                    if fv.is_fcn_like() {
                        return fv.apply(&arg).map_err(|e| select_err(ctx, ir, fv, e));
                    }
                }
            }
            // Fast path for recursive function definitions.
            if let RecFcn(id) = &f.kind {
                if ctx.spec.ops[*id].recursive {
                    crate::stack::check()?;
                }
                if let Some(fv) = ctx.spec.ops[*id].cached.get() {
                    return fv.apply(&arg);
                }
                let (bounds, body) = ctx.spec.ops[*id].fcn.as_ref().unwrap();
                let dom = fcn_domain(ctx, bounds, &Env::empty())?;
                if !dom.member(&arg)? {
                    return Err(gen_err(format!(
                        "Attempted to apply function:\n{}\nto argument {}, which is not in the domain of the function.",
                        ctx.spec.ops[*id].name,
                        ppr(&arg)
                    )));
                }
                let e = bind_fcn_arg(bounds, &Env::empty(), &arg)?;
                return eval(ctx, body, &e);
            }
            let fv = eval(ctx, f, env)?;
            // Tool.evalAppl OPCODE_fa
            apply_value(ctx, ir, fv, &arg)
        }
        Record(shape, vals) => {
            let mut values = Vec::with_capacity(vals.len());
            for v in vals {
                values.push(eval(ctx, v, env)?);
            }
            crate::value::record_value_clinit();
            Ok(Value::Record(VArc::new(crate::value::Record::with_shape(
                shape, values,
            ))))
        }
        RecordSet(names, vals) => {
            let mut fs: Vec<(IStr, Value)> = Vec::with_capacity(names.len());
            for (n, v) in names.iter().zip(vals.iter()) {
                fs.push((*n, eval(ctx, v, env)?));
            }
            fs.sort_by_key(|a| a.0);
            let (ns, vs) = fs.into_iter().unzip();
            Ok(Value::lazy(LazySet::SetOfRcds(ns, vs)))
        }
        Except(f, upds) => {
            let mut cur = eval(ctx, f, env)?;
            let base = if crate::value::needs_terse_except() {
                Some(cur.clone())
            } else {
                None
            };
            for (path, val) in upds {
                let ok = if path.len() == 1 {
                    let k = match &path[0] {
                        PathElem::Field(v) => v.clone(),
                        PathElem::Index(i) => eval(ctx, i, env)?,
                    };
                    except_update(ctx, &mut cur, std::slice::from_ref(&k), val, env)?
                } else {
                    let keys = path
                        .iter()
                        .map(|p| match p {
                            PathElem::Field(v) => Ok(v.clone()),
                            PathElem::Index(i) => eval(ctx, i, env),
                        })
                        .collect::<VResult<Vec<_>>>()?;
                    except_update(ctx, &mut cur, &keys, val, env)?
                };
                if !ok {
                    // Tool OPCODE_exc: `result.select(lhs) == null`.
                    except_unknown_field(ctx, f)?;
                }
            }
            if let Some(base) = base {
                crate::value::terse_except(&base, &cur);
            }
            Ok(cur)
        }
        Times(items) => {
            let sets = items.iter().map(|i| eval(ctx, i, env)).collect::<VResult<Vec<_>>>()?;
            Ok(Value::lazy(LazySet::SetOfTuples(sets)))
        }
        Unchanged(e) => {
            // Tool OPCODE_unchanged: v0 (current state) first, then v0.equals(v1).
            let before = eval(ctx, e, env)?;
            let c2 = Ctx { spec: ctx.spec, s0: ctx.s1, s1: StateView::None, primed: true };
            let after = eval(&c2, e, env)?;
            Ok(Value::Bool(before.equals(&after)?))
        }
        Enabled(a) => {
            let _g = PrimedControl::set(false);
            let s0 = match ctx.s0 {
                StateView::Full(s) => s.to_vec(),
                StateView::Partial(s) => s.iter().map(|x| x.clone().unwrap_or(FALSE)).collect(),
                StateView::None => return Err(gen_err("ENABLED evaluated without a state")),
            };
            Ok(Value::Bool(crate::enumerate::enabled(ctx.spec, a, env, &s0)?))
        }
        BoxAction(a, v) => {
            if sub_action(ctx, ir, a, env, true)? {
                return Ok(TRUE);
            }
            eval(ctx, &Ir::new(Unchanged(v.clone()), ir.span, ir.module), env)
        }
        AngleAction(a, v) => {
            if !sub_action(ctx, ir, a, env, false)? {
                return Ok(FALSE);
            }
            let u = eval_bool(ctx, &Ir::new(Unchanged(v.clone()), ir.span, ir.module), env)?;
            Ok(Value::Bool(!u))
        }
        Cdot(a, b) => {
            // A \cdot B holds for (s0, s1) iff A(s0, u) /\ B(u, s1) for some u.
            let s0: Vec<Value> = match ctx.s0 {
                StateView::Full(s) => s.to_vec(),
                StateView::Partial(s) => match s.iter().cloned().collect::<Option<Vec<_>>>() {
                    Some(v) => v,
                    None => return Err(gen_err("\\cdot evaluated with an incomplete state")),
                },
                StateView::None => return Err(gen_err("\\cdot evaluated without a state")),
            };
            // Like Tool.eval OPCODE_cdot: t starts empty; A may leave some
            // variables unassigned, and B is evaluated against the partial t.
            let mut mids: Vec<Vec<Option<Value>>> = vec![];
            // iss = new StateVec(0)
            let lim = crate::value::vv_limit(0);
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                crate::value::sv_check(mids.len(), lim)?;
                mids.push(st.to_vec());
                Ok(true)
            };
            crate::enumerate::next_states(ctx.spec, a, env, &s0, &mut sink)?;
            for u in mids {
                let c2 = Ctx { spec: ctx.spec, s0: StateView::Partial(&u), s1: ctx.s1, primed: true };
                if eval_bool(&c2, b, env)? {
                    return Ok(TRUE);
                }
            }
            Ok(FALSE)
        }
        Always(_) | Eventually(_) | LeadsTo(..) | WF(..) | SF(..) | TemporalExists(..) | TemporalForall(..) => Err(gen_err(
            "TLC attempted to evaluate a temporal formula as a state or action predicate.",
        )),
    }
}

/// Marker stored in a LET slot's cache to disable caching (the OnceLock can
/// then never be set). Used for LET definitions bound in long-lived action
/// environments (Checker split actions), which are evaluated for many states.
fn nocache_marker() -> &'static Value {
    static M: OnceLock<Value> = OnceLock::new();
    M.get_or_init(|| Value::model("\u{0}nocache"))
}

/// Is `v` the marker of a thunk that never caches its value?
pub(crate) fn is_nocache_value(v: &Value) -> bool {
    is_nocache(v)
}

#[inline]
fn is_nocache(v: &Value) -> bool {
    matches!(v, Value::Model(m) if m.name.as_str() == "\u{0}nocache")
}

/// Like [`bind_args`], for environments that outlive a single state (split
/// actions, liveness formulas): argument thunks never cache their values.
pub fn bind_args_nocache(ctx: &Ctx, args: &[IrRef], env: &Env) -> VResult<Env> {
    bind_args_onto(ctx, args, env, &Env::empty(), true)
}

/// A lazily evaluated argument `ir` (in `env`) that never caches its value:
/// TLC's `getOpContext(..., cachable=false)` / `getVal(..., false)`, used
/// when the specification and properties are processed. The resulting
/// environments (of Init, Next, invariants, ...) are evaluated in every
/// state, so a cached value would go stale (e.g. `IM(x) == INSTANCE M`,
/// `SPECIFICATION IM(y)!Spec`, where `x` stands for the state variable `y`).
#[cold]
pub fn nocache_thunk(ir: &IrRef, env: &Env) -> Slot {
    let cache = OnceLock::new();
    let _ = cache.set(nocache_marker().clone());
    Slot::Thunk(Thunk {
        ir: ir.clone(),
        env: env.clone(),
        cache,
        cm: crate::coverage::NONE,
    })
}

/// The value of the zero-arity LET definition `defs[j]` (whose body is
/// evaluated in `def_env`) without caching it (the debugger's `unlazy`).
pub fn let_value_nocache(ctx: &Ctx, defs: &[LetDef], j: usize, def_env: &Env) -> VResult<Value> {
    let d = &defs[j];
    match &d.fcn {
        Some((bounds, body)) => make_lambda_fcn(ctx, bounds, body, def_env, d.recursive),
        None => eval(ctx, &d.body, def_env),
    }
}

/// Like [`push_let`], but the slots never cache their values.
/// The LET operator `defs[j]` (with parameters) as an operator value whose
/// body is evaluated in `def_env` and the states of `ctx` (the debugger binds
/// a debug expression's parameter to it).
pub fn let_closure(ctx: &Ctx, defs: &Arc<Vec<LetDef>>, j: usize, def_env: &Env) -> Value {
    Value::op(Closure {
        spec: ctx.spec.clone(),
        kind: ClosureKind::Let(defs.clone(), j, def_env.clone()),
        s0: ctx.s0.snapshot(),
        s1: ctx.s1.snapshot(),
    })
}

pub fn push_let_nocache(env: &Env, defs: &Arc<Vec<LetDef>>) -> Env {
    let mut e = env.clone();
    for j in 0..defs.len() {
        let c = OnceLock::new();
        let _ = c.set(nocache_marker().clone());
        e = e.push_slot(Slot::Let(
            defs.clone(),
            j,
            LetCache {
                cell: c,
                cm: cur_cm(),
            },
        ));
    }
    e
}

/// `Value.getKindString()` (Value.ValueImage).
pub fn kind_string(v: &Value) -> &'static str {
    match v {
        Value::Bool(_) => "a Boolean value",
        Value::Int(_) => "an integer",
        Value::Str(_) => "a string",
        Value::Model(_) => "a model value",
        Value::Set(_) => "a set of the form {e1, ... ,eN}",
        Value::Interval(..) => "a set of the form i..j",
        Value::Tuple(_) => "a tuple",
        Value::Record(_) => "a record",
        Value::Fcn(_) => "a function  of the form (d1 :> e1 @@ ... @@ dN :> eN)",
        Value::FcnLambda(_) => "a function of the form  [x \\in S |-> expr]",
        Value::Op(_) => "an operator",
        Value::Lazy(l) => match &**l {
            LazySet::Pred(..) => "a set of the form {x \\in S : expr}",
            LazySet::SetOfFcns(..) => "a set of the form [S -> T]",
            LazySet::SetOfRcds(..) => "a set of the form [d1 : S1, ... , dN : SN]",
            LazySet::SetOfTuples(..) => "a cartesian product",
            LazySet::Subset(..) | LazySet::KSubset(..) => "a set of the form SUBSET S",
            LazySet::Diff(..) => "a set of the form S \\ T",
            LazySet::Cap(..) => "a set of the form S \\cap T",
            LazySet::Cup(..) => "a set of the form S \\cup T",
            LazySet::Union(..) => "a set of the form UNION  S",
            LazySet::Nat | LazySet::Int | LazySet::Real | LazySet::StringSet => {
                "a special set constant"
            }
            _ => "a set of the form {e1, ... ,eN}",
        },
    }
}

thread_local! {
    /// Name-keyed next-state bindings of substituted INSTANCE variables while
    /// computing ENABLED (Java's TLCStateFun binds by variable name).
    static ENABLED_NAMES: std::cell::RefCell<Vec<(String, Value)>> = const { std::cell::RefCell::new(Vec::new()) };
}

thread_local! {
    /// Java's `EvalControl.Primed` without `Enabled`: set while Tool.enabled
    /// evaluates the primed side of `<<A>>_v` / `UNCHANGED v` (Tool.java
    /// enabled CHANGED and enabledUnchanged).
    static PRIMED_CONTROL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Scoped setter for [`PRIMED_CONTROL`]; restores the previous value on drop.
pub struct PrimedControl(bool);

impl PrimedControl {
    pub fn set(on: bool) -> Self {
        PrimedControl(PRIMED_CONTROL.with(|c| c.replace(on)))
    }
}

impl Drop for PrimedControl {
    fn drop(&mut self) {
        PRIMED_CONTROL.with(|c| c.set(self.0));
    }
}

pub fn enabled_binding(name: &str) -> Option<Value> {
    ENABLED_NAMES.with(|m| {
        m.borrow()
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone())
    })
}

pub fn push_enabled_binding(name: &str, v: Value) {
    ENABLED_NAMES.with(|m| m.borrow_mut().push((name.to_string(), v)));
}

pub fn pop_enabled_binding() {
    ENABLED_NAMES.with(|m| {
        m.borrow_mut().pop();
    });
}

/// Does a captured environment contain lazily evaluated entries that read the
/// state (argument thunks without a cached value, LET definitions)? Closures
/// capturing such an environment need a state snapshot.
fn env_needs_state(env: &Env) -> bool {
    for slot in env.iter_slots() {
        match slot {
            SlotRef::Val(_) => {}
            SlotRef::Thunk(t) => {
                let cached = matches!(t.cache.get(), Some(v) if !is_nocache(v));
                if !cached && (t.ir.uses_state() || t.ir.is_primed()) {
                    return true;
                }
            }
            SlotRef::Let(defs, j, _) => {
                let d = &defs[j];
                if d.body.uses_state() || d.body.is_primed() {
                    return true;
                }
            }
        }
    }
    false
}

pub fn push_let(env: &Env, defs: &Arc<Vec<LetDef>>) -> Env {
    let mut e = env.clone();
    for j in 0..defs.len() {
        e = e.push_slot(Slot::Let(
            defs.clone(),
            j,
            LetCache {
                cell: OnceLock::new(),
                cm: cur_cm(),
            },
        ));
    }
    e
}

fn call_local(ctx: &Ctx, env: &Env, k: usize, args: &[IrRef]) -> VResult<Value> {
    match env.slot(k) {
        SlotRef::Let(defs, j, _) => {
            let d = &defs[j];
            if d.recursive {
                crate::stack::check()?;
            }
            let n = defs.len();
            let def_env = env.drop_n(k - (n - 1 - j));
            // The arguments, bound on top of the definition env.
            let e = bind_args_onto(ctx, args, env, &def_env, false)?;
            eval(ctx, &d.body, &e)
        }
        _ => {
            let f = lookup(ctx, env, k)?;
            if !matches!(f, Value::Op(_)) {
                // Tool.evalAppl: a non-OpValue (the value of an operator
                // whose body is a numeral or a string, see
                // compile::literal_body) is the result; the arguments are
                // not evaluated.
                return Ok(f);
            }
            // An operator argument: lazy arguments (see ApplyOp).
            if let Value::Op(o) = &f {
                if let Some(r) = o.call_lazy(ctx, args, env) {
                    return r;
                }
            }
            let vals = args
                .iter()
                .map(|a| eval(ctx, a, env))
                .collect::<VResult<Vec<_>>>()?;
            match f {
                Value::Op(o) => o.call(&vals),
                v => Err(gen_err(format!(
                    "Attempted to apply non-operator {}",
                    ppr(&v)
                ))),
            }
        }
    }
}

/// `MP.printWarning(TLC_EXCEPT_APPLIED_TO_UNKNOWN_FIELD, args[0])`.
#[cold]
#[inline(never)]
fn except_unknown_field(ctx: &Ctx, f: &IrRef) -> VResult<()> {
    crate::mp::print_warning(
        crate::ec::TLC_EXCEPT_APPLIED_TO_UNKNOWN_FIELD,
        &[node_string(ctx.spec, f)],
    )
    .map_err(|w| EvalError::assert_code(w.code, w.params))
}

/// Evaluate the RHS of an EXCEPT clause with `@` bound to `cur` at slot 0.
/// Skips pushing `@` onto `env` for literals and state variables when hooks
/// and coverage are off.
#[inline]
fn eval_except_rhs(ctx: &Ctx, cur: &Value, val: &IrRef, env: &Env) -> VResult<Value> {
    if HOOKS.load(std::sync::atomic::Ordering::Relaxed) == 0 {
        match &val.kind {
            IrKind::Lit(v) => return Ok(v.clone()),
            IrKind::Var(i) => {
                if let Some(v) = ctx.s0.get(*i) {
                    return Ok(v.clone());
                }
            }
            _ => {}
        }
    }
    eval(ctx, val, &env.push(cur.clone()))
}

/// One clause `![k1]..[kn] = val` of an EXCEPT on `cur`, mutating in place
/// via copy-on-write (`VArc::make_mut`) when uniquely owned. Returns `false`
/// if the path leaves the functions' domains (`Value.select` is null: TLC
/// skips the clause with a warning).
fn except_update(
    ctx: &Ctx,
    cur: &mut Value,
    keys: &[Value],
    val: &IrRef,
    env: &Env,
) -> VResult<bool> {
    if keys.is_empty() {
        *cur = eval_except_rhs(ctx, cur, val, env)?;
        return Ok(true);
    }
    let k = &keys[0];
    match cur {
        Value::Tuple(t) => {
            if let Value::Int(i) = k {
                if *i >= 1 && (*i as usize) <= t.len() {
                    let idx = *i as usize - 1;
                    if keys.len() == 1 {
                        let n = eval_except_rhs(ctx, &t[idx], val, env)?;
                        VArc::make_mut(t)[idx] = n;
                        return Ok(true);
                    }
                    let mut child = t[idx].clone();
                    if !except_update(ctx, &mut child, &keys[1..], val, env)? {
                        return Ok(false);
                    }
                    VArc::make_mut(t)[idx] = child;
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Value::Record(r) => {
            if let Value::Str(s) = k {
                if let Some(i) = r.names.iter().position(|n| n == s) {
                    if keys.len() == 1 {
                        let n = eval_except_rhs(ctx, &r.values[i], val, env)?;
                        VArc::make_mut(r).values[i] = n;
                        return Ok(true);
                    }
                    let mut child = r.values[i].clone();
                    if !except_update(ctx, &mut child, &keys[1..], val, env)? {
                        return Ok(false);
                    }
                    VArc::make_mut(r).values[i] = child;
                    return Ok(true);
                }
            }
            if r.fcn {
                crate::value::fcn_record_select(r, k)?;
            }
            Ok(false)
        }
        Value::Fcn(f) => {
            let idx = match &f.domain {
                FcnDomain::Interval(lo, hi) => match k {
                    Value::Int(i) if i >= lo && i <= hi => Some((*i - *lo) as usize),
                    _ => None,
                },
                // Tool OPCODE_exc: `result.select(lhs)` (FcnRcdValue.selectBinarySearch).
                FcnDomain::Values(d) => crate::value::find_in_sorted(d, k)?,
            };
            match idx {
                Some(i) => {
                    if keys.len() == 1 {
                        let n = eval_except_rhs(ctx, &f.values[i], val, env)?;
                        VArc::make_mut(f).values[i] = n;
                        return Ok(true);
                    }
                    let mut child = f.values[i].clone();
                    if !except_update(ctx, &mut child, &keys[1..], val, env)? {
                        return Ok(false);
                    }
                    VArc::make_mut(f).values[i] = child;
                    return Ok(true);
                }
                None => Ok(false),
            }
        }
        Value::FcnLambda(f) => {
            // Finite domain: materialize (TLC normalizes too). Infinite domain:
            // record the override like FcnLambdaValue.excepts.
            if !f.domain().member(k)? {
                return Ok(false);
            }
            let mut old = f.apply(k)?;
            if !except_update(ctx, &mut old, &keys[1..], val, env)? {
                return Ok(false);
            }
            match f.as_any().downcast_ref::<LambdaFcn>() {
                Some(l) => {
                    let mut excepts = l.excepts.clone();
                    excepts.push((k.clone(), old));
                    *cur = Value::fcn_lambda(LambdaFcn {
                        spec: l.spec.clone(),
                        domain: l.domain.clone(),
                        bounds: l.bounds.clone(),
                        body: l.body.clone(),
                        env: l.env.clone(),
                        s0: l.s0.clone(),
                        s1: l.s1.clone(),
                        primed: l.primed,
                        excepts,
                        cm: l.cm,
                        keep_lazy: l.keep_lazy,
                        memo: l.memo.clone(),
                        recursive: l.recursive,
                        cache: Default::default(),
                    });
                    Ok(true)
                }
                None => Err(gen_err("EXCEPT on this function value is not supported")),
            }
        }
        // Value.select / Value.takeExcept of a non-function.
        _ => Err(gen_err(format!(
            "Attempted to apply EXCEPT construct to the value {}.",
            ppr(cur)
        ))),
    }
}

// ----------------------------------------------------------- builtins

// TLCExt!TLCDefer: Java sets a callable on s0 and s1 (`TLCState.setCallable`),
// which is a no-op except for `TLCStateMutExt` (simulation mode), where the
// simulator runs the callable of the successor state it selects
// (`s1.execCallable()`). States are identified by their value slices, i.e.
// object identity as in Java.

enum Deferred {
    Expr {
        spec: Arc<Spec>,
        ir: IrRef,
        env: Env,
        s0: Option<Arc<Vec<Option<Value>>>>,
        s1: Option<Arc<Vec<Option<Value>>>>,
        primed: bool,
    },
    /// The callable of a user `@TLAPlusCallable` (`CallableValue`).
    Callable(Mutex<Option<crate::overrides::Callable>>),
}

thread_local! {
    static DEFERRED: std::cell::RefCell<Vec<(usize, Arc<Deferred>)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

fn defer(ctx: &Ctx, ir: &IrRef, env: &Env) {
    if !crate::simulate::is_simulating() {
        return;
    }
    let d = Arc::new(Deferred::Expr {
        spec: ctx.spec.clone(),
        ir: ir.clone(),
        env: env.clone(),
        s0: ctx.s0.snapshot(),
        s1: ctx.s1.snapshot(),
        primed: ctx.primed,
    });
    DEFERRED.with(|l| {
        let mut l = l.borrow_mut();
        for v in [&ctx.s0, &ctx.s1] {
            // A partial state is TLC's work state, whose callable is not
            // carried over to the successor's copy.
            if let StateView::Full(s) = v {
                let key = s.as_ptr() as usize;
                l.retain(|(k, _)| *k != key);
                l.push((key, d.clone()));
            }
        }
    });
}

/// `s1.setCallable(cl)` of a user `@TLAPlusCallable`: kept (for the
/// simulator) only if `s1` is a complete state.
pub(crate) fn defer_callable(ctx: &Ctx, cl: crate::overrides::Callable) {
    if !crate::simulate::is_simulating() {
        return;
    }
    if let StateView::Full(s) = &ctx.s1 {
        let key = s.as_ptr() as usize;
        let d = Arc::new(Deferred::Callable(Mutex::new(Some(cl))));
        DEFERRED.with(|l| {
            let mut l = l.borrow_mut();
            l.retain(|(k, _)| *k != key);
            l.push((key, d));
        });
    }
}

/// Forget the callables set while generating the previous successors.
pub fn clear_deferred() {
    DEFERRED.with(|l| l.borrow_mut().clear());
}

/// `TLCState.execCallable` on the selected successor `s` (whose callables
/// are then discarded along with all others).
pub fn exec_deferred(s: &[Value]) {
    let key = s.as_ptr() as usize;
    let d = DEFERRED.with(|l| {
        let mut l = l.borrow_mut();
        let d = l.iter().find(|(k, _)| *k == key).map(|(_, d)| d.clone());
        l.clear();
        d
    });
    match d.as_deref() {
        Some(Deferred::Expr {
            spec,
            ir,
            env,
            s0,
            s1,
            primed,
        }) => {
            fn view(s: &Option<Arc<Vec<Option<Value>>>>) -> StateView<'_> {
                match s.as_deref() {
                    Some(s) => StateView::Partial(s),
                    None => StateView::None,
                }
            }
            let ctx = Ctx {
                spec,
                s0: view(s0),
                s1: view(s1),
                primed: *primed,
            };
            let _ = eval(&ctx, ir, env);
        }
        Some(Deferred::Callable(cl)) => {
            let cl = cl.lock().unwrap_or_else(|e| e.into_inner()).take();
            if let Some(cl) = cl {
                let _ = cl();
            }
        }
        None => {}
    }
}

/// `TLCExt.pickSuccessor` (interactive).
fn pick_successor(ctx: &Ctx, guard: &IrRef, env: &Env) -> VResult<Value> {
    let full = |v: &StateView| -> Option<Vec<Value>> {
        match v {
            StateView::Full(s) => Some(s.to_vec()),
            StateView::Partial(s) => s.iter().cloned().collect(),
            StateView::None => None,
        }
    };
    let (s0, s1) = (full(&ctx.s0), full(&ctx.s1));
    // In model checking, a seen successor is by definition in the model.
    let info = match (&s0, &s1) {
        (Some(s0), Some(s1)) => crate::checker::pick_successor_info(s0, s1)?,
        _ => None,
    };
    if info.as_ref().is_some_and(|i| i.seen) {
        return Ok(TRUE);
    }
    match eval(ctx, guard, env)? {
        Value::Bool(true) => return Ok(TRUE),
        Value::Bool(false) => {}
        v => {
            return Err(EvalError::new(format!(
                "In evaluating TLCExt!PickSuccessor, a non-boolean expression ({}) was used as the condition of an IF.\n{}",
                kind_string(&v),
                crate::checker::location(ctx.spec, guard)
            )))
        }
    }
    let (Some(s0), Some(s1)) = (s0, s1) else {
        // Constant- or state-level context, or not all primed variables
        // defined yet.
        return Ok(TRUE);
    };
    let level = match &info {
        Some(i) => i.level,
        None => runtime().level.load(std::sync::atomic::Ordering::Relaxed),
    };
    let (name, action) = match info {
        Some(i) => i.action,
        None => crate::simulate::pick_successor_action(),
    }
    .unwrap_or_else(|| ("null".to_string(), "null".to_string()));
    let stdin = std::io::stdin();
    loop {
        crate::mp::print_message(
            ec::TLC_MODULE_OVERRIDE_STDOUT,
            &[format!(
                "Extend behavior of length {} with a \"{}\" step [{}]? (Yes/no/explored/states/diff):",
                level, name, action
            )],
        );
        let mut line = String::new();
        match stdin.read_line(&mut line) {
            Ok(0) | Err(_) => return Err(EvalError::new("No line found")),
            Ok(_) => {}
        }
        let line = line.trim_end_matches(['\n', '\r']);
        if line.trim().is_empty() || line.to_lowercase().starts_with('y') {
            return Ok(TRUE);
        }
        match line.chars().next() {
            Some('s') => crate::mp::print_message(
                ec::TLC_MODULE_OVERRIDE_STDOUT,
                &[format!(
                    "{}\n~>\n{}",
                    crate::checker::state_to_string(ctx.spec, &s0).trim(),
                    crate::checker::state_to_string(ctx.spec, &s1).trim()
                )],
            ),
            Some('d') => {
                let _norm = NormalizedPrint::enter();
                let mut out = String::new();
                for (i, v) in ctx.spec.vars.iter().enumerate() {
                    if !s1[i].equals(&s0[i]).unwrap_or(false) {
                        out.push_str(&format!("/\\ {} = {}\n", v.as_str(), ppr(&s1[i])));
                    }
                }
                crate::mp::print_message(ec::TLC_MODULE_OVERRIDE_STDOUT, &[out]);
            }
            Some('e') => {
                if crate::checker::pick_mark_explored(&s1)? {
                    return Ok(TRUE);
                }
                crate::mp::print_message(
                    ec::TLC_MODULE_OVERRIDE_STDOUT,
                    &["Marking a state explored is unsupported by the current TLC mode. Is TLC running in simulation mode?".to_string()],
                );
            }
            Some('n') => return Ok(FALSE),
            _ => {}
        }
    }
}

/// `TLCExt.tlcDefByName`: the value of the named zero-arity definition of
/// the root module, evaluated in the current states.
fn tlc_eval_definition(ctx: &Ctx, arg: &IrRef, env: &Env) -> VResult<Value> {
    // While Java processes the spec (precomputing constant definitions and
    // invariants), `tool.getSpecProcessor()` is not available yet and the
    // evaluation fails; such expressions are evaluated later instead.
    if !runtime().checker.load(std::sync::atomic::Ordering::Relaxed) {
        return Err(EvalError::new(
            "TLCEvalDefinition cannot be evaluated while the spec is processed",
        ));
    }
    let v = eval(ctx, arg, env)?;
    let one_arg = |what: &str, v: String| {
        EvalError::code(
            ec::TLC_MODULE_ONE_ARGUMENT_ERROR,
            vec!["TLCEvalDefinition".into(), what.into(), v],
        )
    };
    let Value::Str(name) = &v else {
        return Err(one_arg("string", ppr(&v)));
    };
    let Some(&id) = ctx.spec.root_ops.get(name.as_str()) else {
        return Err(one_arg(
            "name of a definition reachable from the root module",
            ppr(&v),
        ));
    };
    let op = &ctx.spec.ops[id];
    if op.own_params != 0 {
        // OpDefNode.getSignature.
        return Err(one_arg(
            "a zero-arity definition",
            format!("{}({})", op.name, op.param_images.join(", ")),
        ));
    }
    eval_call(ctx, id, &[], &Env::default())
}

/// Per-expression state of `TLCExt!TLCCache` (Java: the `HashMap` stored as
/// the expression node's tool object). The expression is kept alive so that
/// its address identifies it.
struct TlcCacheEntry {
    _expr: IrRef,
    /// SANY level of the expression: 0 constant, 1 variable, 2 action or higher.
    level: u8,
    values: Vec<(Value, Value)>,
}

fn tlc_cache_map() -> &'static Mutex<std::collections::HashMap<usize, TlcCacheEntry>> {
    static M: OnceLock<Mutex<std::collections::HashMap<usize, TlcCacheEntry>>> = OnceLock::new();
    M.get_or_init(Default::default)
}

/// Whether `ir` has (at least) variable level in SANY's sense. Unlike the
/// `state` flag, TLCGet and Trace (constant-level TLA+ definitions whose Java
/// overrides have minLevel 1) do not count.
fn sany_state_level(spec: &Spec, ir: &IrRef, seen: &mut Vec<OpId>) -> bool {
    use IrKind::*;
    if !ir.uses_state() {
        return false;
    }
    let op = |id: OpId, seen: &mut Vec<OpId>| -> bool {
        if seen.contains(&id) {
            return false;
        }
        seen.push(id);
        let o = &spec.ops[id];
        o.body
            .as_ref()
            .is_some_and(|b| sany_state_level(spec, b, seen))
            || o.fcn.as_ref().is_some_and(|(bs, b)| {
                bs.iter().any(|x| sany_state_level(spec, x.set(), seen))
                    || sany_state_level(spec, b, seen)
            })
    };
    match &ir.kind {
        Var(_) | PrimedVar(_) | Prime(_) | SubstPrime(..) | Unchanged(_) | Enabled(_)
        | BoxAction(..) | AngleAction(..) | Always(_) | Eventually(_) | LeadsTo(..) | WF(..)
        | SF(..) | TemporalExists(..) | TemporalForall(..) | Cdot(..) => true,
        Call(id, args) => args.iter().any(|a| sany_state_level(spec, a, seen)) || op(*id, seen),
        RecFcn(id) | OpRef(id) => op(*id, seen),
        _ => {
            let mut any = false;
            crate::compile::for_children(ir, &mut |c| any = any || sany_state_level(spec, c, seen));
            any
        }
    }
}

/// `TLCExt.tlcEval2` (`TLCCache(expression, closure)`): a constant-level
/// expression is evaluated once per (equal) closure value. Returns None for
/// action- and temporal-level expressions, which Java evaluates from the
/// TLA+ definition. Like every `@Evaluation` override, any failure is
/// reported as `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE`.
fn tlc_cache(ctx: &Ctx, args: &[IrRef], env: &Env) -> Option<VResult<Value>> {
    let expr = &args[0];
    let key = Arc::as_ptr(expr) as usize;
    let level = {
        let mut m = tlc_cache_map().lock().unwrap();
        m.entry(key)
            .or_insert_with(|| {
                let level = if expr.is_primed() {
                    2
                } else if sany_state_level(ctx.spec, expr, &mut vec![]) {
                    1
                } else {
                    0
                };
                TlcCacheEntry {
                    _expr: expr.clone(),
                    level,
                    values: vec![],
                }
            })
            .level
    };
    let wrap = |e: EvalError| {
        let sig = "public static tlc2.value.impl.Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel)";
        let text = match e.code {
            Some(c) => crate::mp::get_message(crate::mp::NONE, c, &e.params),
            None => e.msg.clone(),
        };
        EvalError::assert_code(
            ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE,
            vec![sig.to_string(), text],
        )
    };
    match level {
        0 => Some(
            (|| -> VResult<Value> {
                let k = eval(ctx, &args[1], env)?;
                let hit = |m: &std::collections::HashMap<usize, TlcCacheEntry>| {
                    m[&key]
                        .values
                        .iter()
                        .find(|(c, _)| c.equals(&k).unwrap_or(false))
                        .map(|(_, v)| v.clone())
                };
                if let Some(v) = hit(&tlc_cache_map().lock().unwrap()) {
                    return Ok(v);
                }
                let v = eval(ctx, expr, env)?;
                let mut m = tlc_cache_map().lock().unwrap();
                if let Some(v) = hit(&m) {
                    return Ok(v);
                }
                m.get_mut(&key).unwrap().values.push((k, v.clone()));
                Ok(v)
            })()
            .map_err(wrap),
        ),
        // Variable level: Java caches the value in the state (TLCStateMutExt)
        // or not at all (TLCStateMut); the value is the same either way.
        1 => Some(
            eval(ctx, &args[1], env)
                .and_then(|_| eval(ctx, expr, env))
                .map_err(wrap),
        ),
        _ => None,
    }
}

/// Values of constant-level `TLCEval` arguments (by IR node).
static TLCEVAL_CACHE: Mutex<Option<std::collections::HashMap<usize, Value>>> = Mutex::new(None);

/// Forget the cached `TLCEval` values (a new spec).
pub fn reset_tlceval_cache() {
    *TLCEVAL_CACHE.lock().unwrap_or_else(|e| e.into_inner()) = None;
}

/// An operator's definition applied to (lazy) arguments
/// (`Tool.evalPure`, for user overrides).
pub(crate) fn eval_call_pub(ctx: &Ctx, id: OpId, args: &[IrRef], env: &Env) -> VResult<Value> {
    if ctx.spec.ops[id].nargs != args.len() {
        return Err(EvalError::new(format!(
            "The definition of {} cannot be evaluated here (parameterized INSTANCE)",
            ctx.spec.ops[id].name
        )));
    }
    eval_call(ctx, id, args, env)
}

/// A builtin applied to (lazy) arguments (a built-in `@Evaluation`
/// combined with user evaluations).
pub(crate) fn eval_builtin_pub(
    ctx: &Ctx,
    ir: &IrRef,
    b: Bi,
    args: &[IrRef],
    env: &Env,
) -> VResult<Value> {
    eval_builtin_ir(ctx, ir, b, args, env)
}

#[inline(never)]
fn eval_builtin_ir(ctx: &Ctx, ir: &IrRef, b: Bi, args: &[IrRef], env: &Env) -> VResult<Value> {
    // Lazy/short-circuit builtins.
    if b.lazy_args() {
        if let Bi::UserEval(_) | Bi::UserCallable(_) = b {
            return crate::overrides::eval_user(
                ctx,
                ir,
                b,
                args,
                env,
                None,
                crate::overrides::eval_control::CLEAR,
            );
        }
        if let Some(r) = eval_lazy_builtin(ctx, b, args, env) {
            return r;
        }
    }
    eval_builtin_strict(ctx, ir, b, args, env)
}

/// The builtins of `Bi::lazy_args`: None if the arguments are to be
/// evaluated after all (`TLCEval` of a state-level expression).
#[inline(never)]
fn eval_lazy_builtin(ctx: &Ctx, b: Bi, args: &[IrRef], env: &Env) -> Option<VResult<Value>> {
    Some(match b {
        Bi::Assert => (|| {
            let c = eval(ctx, &args[0], env)?;
            match c {
                Value::Bool(true) => Ok(TRUE),
                Value::Bool(false) => {
                    // `TLC.Assert`: `Values.ppr(v2.toString())` for every value, so a string
                    // prints as a literal, with `"` and `\` escaped.
                    let out = eval(ctx, &args[1], env)?;
                    Err(EvalError::code(
                        ec::TLC_VALUE_ASSERT_FAILED,
                        vec![ppr(&out)],
                    ))
                }
                v => Err(crate::modules::arg_err("first", "Assert", "boolean", &v)),
            }
        })(),
        Bi::AssertError => (|| {
            let expected = eval(ctx, &args[0], env)?;
            match eval(ctx, &args[1], env) {
                Ok(_) => Ok(FALSE),
                Err(e) => {
                    let msg = crate::checker::error_text(&e);
                    Ok(Value::Bool(
                        Value::str(&msg).equals(&expected).unwrap_or(false),
                    ))
                }
            }
        })(),
        Bi::TLCDefer => {
            defer(ctx, &args[0], env);
            Ok(TRUE)
        }
        Bi::PickSuccessor => pick_successor(ctx, &args[0], env).map_err(|e| {
            crate::modules::wrap_evaluation(
                "public static synchronized tlc2.value.impl.Value tlc2.module.TLCExt.pickSuccessor",
                e,
            )
        }),
        Bi::TLCEvalDefinition => tlc_eval_definition(ctx, &args[0], env).map_err(|e| {
            crate::modules::wrap_evaluation(
                "public static tlc2.value.impl.Value tlc2.module.TLCExt.tlcDefByName",
                e,
            )
        }),
        Bi::TLCCache => match tlc_cache(ctx, args, env) {
            Some(v) => v,
            // Action- or temporal-level expression: nothing is cached
            // (tlcEval2 returns null and Tool evaluates the TLA+ definition).
            None => eval(ctx, &args[0], env),
        },
        Bi::TLCEval if !args[0].uses_state() && env.is_empty() => (|| {
            // TLCEval.tlcEvalConst: the value of a constant-level expression is
            // stored in the semantic graph (computed once).
            let k = Arc::as_ptr(&args[0]) as *const u8 as usize;
            if let Some(v) = TLCEVAL_CACHE
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .as_ref()
                .and_then(|m| m.get(&k).cloned())
            {
                return Ok(v);
            }
            let v = crate::modules::tlc_eval_const(eval(ctx, &args[0], env)?)?;
            TLCEVAL_CACHE
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get_or_insert_with(Default::default)
                .insert(k, v.clone());
            Ok(v)
        })(),
        Bi::IOSerialize | Bi::ReplaceFirstSubSeq => {
            crate::modules::fallback_override(ctx, b, &args[0], env)
        }
        _ => return None,
    })
}

#[inline(never)]
fn eval_builtin_slice(ctx: &Ctx, ir: &IrRef, b: Bi, vals: &[Value]) -> VResult<Value> {
    crate::modules::eval_builtin(ctx, b, vals).map_err(|mut e| {
        if let Some(rest) = e.msg.strip_prefix(crate::modules::NEEDS_LOCATION) {
            e.msg = format!("{}\n{}", rest, crate::checker::location(ctx.spec, ir));
        }
        e
    })
}

#[inline(never)]
fn eval_builtin_general(ctx: &Ctx, ir: &IrRef, b: Bi, args: &[IrRef], env: &Env) -> VResult<Value> {
    if HOOKS.load(std::sync::atomic::Ordering::Relaxed) == 0 {
        if let Some(v) = ir.folded.get() {
            return Ok(v.clone());
        }
    }
    match args {
        [] => eval_builtin_slice(ctx, ir, b, &[]),
        [a0] => {
            let v0 = eval(ctx, a0, env)?;
            eval_builtin_slice(ctx, ir, b, std::slice::from_ref(&v0))
        }
        [a0, a1] => {
            let vals = [eval(ctx, a0, env)?, eval(ctx, a1, env)?];
            eval_builtin_slice(ctx, ir, b, &vals)
        }
        [a0, a1, a2] => {
            let vals = [
                eval(ctx, a0, env)?,
                eval(ctx, a1, env)?,
                eval(ctx, a2, env)?,
            ];
            eval_builtin_slice(ctx, ir, b, &vals)
        }
        _ => {
            let vals = args
                .iter()
                .map(|a| eval(ctx, a, env))
                .collect::<VResult<Vec<_>>>()?;
            eval_builtin_slice(ctx, ir, b, &vals)
        }
    }
}

#[inline(always)]
fn eval_builtin_strict(ctx: &Ctx, ir: &IrRef, b: Bi, args: &[IrRef], env: &Env) -> VResult<Value> {
    if args.len() == 2
        && matches!(
            b,
            Bi::Plus
                | Bi::Minus
                | Bi::Times
                | Bi::Lt
                | Bi::Le
                | Bi::Gt
                | Bi::Ge
                | Bi::DotDot
                | Bi::Mod
        )
    {
        let x = eval(ctx, &args[0], env)?;
        let y = eval(ctx, &args[1], env)?;
        if let (Value::Int(i), Value::Int(j)) = (&x, &y) {
            let (i, j) = (*i, *j);
            let fast = match b {
                Bi::Plus => i.checked_add(j).map(Value::Int),
                Bi::Minus => i.checked_sub(j).map(Value::Int),
                Bi::Times => i.checked_mul(j).map(Value::Int),
                Bi::Lt => Some(Value::Bool(i < j)),
                Bi::Le => Some(Value::Bool(i <= j)),
                Bi::Gt => Some(Value::Bool(i > j)),
                Bi::Ge => Some(Value::Bool(i >= j)),
                Bi::DotDot => Some(Value::Interval(i, j)),
                Bi::Mod if j > 0 => {
                    let r = i % j;
                    Some(Value::Int(if r < 0 { r + j } else { r }))
                }
                _ => None,
            };
            if let Some(v) = fast {
                return Ok(v);
            }
        }
        let vals = [x, y];
        return eval_builtin_slice(ctx, ir, b, &vals);
    }
    eval_builtin_general(ctx, ir, b, args, env)
}

/// How deeply the calls of a cyclic redefinition ([`IrKind::StackOverflow`])
/// may nest before evaluating them raises Java's `StackOverflowError`
/// (Java's limit is its thread stack; this keeps well inside the port's
/// smallest evaluation stack, the 8 MB main thread).
pub const CYCLIC_REDEFINITION_DEPTH: u32 = 1000;

thread_local! {
    static CYCLIC_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// One nesting level of a cyclic redefinition's recursive call (shared by
/// evaluation and the state enumerators); restores the depth when dropped.
pub struct CyclicRedefinitionGuard(u32);

impl Drop for CyclicRedefinitionGuard {
    fn drop(&mut self) {
        CYCLIC_DEPTH.with(|c| c.set(self.0));
    }
}

/// Enter the recursive call of a cyclic redefinition: the call to evaluate
/// (or enumerate) and the guard of its nesting level, or Java's
/// `StackOverflowError` when there is no call or it nests too deeply.
#[cold]
#[inline(never)]
pub fn cyclic_redefinition_enter(
    call: Option<&IrRef>,
) -> VResult<(&IrRef, CyclicRedefinitionGuard)> {
    let Some(call) = call else {
        return Err(EvalError::stack_overflow());
    };
    let d = CYCLIC_DEPTH.with(|c| c.get());
    if d >= CYCLIC_REDEFINITION_DEPTH {
        return Err(EvalError::stack_overflow());
    }
    CYCLIC_DEPTH.with(|c| c.set(d + 1));
    Ok((call, CyclicRedefinitionGuard(d)))
}

#[cold]
#[inline(never)]
fn eval_cyclic_redefinition(ctx: &Ctx, call: Option<&IrRef>, env: &Env) -> VResult<Value> {
    let (call, _g) = cyclic_redefinition_enter(call)?;
    eval(ctx, call, env)
}

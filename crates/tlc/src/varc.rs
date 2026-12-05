//! `VArc`: the reference-counted pointer of TLA+ values, with *immortal* objects.
//!
//! With several workers, TLC's values are shared between threads: a constant such as
//! `Procs`, the process ids in it, the values of the initial states (kept by every
//! successor until changed). Each clone and drop of an `Arc` is an atomic update of its
//! count; when many cores update the count of the same object, its cache line moves between
//! them on every update, and reading the object (which shares that line) stalls as well. In
//! Java, sharing a reference costs nothing.
//!
//! `VArc` is a custom reference-counted pointer with a 16-byte header (`strong`, `weak`):
//!
//! 1. The high bit of `strong` (`IMMORTAL_BIT`) marks an object immortal once
//!    [`VArc::make_immortal`] (or automatic promotion at [`PROMOTE_AT`]) has been called.
//!    `IMMORTAL_GUARD` (bit below `IMMORTAL_BIT`) is set alongside it so racing
//!    `fetch_sub(1)` calls can never underflow and clear `IMMORTAL_BIT`.
//! 2. Mortal clones use a single `Relaxed` `fetch_add(1)` and check the returned old count
//!    against `PROMOTE_AT`, avoiding `Arc::strong_count`'s extra `Acquire` load.
//! 3. `Deref` is a direct pointer offset with zero masking or branching.
//!
//! Everything else behaves as `std::sync::Arc`: `VWeak` references, counts, `make_mut`.

use std::marker::PhantomData;
use std::mem::ManuallyDrop;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicUsize, Ordering, fence};

/// High bit of `strong`: set once (never cleared) when the object becomes immortal.
const IMMORTAL_BIT: usize = 1 << (usize::BITS - 1);
/// Guard bit below `IMMORTAL_BIT`: set together with `IMMORTAL_BIT` so racing `fetch_sub(1)`
/// can never underflow and clear `IMMORTAL_BIT`.
const IMMORTAL_GUARD: usize = 1 << (usize::BITS - 2);
const IMMORTAL_MARK: usize = IMMORTAL_BIT | IMMORTAL_GUARD;
/// Maximum mortal strong count (stays strictly below `IMMORTAL_GUARD`).
const MAX_REFCOUNT: usize = (1 << (usize::BITS - 3)) - 1;

/// Reference count at which a clone makes the object immortal (see [`VArc::clone_slow`]).
const PROMOTE_AT: usize = 1 << 12;
/// At most this many objects are made immortal by automatic promotion.
const PROMOTE_MAX: usize = 1 << 16;
static PROMOTED: AtomicUsize = AtomicUsize::new(0);

#[repr(C)]
struct VArcInner<T> {
    strong: AtomicUsize,
    weak: AtomicUsize,
    data: ManuallyDrop<T>,
}

pub struct VArc<T> {
    ptr: NonNull<VArcInner<T>>,
    _marker: PhantomData<VArcInner<T>>,
}

unsafe impl<T: Send + Sync> Send for VArc<T> {}
unsafe impl<T: Send + Sync> Sync for VArc<T> {}

impl<T> VArc<T> {
    #[inline]
    pub fn new(data: T) -> Self {
        let boxed = Box::new(VArcInner {
            strong: AtomicUsize::new(1),
            weak: AtomicUsize::new(1),
            data: ManuallyDrop::new(data),
        });
        VArc {
            // SAFETY: Box::into_raw is always non-null.
            ptr: unsafe { NonNull::new_unchecked(Box::into_raw(boxed)) },
            _marker: PhantomData,
        }
    }

    #[inline(always)]
    fn inner(&self) -> &VArcInner<T> {
        // SAFETY: `self.ptr` is valid for the lifetime of `self`.
        unsafe { self.ptr.as_ref() }
    }

    #[inline]
    fn is_immortal(&self) -> bool {
        (self.inner().strong.load(Ordering::Relaxed) as isize) < 0
    }

    /// Never free this object, and stop counting its references (see the module doc).
    /// Call it before the object is shared with other threads (cheaper, not required).
    #[inline]
    pub fn make_immortal(this: &Self) {
        let inner = this.inner();
        if (inner.strong.load(Ordering::Relaxed) as isize) >= 0 {
            // Idempotent even under concurrent calls; IMMORTAL_GUARD prevents any racing
            // `fetch_sub(1)` from clearing IMMORTAL_BIT.
            inner.strong.fetch_or(IMMORTAL_MARK, Ordering::Release);
        }
    }

    #[inline]
    pub fn is_immortal_value(this: &Self) -> bool {
        this.is_immortal()
    }

    #[inline]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        a.ptr == b.ptr
    }

    /// The address of the data (stable while any reference exists).
    #[inline]
    pub fn as_ptr(this: &Self) -> *const T {
        &*this.inner().data as *const T
    }

    #[inline]
    pub fn strong_count(this: &Self) -> usize {
        this.inner().strong.load(Ordering::Acquire) & !IMMORTAL_BIT
    }

    pub fn downgrade(this: &Self) -> VWeak<T> {
        let inner = this.inner();
        let mut cur = inner.weak.load(Ordering::Relaxed);
        loop {
            if cur == usize::MAX {
                std::hint::spin_loop();
                cur = inner.weak.load(Ordering::Relaxed);
                continue;
            }
            match inner.weak.compare_exchange_weak(
                cur,
                cur + 1,
                Ordering::Acquire,
                Ordering::Relaxed,
            ) {
                Ok(_) => return VWeak { ptr: this.ptr, _marker: PhantomData },
                Err(next) => cur = next,
            }
        }
    }

    /// `Arc::make_mut`: the data, copied first unless this is the only reference.
    #[inline]
    pub fn make_mut(this: &mut Self) -> &mut T
    where
        T: Clone,
    {
        let inner = this.inner();
        let is_unique = if inner.strong.load(Ordering::Relaxed) == 1
            && inner
                .weak
                .compare_exchange(1, usize::MAX, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
        {
            let unique = inner.strong.load(Ordering::Acquire) == 1;
            inner.weak.store(1, Ordering::Release);
            unique
        } else {
            false
        };
        if !is_unique {
            *this = VArc::new(T::clone(&**this));
        }
        // SAFETY: `this` is now guaranteed to be the sole strong reference (with no
        // weak references).
        unsafe { &mut (*this.ptr.as_ptr()).data }
    }

    /// Slow path for `Clone`: handles automatic promotion at `PROMOTE_AT`.
    #[cold]
    #[inline(never)]
    fn clone_slow(ptr: NonNull<VArcInner<T>>, old: usize) {
        if (old as isize) < 0 {
            return;
        }
        if old > MAX_REFCOUNT {
            std::process::abort();
        }
        if PROMOTED.fetch_add(1, Ordering::Relaxed) < PROMOTE_MAX {
            let inner = unsafe { ptr.as_ref() };
            inner.strong.fetch_or(IMMORTAL_MARK, Ordering::Release);
        }
    }

    /// Slow path for `Drop`: runs when the last mortal strong reference is dropped.
    #[cold]
    #[inline(never)]
    unsafe fn drop_slow(ptr: NonNull<VArcInner<T>>) {
        // Synchronize with all previous Release decrements before dropping `data`.
        fence(Ordering::Acquire);
        unsafe {
            ManuallyDrop::drop(&mut (*ptr.as_ptr()).data);
            // Fast path: if no VWeak exists, avoid an atomic RMW on `weak`.
            if (*ptr.as_ptr()).weak.load(Ordering::Acquire) == 1
                || (*ptr.as_ptr()).weak.fetch_sub(1, Ordering::Release) == 1
            {
                fence(Ordering::Acquire);
                drop(Box::from_raw(ptr.as_ptr()));
            }
        }
    }
}

impl<T> Clone for VArc<T> {
    #[inline]
    fn clone(&self) -> Self {
        let inner = self.inner();
        if (inner.strong.load(Ordering::Relaxed) as isize) >= 0 {
            let old = inner.strong.fetch_add(1, Ordering::Relaxed);
            if old >= PROMOTE_AT {
                Self::clone_slow(self.ptr, old);
            }
        }
        VArc { ptr: self.ptr, _marker: PhantomData }
    }
}

impl<T> Drop for VArc<T> {
    #[inline]
    fn drop(&mut self) {
        let inner = self.inner();
        if (inner.strong.load(Ordering::Relaxed) as isize) >= 0
            && inner.strong.fetch_sub(1, Ordering::Release) == 1
        {
            // SAFETY: `strong` just transitioned from 1 to 0, so we are the last strong ref.
            unsafe { Self::drop_slow(self.ptr) };
        }
    }
}

impl<T> std::ops::Deref for VArc<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        &self.inner().data
    }
}

impl<T> AsRef<T> for VArc<T> {
    #[inline]
    fn as_ref(&self) -> &T {
        &self.inner().data
    }
}

impl<T> std::borrow::Borrow<T> for VArc<T> {
    #[inline]
    fn borrow(&self) -> &T {
        &self.inner().data
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for VArc<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

impl<T: Default> Default for VArc<T> {
    fn default() -> Self {
        VArc::new(T::default())
    }
}

impl<T: PartialEq> PartialEq for VArc<T> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for VArc<T> {}

impl<T: std::hash::Hash> std::hash::Hash for VArc<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (**self).hash(state)
    }
}

impl<T> From<T> for VArc<T> {
    fn from(data: T) -> Self {
        VArc::new(data)
    }
}

/// A weak reference to a [`VArc`].
pub struct VWeak<T> {
    ptr: NonNull<VArcInner<T>>,
    _marker: PhantomData<VArcInner<T>>,
}

unsafe impl<T: Send + Sync> Send for VWeak<T> {}
unsafe impl<T: Send + Sync> Sync for VWeak<T> {}

impl<T> VWeak<T> {
    pub fn upgrade(&self) -> Option<VArc<T>> {
        let inner = unsafe { self.ptr.as_ref() };
        let mut cur = inner.strong.load(Ordering::Relaxed);
        loop {
            if cur == 0 {
                return None;
            }
            if (cur as isize) < 0 {
                return Some(VArc { ptr: self.ptr, _marker: PhantomData });
            }
            match inner.strong.compare_exchange_weak(
                cur,
                cur + 1,
                Ordering::Acquire,
                Ordering::Relaxed,
            ) {
                Ok(_) => return Some(VArc { ptr: self.ptr, _marker: PhantomData }),
                Err(next) => cur = next,
            }
        }
    }

    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        a.ptr == b.ptr
    }
}

impl<T> Clone for VWeak<T> {
    fn clone(&self) -> Self {
        let inner = unsafe { self.ptr.as_ref() };
        inner.weak.fetch_add(1, Ordering::Relaxed);
        VWeak { ptr: self.ptr, _marker: PhantomData }
    }
}

impl<T> Drop for VWeak<T> {
    fn drop(&mut self) {
        let inner = unsafe { self.ptr.as_ref() };
        if inner.weak.fetch_sub(1, Ordering::Release) == 1 {
            fence(Ordering::Acquire);
            // SAFETY: `weak` transitioned from 1 to 0; `data` was already dropped when
            // `strong` reached 0 and released the implicit weak ref.
            unsafe { drop(Box::from_raw(self.ptr.as_ptr())) };
        }
    }
}

impl<T> std::fmt::Debug for VWeak<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "(VWeak)")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;

    struct Count<'a>(&'a AtomicUsize);
    impl Drop for Count<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    #[test]
    fn mortal_values_are_freed() {
        let drops = AtomicUsize::new(0);
        let a = VArc::new(Count(&drops));
        let b = a.clone();
        assert_eq!(VArc::strong_count(&a), 2);
        drop(a);
        assert_eq!(drops.load(Ordering::SeqCst), 0);
        drop(b);
        assert_eq!(drops.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn immortal_values_are_not_counted_or_freed() {
        let drops = AtomicUsize::new(0);
        let a = VArc::new(Count(&drops));
        VArc::make_immortal(&a);
        let before = VArc::strong_count(&a);
        let copies: Vec<_> = (0..100).map(|_| a.clone()).collect();
        assert_eq!(VArc::strong_count(&a), before, "clones are not counted");
        assert!(copies.iter().all(|c| VArc::ptr_eq(c, &a)));
        assert!(copies.iter().all(|c| VArc::as_ptr(c) == VArc::as_ptr(&a)));
        drop(copies);
        drop(a);
        assert_eq!(drops.load(Ordering::SeqCst), 0, "never freed");
    }

    #[test]
    fn make_mut_copies_shared_and_immortal_data() {
        let mut a = VArc::new(vec![1]);
        VArc::make_mut(&mut a).push(2);
        assert_eq!(*a, vec![1, 2]);
        let b = a.clone();
        VArc::make_mut(&mut a).push(3);
        assert_eq!((&*a, &*b), (&vec![1, 2, 3], &vec![1, 2]));
        VArc::make_immortal(&a);
        let c = a.clone();
        VArc::make_mut(&mut a).push(4);
        assert_eq!((&*a, &*c), (&vec![1, 2, 3, 4], &vec![1, 2, 3]));
    }

    #[test]
    fn weak_references() {
        let a = VArc::new(5);
        let w = VArc::downgrade(&a);
        assert_eq!(*w.upgrade().unwrap(), 5);
        drop(a);
        assert!(w.upgrade().is_none());
        let b = VArc::new(6);
        VArc::make_immortal(&b);
        let w = VArc::downgrade(&b);
        drop(b);
        assert_eq!(*w.upgrade().unwrap(), 6, "an immortal object stays alive");
    }

    #[test]
    fn weak_blocks_make_mut_in_place() {
        let mut a = VArc::new(vec![1]);
        let w = VArc::downgrade(&a);
        let orig_ptr = VArc::as_ptr(&a);
        VArc::make_mut(&mut a).push(2);
        assert_ne!(VArc::as_ptr(&a), orig_ptr);
        assert!(w.upgrade().is_none());
        assert_eq!(*a, vec![1, 2]);
    }

    #[test]
    fn concurrent_clones_and_drops() {
        let a = VArc::new(vec![1u64; 16]);
        std::thread::scope(|s| {
            for t in 0..8 {
                let a = a.clone();
                s.spawn(move || {
                    for i in 0..10_000 {
                        let c = a.clone();
                        if t == 0 && i == 5_000 {
                            VArc::make_immortal(&c);
                        }
                        assert_eq!(c.len(), 16);
                    }
                });
            }
        });
        assert!(VArc::is_immortal_value(&a));
    }

    #[test]
    fn size_and_niche() {
        assert_eq!(std::mem::size_of::<VArc<u64>>(), 8);
        assert_eq!(std::mem::size_of::<Option<VArc<u64>>>(), 8);
        assert_eq!(std::mem::size_of::<VWeak<u64>>(), 8);
    }
}

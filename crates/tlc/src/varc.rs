//! `VArc`: the reference-counted pointer of TLA+ values, with *immortal* objects.
//!
//! With several workers, TLC's values are shared between threads: a constant such as
//! `Procs`, the process ids in it, the values of the initial states (kept by every
//! successor until changed). Each clone and drop of an `Arc` is an atomic update of its
//! count; when many cores update the count of the same object, its cache line moves between
//! them on every update, and reading the object (which shares that line) stalls as well. In
//! Java, sharing a reference costs nothing.
//!
//! A `VArc` is an `Arc` with a flag: once [`VArc::make_immortal`] has been called, the
//! object is never freed (one reference is leaked) and clones and drops no longer touch the
//! count: a clone copies the pointer, a drop does nothing. Values that live for the whole
//! run (constant definitions, the configuration's values, the initial states) are made
//! immortal before the workers start ([`crate::value::Value::make_immortal`]).
//!
//! Everything else behaves as `std::sync::Arc` (which it wraps): `Weak` references, counts,
//! `make_mut`.

use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};

struct Imm<T> {
    /// Set once (never cleared) by `make_immortal`.
    immortal: AtomicBool,
    data: T,
}

pub struct VArc<T>(ManuallyDrop<Arc<Imm<T>>>);

impl<T> VArc<T> {
    #[inline]
    pub fn new(data: T) -> Self {
        VArc(ManuallyDrop::new(Arc::new(Imm { immortal: AtomicBool::new(false), data })))
    }

    #[inline]
    fn is_immortal(&self) -> bool {
        // Relaxed: the flag only ever goes from false to true, and an object made immortal
        // is never freed; a thread that still sees `false` counts a clone or drop normally,
        // which at worst leaves the count of an immortal object too high.
        self.0.immortal.load(Ordering::Relaxed)
    }

    /// Never free this object, and stop counting its references (see the module doc).
    /// Call it before the object is shared with other threads (cheaper, not required).
    pub fn make_immortal(this: &Self) {
        if !this.is_immortal() {
            // The leaked reference keeps the count above zero for good: pointer copies made
            // from now on (see `Clone`) stay valid.
            std::mem::forget(Arc::clone(&this.0));
            this.0.immortal.store(true, Ordering::Release);
        }
    }

    pub fn is_immortal_value(this: &Self) -> bool {
        this.is_immortal()
    }

    #[inline]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        Arc::ptr_eq(&a.0, &b.0)
    }

    /// The address of the data (stable while any reference exists).
    #[inline]
    pub fn as_ptr(this: &Self) -> *const T {
        &this.0.data as *const T
    }

    pub fn strong_count(this: &Self) -> usize {
        Arc::strong_count(&this.0)
    }

    pub fn downgrade(this: &Self) -> VWeak<T> {
        VWeak(Arc::downgrade(&this.0))
    }

    /// `Arc::make_mut`: the data, copied first unless this is the only reference.
    pub fn make_mut(this: &mut Self) -> &mut T
    where
        T: Clone,
    {
        if this.is_immortal() || Arc::get_mut(&mut this.0).is_none() {
            *this = VArc::new(this.0.data.clone());
        }
        &mut Arc::get_mut(&mut this.0).expect("unique").data
    }
}

impl<T> Clone for VArc<T> {
    #[inline]
    fn clone(&self) -> Self {
        if self.is_immortal() {
            // SAFETY: a bitwise copy of the `Arc` that is never dropped (`Drop` skips
            // immortal objects); the object it points to is never freed, because
            // `make_immortal` leaked a counted reference to it.
            VArc(ManuallyDrop::new(unsafe { std::ptr::read(&*self.0) }))
        } else {
            if Arc::strong_count(&self.0) >= PROMOTE_AT {
                Self::promote(self);
            }
            VArc(ManuallyDrop::new(Arc::clone(&self.0)))
        }
    }
}

/// Reference count at which a clone makes the object immortal (see [`VArc::promote`]).
const PROMOTE_AT: usize = 1 << 12;
/// At most this many objects are made immortal by [`VArc::promote`].
const PROMOTE_MAX: usize = 1 << 16;
static PROMOTED: AtomicUsize = AtomicUsize::new(0);

impl<T> VArc<T> {
    /// Make a widely shared object immortal. A value that many states share unchanged
    /// (a variable's value that later steps keep) is cloned and dropped by all the
    /// workers, and its count becomes the hottest cache line of the run. With
    /// `PROMOTE_AT` live references the leaked object is small next to the memory that
    /// refers to it; `PROMOTE_MAX` bounds what is leaked in all.
    #[cold]
    #[inline(never)]
    fn promote(this: &Self) {
        if PROMOTED.fetch_add(1, Ordering::Relaxed) < PROMOTE_MAX {
            Self::make_immortal(this);
        }
    }
}

impl<T> Drop for VArc<T> {
    #[inline]
    fn drop(&mut self) {
        if !self.is_immortal() {
            // SAFETY: dropped exactly once, here.
            unsafe { ManuallyDrop::drop(&mut self.0) }
        }
    }
}

impl<T> std::ops::Deref for VArc<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        &self.0.data
    }
}

impl<T> AsRef<T> for VArc<T> {
    fn as_ref(&self) -> &T {
        &self.0.data
    }
}

impl<T> std::borrow::Borrow<T> for VArc<T> {
    fn borrow(&self) -> &T {
        &self.0.data
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for VArc<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.data.fmt(f)
    }
}

impl<T: Default> Default for VArc<T> {
    fn default() -> Self {
        VArc::new(T::default())
    }
}

impl<T: PartialEq> PartialEq for VArc<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0.data == other.0.data
    }
}

impl<T: Eq> Eq for VArc<T> {}

impl<T: std::hash::Hash> std::hash::Hash for VArc<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.data.hash(state)
    }
}

impl<T> From<T> for VArc<T> {
    fn from(data: T) -> Self {
        VArc::new(data)
    }
}

/// A weak reference to a [`VArc`] (`std::sync::Weak`).
pub struct VWeak<T>(Weak<Imm<T>>);

impl<T> VWeak<T> {
    pub fn upgrade(&self) -> Option<VArc<T>> {
        self.0.upgrade().map(|a| VArc(ManuallyDrop::new(a)))
    }

    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        Weak::ptr_eq(&a.0, &b.0)
    }
}

impl<T> Clone for VWeak<T> {
    fn clone(&self) -> Self {
        VWeak(self.0.clone())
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
}

//! Emulation of Java's `java.lang.StackOverflowError` for runaway recursion.
//!
//! A non-terminating RECURSIVE operator or recursive function makes Java's
//! evaluator overflow the JVM thread stack; the `StackOverflowError` is
//! caught by the checker's handlers and reported as EC.SYSTEM_STACK_OVERFLOW
//! ("This was a Java StackOverflowError. ..."). Natively, the same recursion
//! would hit the thread's guard page and abort the process, so the evaluator
//! checks the remaining stack where it recurses (operator application,
//! function and closure application, the non-hot node kinds) and raises
//! [`EvalError::stack_overflow`] once less than a safety margin is left.
//!
//! The check compares the stack pointer with a per-thread limit (lowest
//! usable address plus the margin) kept in a thread-local; it is computed on
//! a thread's first check from the thread's stack bounds. Every thread that
//! evaluates has a known, large stack (`EVAL_STACK`), so the depth at which
//! the port gives up differs from Java's (which depends on the JVM's `-Xss`
//! and frame sizes, and varies between runs) -- only the reported output is
//! the same, not side effects (`Print`) repeated once per recursion level.

use crate::value::EvalError;
use std::cell::Cell;

/// Stack size of every thread that evaluates TLA+ expressions (the main
/// evaluation thread, model-checking and simulation workers).
pub const EVAL_STACK: usize = 512 << 20;

thread_local! {
    /// The lowest stack address the evaluator may use on this thread
    /// (`usize::MAX`: not yet computed, so the first check takes the cold
    /// path; 0: unknown bounds, never checked).
    static LIMIT: Cell<usize> = const { Cell::new(usize::MAX) };
}

#[inline(always)]
fn stack_pointer() -> usize {
    let sp: usize;
    #[cfg(target_arch = "aarch64")]
    unsafe {
        std::arch::asm!("mov {}, sp", out(reg) sp, options(nomem, nostack, preserves_flags));
    }
    #[cfg(target_arch = "x86_64")]
    unsafe {
        std::arch::asm!("mov {}, rsp", out(reg) sp, options(nomem, nostack, preserves_flags));
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        let x = 0u8;
        sp = std::hint::black_box(&x) as *const u8 as usize;
    }
    sp
}

/// Fails with a `StackOverflowError` when the current thread's stack is
/// nearly exhausted.
#[inline(always)]
pub fn check() -> Result<(), EvalError> {
    if stack_pointer() < LIMIT.with(|l| l.get()) {
        return slow_check();
    }
    Ok(())
}

#[cold]
#[inline(never)]
fn slow_check() -> Result<(), EvalError> {
    if exhausted() {
        Err(EvalError::stack_overflow())
    } else {
        Ok(())
    }
}

/// Is the current thread's stack nearly exhausted (for callers with their
/// own error type; not for hot paths)?
#[inline(never)]
pub fn exhausted() -> bool {
    let mut limit = LIMIT.with(|l| l.get());
    if limit == usize::MAX {
        limit = match bounds() {
            Some((low, size)) => low + margin(size),
            None => 0,
        };
        LIMIT.with(|l| l.set(limit));
    }
    stack_pointer() < limit
}

/// Free stack the evaluator keeps in reserve when it reports an overflow:
/// enough for the deepest evaluation between two checks and the unwinding.
fn margin(size: usize) -> usize {
    (size / 8).clamp(256 << 10, 32 << 20)
}

/// (lowest address, size) of the current thread's stack.
#[cfg(target_os = "macos")]
fn bounds() -> Option<(usize, usize)> {
    extern "C" {
        fn pthread_self() -> usize;
        fn pthread_get_stackaddr_np(t: usize) -> *mut u8;
        fn pthread_get_stacksize_np(t: usize) -> usize;
    }
    unsafe {
        let t = pthread_self();
        let top = pthread_get_stackaddr_np(t) as usize;
        let size = pthread_get_stacksize_np(t);
        (top > size && size > 0).then(|| (top - size, size))
    }
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn bounds() -> Option<(usize, usize)> {
    #[repr(C, align(16))]
    struct Attr([u8; 128]);
    extern "C" {
        fn pthread_self() -> usize;
        fn pthread_getattr_np(t: usize, attr: *mut Attr) -> i32;
        fn pthread_attr_getstack(attr: *const Attr, addr: *mut *mut u8, size: *mut usize) -> i32;
        fn pthread_attr_destroy(attr: *mut Attr) -> i32;
    }
    unsafe {
        let mut attr = Attr([0; 128]);
        if pthread_getattr_np(pthread_self(), &mut attr) != 0 {
            return None;
        }
        let mut addr = std::ptr::null_mut();
        let mut size = 0usize;
        let r = pthread_attr_getstack(&attr, &mut addr, &mut size);
        pthread_attr_destroy(&mut attr);
        (r == 0 && size > 0).then(|| (addr as usize, size))
    }
}

#[cfg(not(any(target_os = "macos", all(target_os = "linux", target_env = "gnu"))))]
fn bounds() -> Option<(usize, usize)> {
    None
}

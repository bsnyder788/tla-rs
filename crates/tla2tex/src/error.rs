//! Java exceptions, modelled as panics carrying a [`Thrown`] payload so the
//! deeply nested Java control flow ports one-to-one.  The entry points in
//! [`crate::tla`] / [`crate::tex`] catch them and report them the way the
//! JVM reports an uncaught exception.

use std::panic::{self, AssertUnwindSafe};

#[derive(Debug, Clone)]
pub enum Thrown {
    /// `tla2tex.TLA2TexException` with its message.
    Tla2Tex(String),
    /// `java.lang.Error` (thrown by `Debug.ReportBug`).
    Bug,
    /// Any other runtime exception: the text of `Throwable.toString()`,
    /// e.g. `java.lang.NumberFormatException: For input string: "x"`.
    Java(String),
    /// `System.exit(code)`.
    Exit(i32),
}

impl Thrown {
    /// `Throwable.getMessage()`.
    pub fn message(&self) -> String {
        match self {
            Thrown::Tla2Tex(m) => m.clone(),
            Thrown::Bug => "null".into(),
            Thrown::Java(s) => match s.split_once(": ") {
                Some((_, m)) => m.to_string(),
                None => "null".into(),
            },
            Thrown::Exit(_) => String::new(),
        }
    }

    /// `catch (Exception e)` catches everything but `java.lang.Error`.
    pub fn is_exception(&self) -> bool {
        matches!(self, Thrown::Tla2Tex(_) | Thrown::Java(_))
    }
}

pub fn throw(t: Thrown) -> ! {
    panic::panic_any(t)
}

pub fn throw_java(s: String) -> ! {
    throw(Thrown::Java(s))
}

pub fn npe() -> ! {
    throw_java("java.lang.NullPointerException".into())
}

/// Convert a panic payload to the Java exception it stands for.  Rust
/// index-out-of-bounds panics become `ArrayIndexOutOfBoundsException`.
pub fn from_payload(p: Box<dyn std::any::Any + Send>) -> Thrown {
    if let Some(t) = p.downcast_ref::<Thrown>() {
        return t.clone();
    }
    let msg = if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else if let Some(s) = p.downcast_ref::<&str>() {
        s.to_string()
    } else {
        String::new()
    };
    // "index out of bounds: the len is 3 but the index is 5"
    if let Some(rest) = msg.strip_prefix("index out of bounds: the len is ") {
        if let Some((len, idx)) = rest.split_once(" but the index is ") {
            return Thrown::Java(format!(
                "java.lang.ArrayIndexOutOfBoundsException: Index {} out of bounds for length {}",
                idx, len
            ));
        }
    }
    Thrown::Java(format!("java.lang.RuntimeException: {}", msg))
}

/// Run `f`, converting any panic to a [`Thrown`].
pub fn catch<T>(f: impl FnOnce() -> T) -> Result<T, Thrown> {
    panic::catch_unwind(AssertUnwindSafe(f)).map_err(from_payload)
}

type Hook = Box<dyn Fn(&panic::PanicHookInfo<'_>) + Sync + Send + 'static>;

/// Restores the previous panic hook when dropped.
pub struct HookGuard(Option<Hook>);

impl Drop for HookGuard {
    fn drop(&mut self) {
        if let Some(h) = self.0.take() {
            panic::set_hook(h);
        }
    }
}

/// Install a panic hook that prints nothing (the payloads are reported by
/// [`report_uncaught`]).  Returns a guard restoring the previous hook.
pub fn silence_panics() -> HookGuard {
    let prev = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    HookGuard(Some(prev))
}

/// What the JVM does with an uncaught exception in `main`: print
/// `Exception in thread "main" <toString()>` (plus a stack trace, which
/// the port omits) on stderr and exit with status 1.
pub fn report_uncaught(t: &Thrown) -> i32 {
    match t {
        Thrown::Exit(c) => *c,
        Thrown::Tla2Tex(m) => {
            eprintln!(
                "Exception in thread \"main\" tla2tex.TLA2TexException: {}",
                m
            );
            1
        }
        Thrown::Bug => {
            eprintln!("Exception in thread \"main\" java.lang.Error");
            1
        }
        Thrown::Java(s) => {
            eprintln!("Exception in thread \"main\" {}", s);
            1
        }
    }
}

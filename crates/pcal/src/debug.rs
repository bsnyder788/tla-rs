//! Port of `pcal.PcalDebug`, `util.ToolIO` (output) and the exception classes
//! of `pcal.exception`.

use crate::ast::Node;
use crate::params::g;

/// All of the translator's checked exceptions (`UnrecoverableException` and
/// its subclasses) carry a message and, for `UnrecoverablePositionedException`,
/// an optional AST node whose location is reported.
#[derive(Clone)]
pub struct PcalError {
    pub msg: String,
    pub pos: Option<Node>,
}

impl PcalError {
    pub fn new(msg: impl Into<String>) -> Self {
        PcalError {
            msg: msg.into(),
            pos: None,
        }
    }
    pub fn at(msg: impl Into<String>, pos: &Node) -> Self {
        PcalError {
            msg: msg.into(),
            pos: Some(pos.clone()),
        }
    }
    /// Re-wrap keeping only the message (`new XException(e.getMessage())`).
    pub fn msg_only(self) -> Self {
        PcalError {
            msg: self.msg,
            pos: None,
        }
    }
}

impl std::fmt::Debug for PcalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "PcalError({:?})", self.msg)
    }
}

pub type PResult<T> = Result<T, PcalError>;

/// Panic payload of `PcalDebug.ReportBug` (Java: `throw new Error(..)`).
pub struct ReportBugError(pub String);

/// `ToolIO.out.println`
pub fn println(s: &str) {
    let tool = g(|g| {
        if g.tool_mode {
            g.messages.push(s.to_string());
            true
        } else {
            false
        }
    });
    if !tool {
        use std::io::Write;
        let out = std::io::stdout();
        let mut l = out.lock();
        let _ = l.write_all(s.as_bytes());
        let _ = l.write_all(b"\n");
        let _ = l.flush();
    }
}

pub const UNRECOVERABLE_ERROR: &str = "\nUnrecoverable error:\n -- ";
pub const WARNING: &str = "Warning: ";
pub const ERROR_POSTFIX: &str = ".\n";

/// `PcalDebug.reportError(UnrecoverableException)`
pub fn report_error_e(e: &PcalError) {
    match &e.pos {
        Some(ast) => report_error_at(&e.msg, Some(ast)),
        None => report_error(&e.msg),
    }
}

/// `PcalDebug.reportWarning`
pub fn report_warning(text: &str) {
    println(&format!("{}{}", WARNING, text));
}

/// `PcalDebug.reportInfo`
pub fn report_info(text: &str) {
    println(text);
}

/// `PcalDebug.reportError(String)`
pub fn report_error(message: &str) {
    println(&format!(
        "{}{}{}",
        UNRECOVERABLE_ERROR, message, ERROR_POSTFIX
    ));
}

/// `PcalDebug.reportError(String, AST)`
pub fn report_error_at(message: &str, ast: Option<&Node>) {
    match ast {
        Some(a) if a.borrow().line != 0 => {
            let loc = a.borrow().location();
            report_error(&format!("{}\n    at {}", message, loc));
        }
        _ => report_error(message),
    }
}

/// `PcalDebug.ReportBug`: prints the message and throws a Java `Error`.
pub fn report_bug(msg: &str) -> ! {
    let sb = format!(
        "You have discovered a bug in pcal.trans.\nSend the following information and the\ninput file to the current maintainer(s).\n\n -- {}.",
        msg
    );
    println("");
    println(&sb);
    println("");
    std::panic::panic_any(ReportBugError(sb));
}

/// `PcalDebug.Assert(boolean)`
pub fn assert(val: bool) {
    if !val {
        report_bug("Assertion failure");
    }
}

/// `PcalDebug.Assert(boolean, String)`
pub fn assert_msg(val: bool, msg: &str) {
    if !val {
        report_bug(&format!("Failure of assertion: {}", msg));
    }
}

/// Panic payload used to emulate a Java `RuntimeException` that is caught by
/// `ParseAlgorithm.getAlgorithm` (`catch (final RuntimeException e)`).
pub struct JavaRuntimeException(pub String);

pub fn runtime_exception(msg: &str) -> ! {
    std::panic::panic_any(JavaRuntimeException(msg.to_string()))
}

thread_local! {
    static QUIET_PANICS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Run `f`, catching panics (Java runtime exceptions). While `f` runs, the
/// default panic message is suppressed on this thread.
pub fn catch_runtime<R>(f: impl FnOnce() -> R) -> std::thread::Result<R> {
    install_quiet_hook();
    QUIET_PANICS.with(|q| q.set(q.get() + 1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    QUIET_PANICS.with(|q| q.set(q.get() - 1));
    r
}

fn install_quiet_hook() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let quiet = QUIET_PANICS.with(|q| q.get() > 0)
                && std::env::var_os("PCAL_SHOW_PANICS").is_none();
            if !quiet {
                prev(info);
            }
        }));
    });
}

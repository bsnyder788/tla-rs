//! Rust port of the PlusCal translator (`pcal.trans` from tlaplus/tlaplus).
//!
//! The module structure follows the Java classes:
//! `trans` (driver), `ParseAlgorithm` (`parse`), `Tokenize`, `PcalCharReader`,
//! `AST`, `TLAExpr`/`TLAToken` (`expr`), `PcalSymTab`, `PcalFixIDs`,
//! `PcalTranslate` (`translate`), `PcalTLAGen` (`tlagen`), `Changed`,
//! `PcalBuiltInSymbols` (`builtins`), `PcalParams` (`params`), `PcalDebug`.

pub mod ast;
pub mod builtins;
pub mod changed;
pub mod charreader;
pub mod debug;
pub mod expr;
pub mod fixids;
pub mod params;
pub mod parse;
pub mod symtab;
pub mod tlagen;
pub mod tokenize;
pub mod trans;
pub mod translate;
pub mod validator;

pub use trans::{STATUS_EXIT_WITHOUT_ERROR, STATUS_EXIT_WITH_ERRORS, STATUS_OK};

/// Result of running the translator in "tool mode" (Java `ToolIO.TOOL`).
#[derive(Debug, Clone)]
pub struct ToolRun {
    /// Return value of `trans.runMe`.
    pub status: i32,
    /// Messages printed through `ToolIO.out.println` (Java `ToolIO.getAllMessages()`).
    pub messages: Vec<String>,
}

/// Runs `trans.runMe(args)` in tool mode: nothing is printed, the messages
/// are returned. Mirrors how the Java test-suite invokes the translator.
pub fn run_tool(args: &[String]) -> ToolRun {
    params::g(|g| {
        g.tool_mode = true;
        g.messages.clear();
    });
    let status = run_protected(args);
    let messages = params::g(|g| {
        g.tool_mode = false;
        std::mem::take(&mut g.messages)
    });
    ToolRun { status, messages }
}

/// Runs `trans.main(args)` (system mode): messages go to stdout. Returns the
/// process exit code Java would use (`System.exit(status)`).
pub fn main_with_args(args: &[String]) -> i32 {
    params::g(|g| g.tool_mode = false);
    let status = run_protected(args);
    status & 0xFF
}

/// A `PcalDebug.ReportBug` (Java `Error`) or an unexpected runtime exception
/// escapes `trans.runMe`; Java would print a stack trace and exit with 1.
fn run_protected(args: &[String]) -> i32 {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| trans::run_me(args))) {
        Ok(s) => s,
        Err(p) => {
            let msg = if let Some(b) = p.downcast_ref::<debug::ReportBugError>() {
                format!("java.lang.Error: {}", b.0)
            } else if let Some(r) = p.downcast_ref::<debug::JavaRuntimeException>() {
                format!("java.lang.{}", r.0)
            } else if let Some(s) = p.downcast_ref::<String>() {
                format!("java.lang.RuntimeException: {}", s)
            } else if let Some(s) = p.downcast_ref::<&str>() {
                format!("java.lang.RuntimeException: {}", s)
            } else {
                "java.lang.RuntimeException".to_string()
            };
            eprintln!("Exception in thread \"main\" {}", msg);
            1
        }
    }
}

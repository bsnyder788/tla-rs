//! TLC model checker: a Rust port of `tlc2` from the TLA+ tools.
//!
//! # Embedding
//!
//! The supported entry point for programs that ship the tools inside their
//! own executable is [`run`]: it takes the `tlc` command line and returns the
//! exit code. A run assumes it has the process to itself (it leaks values on
//! purpose, keeps global state and may exit the process), so embedders start
//! a child process of their own executable for it rather than calling it
//! in-process repeatedly. For speed, use [`MiMalloc`] as the global allocator:
//!
//! ```ignore
//! #[global_allocator]
//! static GLOBAL: tlc::MiMalloc = tlc::MiMalloc;
//! ```
//!
//! Versions follow the command line and its output (`-tool` messages), the
//! contract embedders rely on: a breaking change there is a major version
//! (minor while 0.x).

pub mod builtins;
pub mod ce;
pub mod checker;
pub mod checkpoint;
pub mod compile;
pub mod config;
pub mod covcost;
pub mod coverage;
pub mod debug;
pub mod dfid;
pub mod distributed;
pub mod driver;
pub mod dump;
pub mod ec;
pub mod enumerable;
pub mod enumerate;
pub mod eval;
pub mod fp64;
pub mod fpset;
pub mod ir;
pub mod jrandom;
pub mod json;
pub mod ksubset;
pub mod livecheck1;
pub mod liveness;
pub mod modules;
pub mod mp;
pub mod overrides;
pub mod parallel;
pub mod pretty;
pub mod repl;
pub mod simulate;
pub mod spec_te;
pub mod stack;
pub mod value;
pub mod varc;
pub mod vos;

/// The allocator `tlc` is tuned for (TLC allocates many short-lived values).
pub use mimalloc::MiMalloc;

/// The version: `<package version> (<git commit>)`, or just the package
/// version when built outside a git checkout without `TLA_RS_COMMIT`.
pub const VERSION: &str = env!("TLA_RS_VERSION");

/// The git commit this was built from (short hash), empty if unknown.
pub const COMMIT: &str = env!("TLA_RS_COMMIT");

/// Run the tools with the `tlc` command line `args` (without the program
/// name; `SANY ...`, `XMLExporter ...` and `formatter.Main ...` select the
/// other tools) and return the exit code, with the output flushed.
///
/// `--version` alone prints `tla-rs <VERSION>`.
pub fn run(args: &[String]) -> i32 {
    if let [a] = args {
        if a == "--version" {
            println!("tla-rs {VERSION}");
            return 0;
        }
    }
    let code = driver::main_with_args(args);
    mp::flush();
    code
}

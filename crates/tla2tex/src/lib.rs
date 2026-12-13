//! Rust port of TLATeX: `tla2tex.TLA` (typeset a TLA+ module) and
//! `tla2tex.TeX` (typeset the `tla`/`pcal`/`ppcal` environments of a LaTeX
//! document), from `tla2tools.jar`.
//!
//! The port follows the Java sources (`src/tla2tex/*.java`) class by class;
//! see `docs/PORTING.md`.

// The port keeps Java's index-based loops so it can be read side by side
// with the Java sources.
#![allow(clippy::needless_range_loop)]

pub mod debug;
pub mod error;
pub mod exec;
pub mod find_alignments;
pub mod format_comments;
pub mod jstr;
pub mod latex_output;
pub mod misc;
pub mod params;
pub mod resources;
pub mod symbols;
pub mod tex;
pub mod tla;
pub mod token;
pub mod tokenize_comment;
pub mod tokenize_spec;
pub mod write_tla;

/// Dispatch on a Java main-class name: `tla2tex.TLA` / `tla2tex.TeX`.
/// Returns `None` if `class` is not a TLATeX entry point.
pub fn dispatch(class: &str, args: &[String]) -> Option<i32> {
    match class {
        "tla2tex.TLA" | "TLATeX" => Some(tla::main_with_args(args)),
        "tla2tex.TeX" => Some(tex::main_with_args(args)),
        _ => None,
    }
}

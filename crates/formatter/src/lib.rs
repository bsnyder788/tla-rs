//! Rust port of the TLA+ formatter of tla2tools (`formatter.Main`,
//! `formatter.TLAPlusFormatter` and the construct handlers), including the
//! subset of the prettier4j pretty-printing library it uses ([`doc`]) and
//! SANY's concrete syntax tree ([`st`]).
//!
//! The command line is `tlc formatter.Main [OPTIONS] <FILE> [OUTFILE]` (see
//! [`cli`]); see "Formatter" in `docs/PORTING.md`.
#![allow(non_upper_case_globals)]
pub mod builder;
pub mod cli;
pub mod compare;
pub mod config;
pub mod doc;
pub mod format;
pub mod log;

/// SANY's concrete syntax tree and its node kinds (in tla-front, which also
/// uses them to intern strings in SANY's order).
pub use tla_front::st;
pub use tla_front::st_kinds as kinds;

pub use compare::AstResult;
pub use config::{FormatConfig, ListFormatStrategy};
pub use doc::Doc;
pub use format::{FormatError, TlaPlusFormatter};

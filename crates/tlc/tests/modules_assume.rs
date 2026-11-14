//! Rust-port tests of the standard-module overrides (`tlc2.module.*`) and value
//! semantics (`tlc2.value.impl.*`), checked through TLA+ assumptions.
mod common;
use common::*;

fn assume_ok(spec: &str) {
    let t = Setup::new(spec).run();
    t.assert_not_recorded(ec::TLC_ASSUMPTION_FALSE);
    t.assert_not_recorded(ec::TLC_ASSUMPTION_EVALUATION_ERROR);
    t.assert_recorded(ec::TLC_FINISHED);
}

/// Error codes/messages and semantics of Naturals, Integers, Sequences,
/// FiniteSets, TLC, TLCExt, Bags and Randomization.
#[test]
fn modules_overrides() {
    assume_ok("ModulesOverrides");
}

/// Java: tlc2.tool.EmptySetEqAssumeTest (wrapped with a trivial behavior spec).
#[test]
fn empty_set_eq_assume() {
    assume_ok("ModulesW_EmptySetEqAssume");
}

/// Java: tlc2.tool.ModuleSemanticsAssumeTest (wrapped with a trivial behavior spec).
#[test]
fn module_semantics_assume() {
    assume_ok("ModulesW_ModuleSemanticsAssume");
}

/// Java: tlc2.tool.NormalizationAssumeTest.
#[test]
fn normalization_assume() {
    assume_ok("ModulesW_NormalizationAssume");
}

/// Java: tlc2.tool.ValueSemanticsAssumeTest.
#[test]
fn value_semantics_assume() {
    assume_ok("ModulesW_ValueSemanticsAssume");
}

//! Sets of literals are built once and reused (`Ir::literal_set`). Their value and
//! membership must stay TLC's unnormalized `SetEnumValue` (expected values from
//! tla2tools.jar).
mod common;
use common::*;

#[test]
fn reused_literal_sets_keep_the_state_space() {
    let t = Setup::new("LiteralSets").run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_not_recorded(ec::GENERAL);
    t.assert_not_recorded(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR);
    t.assert_stats("4", "4", "0");
}

/// `0 \in {"a", "b"}`: the unnormalized set's linear `equals` fails (a normalized set's
/// binary search would report a comparison instead).
#[test]
fn membership_errors_are_the_unnormalized_sets() {
    let t = Setup::new("LiteralSetsError").run();
    assert!(
        t.output.contains("Attempted to check equality of string \"a\" with non-string"),
        "{}",
        t.output
    );
    t.assert_recorded(ec::GENERAL);
}

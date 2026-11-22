//! Actions guarded by `pc[self] = "label"` are skipped without being evaluated in states
//! where the guard is false (`checker::guard_false`). The results must be TLC's: the same
//! state space, and TLC's error when a guard cannot be decided (expected values from
//! tla2tools.jar).
mod common;
use common::*;

#[test]
fn skipped_guards_keep_the_state_space() {
    let t = Setup::new("LabelGuards").run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_not_recorded(ec::GENERAL);
    t.assert_stats("55", "27", "0");
}

#[test]
fn skipped_guards_keep_the_state_space_with_workers() {
    let t = Setup::new("LabelGuards").args(&["-workers", "4"]).run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_stats("55", "27", "0");
}

/// `pc[<<"q", 1>>]` is 7: comparing it with "a" is TLC's error, so the guard is evaluated.
#[test]
fn an_undecidable_guard_is_evaluated() {
    let t = Setup::new("LabelGuardsError").run();
    assert!(
        t.output.contains("Attempted to check equality of integer 7 with non-integer"),
        "{}",
        t.output
    );
    // "TLC threw an unexpected exception" (EC.GENERAL), as with tla2tools.jar.
    t.assert_recorded(ec::GENERAL);
}

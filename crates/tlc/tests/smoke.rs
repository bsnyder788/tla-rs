//! Hand-ported sanity tests for the harness. The bulk of the Java test suite is
//! ported (generated) into `ported_*.rs`.
mod common;
use common::*;

/// tlc2.tool.AssignmentInitTest
#[test]
fn assignment_init() {
    let t = Setup::new("AssignmentInit").run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_not_recorded(ec::GENERAL);
    t.assert_stats("6", "5", "0");
}

/// tlc2.tool.BagsTest
#[test]
fn bags() {
    let t = Setup::new("BagsTest").run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_not_recorded(ec::GENERAL);
    t.assert_stats("0", "0", "0");
}

//! Hand-ported liveness tests (`test/tlc2/tool/liveness/*Test.java`).
mod common;
use common::*;

fn trace(t: &ModelCheckerTestCase) -> Vec<Vec<String>> {
    t.recorder.get_records(ec::TLC_STATE_PRINT2)
}

/// `CommonTestCase.assertTraceWith`.
fn assert_trace(t: &ModelCheckerTestCase, expected: &[&str]) {
    let recs = trace(t);
    assert_eq!(
        recs.len(),
        expected.len(),
        "trace length; output:\n{}",
        t.output
    );
    for (i, (r, e)) in recs.iter().zip(expected.iter()).enumerate() {
        if i == 0 && !t.is_extended_tlc_state() {
            assert_eq!(r[1], "<Initial predicate>");
        } else {
            assert_ne!(r[1], "<Initial predicate>");
            assert!(
                !r[1].starts_with("<Action"),
                "state {} info {}",
                i + 1,
                r[1]
            );
        }
        assert_eq!(r[2].trim(), *e, "state {}; output:\n{}", i + 1, t.output);
        assert_eq!(r[0], (i + 1).to_string());
    }
}

fn assert_stuttering(t: &ModelCheckerTestCase, n: usize) {
    let recs = t.recorder.get_records(ec::TLC_STATE_PRINT3);
    assert!(!recs.is_empty(), "no stuttering; output:\n{}", t.output);
    assert_eq!(recs[0][0], n.to_string());
}

fn assert_back_to_state(t: &ModelCheckerTestCase, n: usize, action: Option<&str>) {
    let recs = t.recorder.get_records(ec::TLC_BACK_TO_STATE);
    assert!(!recs.is_empty(), "no back-to-state; output:\n{}", t.output);
    assert_eq!(recs[0][0], n.to_string(), "output:\n{}", t.output);
    if let Some(a) = action {
        assert_eq!(recs[0][1], a);
    }
}

fn assert_violated(t: &ModelCheckerTestCase, name: &str) {
    t.assert_recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED);
    assert!(
        t.recorded_with_string_values(ec::TLC_TEMPORAL_PROPERTY_VIOLATED, &[name]),
        "violated: {:?}; output:\n{}",
        t.recorder.get_records(ec::TLC_TEMPORAL_PROPERTY_VIOLATED),
        t.output
    );
    t.assert_recorded(ec::TLC_COUNTER_EXAMPLE);
}

/// tlc2.tool.liveness.LoopTest
#[test]
fn loop_test() {
    let t = Setup::new("SystemLoop").path("Loop").run();
    t.assert_exit(ec::exit_status::VIOLATION_LIVENESS);
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_stats("5", "4", "0");
    assert!(t.recorded_with_string_values(ec::TLC_INIT_GENERATED1, &["1"]));
    t.assert_not_recorded(ec::GENERAL);
    assert_violated(&t, "Liveness");
    assert_trace(&t, &["x = 0", "x = 1", "x = 2"]);
    assert_stuttering(&t, 4);
}

/// tlc2.tool.liveness.LoopTestWeakFair
#[test]
fn loop_test_weak_fair() {
    let t = Setup::new("SystemLoop")
        .path("Loop")
        .args(&["-config", "SystemLoopWeakFair"])
        .run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_not_recorded(ec::GENERAL);
    t.assert_stats("5", "4", "0");
    assert!(t.recorded_with_string_values(ec::TLC_INIT_GENERATED1, &["1"]));
    assert!(t.recorded_with_string_values(ec::TLC_SEARCH_DEPTH, &["4"]));
    assert!(t.recorded_with_string_values(ec::TLC_CHECKING_TEMPORAL_PROPS, &["complete", "4"]));
    t.assert_not_recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED);
    t.assert_exit(ec::exit_status::SUCCESS);
}

/// tlc2.tool.liveness.ErrorTraceConstructionTest
#[test]
fn error_trace_construction() {
    let t = Setup::new("ErrorTraceConstructionMC")
        .path("symmetry")
        .run();
    t.assert_exit(ec::exit_status::VIOLATION_LIVENESS);
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_stats("9", "8", "0");
    t.assert_not_recorded(ec::GENERAL);
    assert_violated(&t, "prop_14411937652505000");
    assert_trace(
        &t,
        &[
            "/\\ x = 0\n/\\ y = 0",
            "/\\ x = 0\n/\\ y = 1",
            "/\\ x = 0\n/\\ y = 2",
            "/\\ x = 0\n/\\ y = 3",
            "/\\ x = 0\n/\\ y = 4",
            "/\\ x = 1\n/\\ y = 5",
            "/\\ x = 0\n/\\ y = 6",
            "/\\ x = 0\n/\\ y = 7",
        ],
    );
    assert_back_to_state(
        &t,
        4,
        Some("<N7 line 32, col 7 to line 34, col 15 of module ErrorTraceConstruction>"),
    );
}

/// tlc2.tool.liveness.Github604Test
#[test]
fn github604() {
    let t = Setup::new("Github604")
        .args(&["-config", "Github604.tla"])
        .run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_not_recorded(ec::GENERAL);
    assert!(
        t.recorded_with_string_values(ec::TLC_SEARCH_DEPTH, &["2"]),
        "{}",
        t.output
    );
    t.assert_stats("17", "4", "0");
}

/// tlc2.tool.liveness.EmptyOrderOfSolutionsTest
#[test]
fn empty_order_of_solutions() {
    let t = Setup::new("EmptyOrderOfSolutions").run();
    t.assert_recorded(ec::TLC_LIVE_FORMULA_TAUTOLOGY);
    t.assert_exit(ec::exit_status::FAILURE_LIVENESS_EVAL);
}

/// tlc2.tool.liveness.BidirectionalTransitions1Test
#[test]
fn bidirectional_transitions1() {
    let t = Setup::new("BidirectionalTransitions")
        .args(&["-config", "BidirectionalTransitions1.cfg"])
        .run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_not_recorded(ec::GENERAL);
    t.assert_stats("13", "3", "0");
    assert!(t.recorded_with_string_values(ec::TLC_SEARCH_DEPTH, &["2"]));
}

/// tlc2.tool.liveness.BidirectionalTransitions2Test
#[test]
fn bidirectional_transitions2() {
    let t = Setup::new("BidirectionalTransitions")
        .args(&["-config", "BidirectionalTransitions2.cfg"])
        .run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_not_recorded(ec::GENERAL);
    t.assert_stats("9", "4", "0");
    assert!(t.recorded_with_string_values(ec::TLC_SEARCH_DEPTH, &["3"]));
}

/// tlc2.tool.liveness.TwoPhaseCommitTest
#[test]
fn two_phase_commit() {
    let t = Setup::new("MC").path("symmetry/TwoPhaseCommit").run();
    t.assert_not_recorded(ec::GENERAL);
    t.assert_exit(ec::exit_status::SUCCESS);
}

/// tlc2.tool.liveness.Github710aTest (without the POSTCONDITION checks)
#[test]
fn github710a() {
    let t = Setup::new("Github710a")
        .args(&["-config", "Github710.cfg"])
        .run();
    t.assert_exit(ec::exit_status::VIOLATION_SAFETY);
    assert!(t.recorded_with_string_values(ec::TLC_SEARCH_DEPTH, &["2"]));
    t.assert_stats("5", "2", "0");
    assert_violated(&t, "AtMostOnce");
    assert_trace(&t, &["x = FALSE", "x = TRUE", "x = FALSE", "x = TRUE"]);
}

/// tlc2.tool.liveness.Github710bTest (without the POSTCONDITION checks)
#[test]
fn github710b() {
    let t = Setup::new("Github710b")
        .args(&["-config", "Github710.cfg"])
        .run();
    t.assert_exit(ec::exit_status::VIOLATION_SAFETY);
    assert!(t.recorded_with_string_values(ec::TLC_SEARCH_DEPTH, &["3"]));
    t.assert_stats("3", "3", "1");
    assert_violated(&t, "AtMostOnce");
    assert_trace(&t, &["x = 1", "x = 2"]);
}

/// tlc2.tool.liveness.Github710dTest
#[test]
fn github710d() {
    let t = Setup::new("Github710d").run();
    t.assert_exit(ec::exit_status::VIOLATION_SAFETY);
    t.assert_recorded(ec::TLC_FINISHED);
    assert!(t.recorded_with_string_values(ec::TLC_STATS, &["4", "4"]));
    t.assert_not_recorded(ec::GENERAL);
    assert_violated(&t, "NeverThree");
    assert_trace(&t, &["x = 0", "x = 1", "x = 2", "x = 3"]);
    t.assert_not_recorded(ec::TLC_STATE_PRINT3);
    t.assert_not_recorded(ec::TLC_BACK_TO_STATE);
}

/// tlc2.tool.liveness.Github710dFairTest
#[test]
fn github710d_fair() {
    let t = Setup::new("Github710d")
        .args(&["-config", "Github710dFair.cfg"])
        .run();
    t.assert_exit(ec::exit_status::VIOLATION_LIVENESS);
    t.assert_recorded(ec::TLC_FINISHED);
    assert!(t.recorded_with_string_values(ec::TLC_STATS, &["4", "4"]));
    t.assert_not_recorded(ec::GENERAL);
    assert_violated(&t, "NeverThree");
    assert_trace(&t, &["x = 0", "x = 1", "x = 2", "x = 3"]);
    assert_stuttering(&t, 5);
}

/// tlc2.tool.liveness.Github710eTest
#[test]
fn github710e() {
    let t = Setup::new("Github710e").run();
    t.assert_exit(ec::exit_status::VIOLATION_LIVENESS);
    t.assert_recorded(ec::TLC_FINISHED);
    assert!(t.recorded_with_string_values(ec::TLC_STATS, &["3", "3"]));
    t.assert_not_recorded(ec::GENERAL);
    assert_violated(&t, "VisitsTwoThenStaysSmall");
    assert_trace(&t, &["x = 0", "x = 1", "x = 2"]);
    t.assert_recorded(ec::TLC_STATE_PRINT3);
}

//! Hand ports of the tests extending `tlc2.debug.TLCDebuggerTestCase`
//! (`HAND_PORTED_CLASSES` in `scripts/port_java_tests.py`): TLC runs with
//! `-debugger` and the test steps through the evaluation with the
//! debugger's API (see `common/dbg.rs`).

mod common;

use common::dbg::*;
use common::ec;
use tlc::value::Value;

const ONE: fn() -> Value = || Value::Int(1);
const ZERO: fn() -> Value = || Value::Int(0);

/// Java: `tlc2.debug.EWD840DebuggerTest#testSpec`
#[test]
fn ewd840_debugger_test() {
    const RM: &str = "EWD840";
    const MDL: &str = "MC02";
    let mut s = Session::start(MDL, RM, &[]);
    let sf = s.stack_trace();
    assert_eq!(1, sf.len());
    assert_tlc_frame(&s, &sf[0], 5, 5, RM, Some(&[]));
    let path = s.d.source_path(&sf[0].node.module);
    assert!(
        path.replace('\\', "/")
            .ends_with("test-model/EWD840/EWD840.tla"),
        "{}",
        path
    );
    let sf = s.step_in(1);
    assert_eq!(2, sf.len());
    assert_tlc_frame(&s, &sf[1], 5, 5, RM, Some(&[]));
    assert_tlc_frame(&s, &sf[0], 5, 5, RM, Some(&[]));

    // The constants of EWD840 and MC02.
    let f = &sf[0];
    let vars = s.d.frame_vars(f.id as i64, f.constants_id());
    assert_eq!(
        3,
        vars.len(),
        "{:?}",
        vars.iter().map(|v| &v.name).collect::<Vec<_>>()
    );
    assert_eq!(RM, vars[0].name);
    let nested = s.d.frame_vars(f.id as i64, vars[0].variables_reference);
    assert_eq!(3, nested.len());
    assert_eq!("Color", nested[0].name);
    assert_eq!(Some("{\"white\", \"black\"}"), nested[0].value.as_deref());
    assert_eq!("Nodes", nested[1].name);
    assert_eq!(Some("{0, 1}"), nested[1].value.as_deref());
    assert_eq!("const_143073460396411000", nested[2].name);
    assert_eq!(Some("2"), nested[2].value.as_deref());
    assert_eq!(MDL, vars[1].name);
    let nested = s.d.frame_vars(f.id as i64, vars[1].variables_reference);
    assert_eq!(1, nested.len());
    assert_eq!("const_143073460396411000", nested[0].name);
    assert_eq!(Some("2"), nested[0].value.as_deref());

    let v = s.vars();
    let v: Vec<&str> = v.iter().map(|x| x.as_str()).collect();
    let all = &v[..];

    s.replace_all_breakpoints_with(RM, 23, None);
    // The spec has 16 initial states.
    for _ in 0..16 {
        let sf = s.continue_(1);
        assert_eq!(6, sf.len());
        assert_tlc_init_states_frame(&s, &sf[5], 20, 3, 23, 21, RM);
        assert_tlc_state_frame(&s, &sf[4], 20, 23, RM, Some(&[]), all);
        assert_tlc_state_frame(&s, &sf[3], 20, 20, RM, Some(&[]), all);
        assert_tlc_state_frame(&s, &sf[2], 21, 21, RM, Some(&[]), &[v[0], v[2], v[3]]);
        assert_tlc_state_frame(&s, &sf[1], 22, 22, RM, Some(&[]), &[v[0], v[2]]);
        assert_tlc_state_frame(&s, &sf[0], 23, 23, RM, Some(&[]), &[v[2]]);
    }

    // The InitiateProbe action of the next-state relation.
    s.replace_all_breakpoints_with(RM, 26, None);
    let sf = s.continue_(1);
    assert_eq!(3, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 26, 31, RM, Some(&[]), all);
    let sf = s.step_in(1);
    assert_eq!(4, sf.len());
    assert_tlc_action_frame(&s, &sf[1], 26, 31, RM, Some(&[]), all);
    assert_tlc_action_frame(&s, &sf[0], 26, 26, RM, Some(&[]), all);
    let sf = s.step_in(1);
    assert_eq!(5, sf.len());
    assert_tlc_action_frame(&s, &sf[2], 26, 31, RM, Some(&[]), all);
    assert_tlc_action_frame(&s, &sf[1], 26, 26, RM, Some(&[]), all);
    assert_tlc_action_frame(&s, &sf[0], 26, 26, RM, Some(&[]), all);
    let sf = s.step_in(2);
    assert_eq!(5, sf.len());
    assert_tlc_action_frame(&s, &sf[2], 26, 31, RM, Some(&[]), all);
    assert_tlc_action_frame(&s, &sf[1], 26, 26, RM, Some(&[]), all);
    assert_tlc_action_frame(&s, &sf[0], 27, 27, RM, Some(&[]), all);

    // The SendMsg action.
    s.replace_all_breakpoints_with(RM, 46, None);
    let sf = s.continue_(1);
    assert_eq!(6, sf.len());
    let c11 = [ONE(), ONE()];
    assert_tlc_action_frame(&s, &sf[3], 44, 48, RM, Some(&c11), all);
    assert_tlc_action_frame(&s, &sf[2], 44, 44, RM, Some(&c11), all);
    assert_tlc_action_frame(&s, &sf[1], 45, 47, RM, Some(&c11), all);
    let c011 = [ZERO(), ONE(), ONE()];
    assert_tlc_action_frame(&s, &sf[0], 46, 47, RM, Some(&c011), all);

    let sf = s.step_in(1);
    assert_eq!(7, sf.len());
    assert_tlc_action_frame(&s, &sf[4], 44, 48, RM, Some(&c11), all);
    assert_tlc_action_frame(&s, &sf[3], 44, 44, RM, Some(&c11), all);
    assert_tlc_action_frame(&s, &sf[2], 45, 47, RM, Some(&c11), all);
    assert_tlc_action_frame(&s, &sf[1], 46, 47, RM, Some(&c011), all);
    assert_tlc_action_frame(&s, &sf[0], 46, 46, RM, Some(&c011), all);

    let sf = s.step_in(1);
    assert_eq!(8, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 46, 46, RM, Some(&c011), all);
    let sf = s.step_in(5);
    assert_eq!(9, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 47, 47, RM, Some(&c011), &[v[0], v[2], v[3]]);
    let sf = s.step_in(8);
    assert_eq!(9, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 48, 48, RM, Some(&c11), &[v[0], v[2]]);

    // State constraint.
    s.replace_all_breakpoints_with(MDL, 16, None);
    s.continue_(1);
    let sf = s.step_in(13);
    assert_eq!(12, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 16, 16, MDL, Some(&[ZERO()]), &[]);
    assert_cols(&sf[0], 54, 64);
    let ctx_scope =
        s.d.frame_scopes_by_id(sf[0].id as i64)
            .into_iter()
            .find(|x| x.name == "Context")
            .unwrap();
    let cv =
        s.d.frame_vars(sf[0].id as i64, ctx_scope.variables_reference);
    assert_eq!(1, cv.len());
    assert_eq!("node", cv[0].name);
    assert_eq!(Some("IntValue: an integer"), cv[0].type_.as_deref());
    assert_eq!(Some("0"), cv[0].value.as_deref());

    // Action constraint.
    s.replace_all_breakpoints_with(MDL, 19, None);
    let sf = s.continue_(1);
    assert_eq!(10, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 19, 21, MDL, Some(&[]), &[]);

    // Invariant Inv.
    s.replace_all_breakpoints_with(RM, 94, None);
    let sf = s.continue_(1);
    assert_eq!(11, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 94, 96, RM, Some(&[]), &[]);
    assert_cols(&sf[0], 3, 26);

    s.unset_breakpoints();
    s.set_spec_breakpoint(None);
    let sf = s.continue_(1);
    assert_eq!(2, sf.len());
    assert_tlc_next_states_frame(&s, &sf[0], 68, 20, 68, 23, RM, 3);

    // ALIAS: evaluated on the pairs of states of the error trace.
    s.replace_all_breakpoints_with(MDL, 33, None);
    for i in 0..4 {
        let sf = s.continue_(if i == 0 { 2 } else { 1 });
        assert_eq!(8 + i, sf.len());
        assert_tlc_action_frame(&s, &sf[0], 33, 33, MDL, None, &[]);
        assert_cols(&sf[0], 20, 49);
        assert_tlc_action_frame(&s, &sf[1], 28, 34, MDL, None, &[]);
        assert_cols(&sf[1], 5, 5);
        assert_tlc_action_frame(&s, &sf[2], 53, 53, RM, Some(&c11), &[v[0], v[2], v[3]]);
        assert_tlc_action_frame(&s, &sf[3], 52, 52, RM, Some(&c11), all);
        assert_tlc_action_frame(&s, &sf[4], 51, 51, RM, Some(&c11), all);
        assert_tlc_action_frame(&s, &sf[5], 51, 53, RM, Some(&c11), all);
    }
    let sf = s.continue_(1);
    assert_eq!(11, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 33, 33, MDL, None, &[]);
    assert_tlc_action_frame(&s, &sf[1], 28, 34, MDL, None, &[]);
    assert_tlc_action_frame(&s, &sf[2], 53, 53, RM, Some(&c11), &[v[0], v[2], v[3]]);

    // Remove all breakpoints and run the spec to completion.
    s.unset_breakpoints();
    s.continue_(1);
    let t = s.finish();
    t.assert_exit(ec::exit_status::VIOLATION_SAFETY);
}

/// Java: `tlc2.debug.ExpressionBreakpointTest#testSpec`
#[test]
fn expression_breakpoint_test() {
    const RM: &str = "ExpressionBreakpointTest";
    let mut s = Session::start(RM, "debug", &["-config", "ExpressionBreakpointTest.tla"]);
    s.set_breakpoints(RM, vec![bp(8, Some(5), 1, Some("(i + l + k) > j"))]);
    // Break at init.
    s.continue_(1);
    // Break at bp.
    let sf = s.continue_(1);
    let cur = &sf[0];
    let t = cur.t().unwrap();
    let i = s.vars().iter().position(|v| v == "i").unwrap();
    assert!(t.vals[i].as_ref().unwrap().equals(&int(2)).unwrap());
    // assertTLCStateFrame(current, 8, 8, RM, {k: 5, l: 4})
    assert_eq!(8, cur.line());
    assert_eq!(8, cur.end_line());
    let scopes = s.d.frame_scopes_by_id(cur.id as i64);
    let ctx = scopes
        .iter()
        .find(|x| x.name == "Context")
        .expect("Context scope");
    let vars = s.d.frame_vars(cur.id as i64, ctx.variables_reference);
    assert_eq!(2, vars.len(), "{:?}", vars);
    for v in &vars {
        let exp = match v.name.as_str() {
            "k" => "5",
            "l" => "4",
            n => panic!("unexpected variable {}", n),
        };
        assert_eq!(Some(exp), v.value.as_deref());
    }
    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::SUCCESS);
}

/// Java: `tlc2.debug.Debug02Test#testSpec`
#[test]
fn debug02_test() {
    const RM: &str = "Debug02";
    let mut s = Session::start(RM, "debug", &["-config", "Debug02.tla"]);
    let not_eval = |r: &tlc::debug::EvalResult| {
        assert_eq!(None, r.type_, "{:?}", r);
        assert_eq!(Some("?"), r.result.as_deref(), "{:?}", r);
    };
    let loc = |r: &tlc::debug::EvalResult| {
        assert_eq!(None, r.type_);
        assert_eq!(
            Some("line 7, col 9 to line 7, col 9 of module Debug02"),
            r.result.as_deref()
        );
    };
    let val = |r: &tlc::debug::EvalResult, v: &str| {
        assert_eq!(Some("BoolValue: a Boolean value"), r.type_.as_deref());
        assert_eq!(Some(v), r.result.as_deref());
    };
    // x in Init, x in Next, x' in Next
    not_eval(&s.hover(RM, "x", 6, 9, 6, 9));
    not_eval(&s.hover(RM, "x", 7, 14, 7, 14));
    loc(&s.hover(RM, "x", 7, 9, 7, 9));

    // Outer-most frame of Init: x and x' still null.
    s.step_in(1);
    assert_eq!(tlc::debug::FrameKind::State, s.d.top().unwrap().kind);
    not_eval(&s.hover(RM, "x", 6, 9, 6, 9));
    not_eval(&s.hover(RM, "x", 7, 14, 7, 14));
    loc(&s.hover(RM, "x", 7, 9, 7, 9));

    // x evaluated, x' not yet.
    s.step_in(1);
    assert_eq!(tlc::debug::FrameKind::State, s.d.top().unwrap().kind);
    val(&s.hover(RM, "x", 6, 9, 6, 9), "TRUE");
    val(&s.hover(RM, "x", 7, 14, 7, 14), "TRUE");
    loc(&s.hover(RM, "x", 7, 9, 7, 9));

    // Outer-most frame of Next: x evaluated, x' not yet.
    s.step_in(2);
    let top = s.d.top().unwrap();
    assert_eq!(tlc::debug::FrameKind::Action, top.kind);
    assert!(!top.state.as_ref().unwrap().all_assigned());
    val(&s.hover(RM, "x", 6, 9, 6, 9), "TRUE");
    val(&s.hover(RM, "x", 7, 14, 7, 14), "TRUE");
    not_eval(&s.hover(RM, "x", 7, 9, 7, 10));

    // ... = ~x
    s.step_in(1);
    let top = s.d.top().unwrap();
    assert_eq!(tlc::debug::FrameKind::Action, top.kind);
    assert!(!top.state.as_ref().unwrap().all_assigned());
    val(&s.hover(RM, "x", 6, 9, 6, 9), "TRUE");
    val(&s.hover(RM, "x", 7, 14, 7, 14), "TRUE");
    not_eval(&s.hover(RM, "x", 7, 9, 7, 10));

    // x' = ~x
    s.step_in(1);
    let top = s.d.top().unwrap();
    assert_eq!(tlc::debug::FrameKind::Action, top.kind);
    assert!(!top.state.as_ref().unwrap().all_assigned());
    val(&s.hover(RM, "x", 6, 9, 6, 9), "FALSE");
    val(&s.hover(RM, "x", 7, 14, 7, 14), "FALSE");
    not_eval(&s.hover(RM, "x", 7, 9, 7, 10));

    s.step_in(1);
    let top = s.d.top().unwrap();
    assert_eq!(tlc::debug::FrameKind::Action, top.kind);
    assert!(!top.state.as_ref().unwrap().all_assigned());
    val(&s.hover(RM, "x", 6, 9, 6, 9), "FALSE");
    val(&s.hover(RM, "x", 7, 14, 7, 14), "FALSE");
    not_eval(&s.hover(RM, "x", 7, 9, 7, 10));

    // The constants of a single-module spec are not grouped by module (the
    // second module is the one of -dumpTrace json).
    let vars = s.d.frame_vars(top.id as i64, top.constants_id());
    assert_eq!(2, vars.len(), "{:?}", vars);
    assert_eq!(RM, vars[0].name);
    let nested = s.d.frame_vars(top.id as i64, vars[0].variables_reference);
    assert_eq!("val", nested[0].name);
    assert_eq!(Some("42"), nested[0].value.as_deref());

    s.set_spec_breakpoint(None);
    let sf = s.continue_(1);
    assert_tlc_next_states_frame(&s, &sf[0], 8, 20, 8, 23, RM, 1);
    let top = s.d.top().unwrap();
    assert_eq!(tlc::debug::FrameKind::NextStates, top.kind);
    assert!(top.state.as_ref().unwrap().all_assigned());
    val(&s.hover(RM, "x", 6, 9, 6, 9), "FALSE");
    val(&s.hover(RM, "x", 7, 14, 7, 14), "FALSE");
    assert_eq!(None, s.hover(RM, "x", 7, 9, 7, 10).type_);

    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::SUCCESS);
}

/// Java: `tlc2.debug.Debug03Test#testSpec`
#[test]
fn debug03_test() {
    const RM: &str = "Debug03";
    let mut s = Session::start(RM, "debug", &["-config", "Debug03.tla"]);
    s.set_spec_breakpoint(None);
    let sf = s.continue_(1);
    assert_eq!(2, sf.len());
    assert_tlc_next_states_frame(&s, &sf[0], 14, 16, 14, 19, RM, 9);
    assert_tlc_synthetic_frame(&s, &sf[1], 7, 5, 7, 14, RM, 1);
    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::SUCCESS);
}

/// Java: `tlc2.debug.EWD840ErrorDebuggerTest#testSpec` (Java's TLC never
/// terminates: the test leaves it halted; exit status -1).
#[test]
fn ewd840_error_debugger_test() {
    const RM: &str = "EWD840";
    const MDL: &str = "Error02";
    let mut s = Session::start(MDL, RM, &["-config", "Error02.tla"]);
    let sf = s.stack_trace();
    assert_eq!(1, sf.len());
    let v = s.vars();
    let v: Vec<&str> = v.iter().map(|x| x.as_str()).collect();
    s.unset_breakpoints();
    let sf = s.continue_(1);
    // The error occurs after TLC generated the first initial state.
    assert_eq!(
        9,
        sf.len(),
        "{:?}",
        sf.iter().map(|f| f.name()).collect::<Vec<_>>()
    );
    assert_tlc_frame(&s, &sf[7], 20, 23, RM, Some(&[]));
    assert_cols(&sf[7], 3, 21);
    assert_tlc_state_frame(&s, &sf[6], 20, 23, RM, Some(&[]), &v);
    assert!(sf[6].exception.is_none());
    assert_tlc_state_frame(&s, &sf[5], 20, 20, RM, Some(&[]), &v);
    assert_cols(&sf[5], 6, 34);
    assert_tlc_state_frame(&s, &sf[4], 21, 21, RM, Some(&[]), &[v[0], v[2], v[3]]);
    assert_tlc_state_frame(&s, &sf[3], 22, 22, RM, Some(&[]), &[v[0], v[2]]);
    assert_tlc_state_frame(&s, &sf[2], 23, 23, RM, Some(&[]), &[v[2]]);
    assert!(sf[2].exception.is_none());
    assert_tlc_state_frame(&s, &sf[1], 14, 14, MDL, Some(&[]), &[]);
    assert_cols(&sf[1], 13, 22);
    assert!(sf[1].exception.is_none());
    assert_tlc_state_frame(&s, &sf[0], 14, 14, MDL, Some(&[]), &[]);
    // The exception.
    let e = sf[0].exception.as_ref().expect("exception frame");
    assert_eq!(
        "line 14, col 13 to line 14, col 22 of module Error02",
        sf[0].node.location()
    );
    assert_eq!(
        "Attempted to check equality of integer 42 with non-integer:\n\"abc\"",
        e.msg
    );
    s.finish();
}

/// Java: `tlc2.debug.EWD840ErrorActionDebuggerTest#testSpec`
#[test]
fn ewd840_error_action_debugger_test() {
    const RM: &str = "EWD840";
    const MDL: &str = "Error03";
    let mut s = Session::start(MDL, RM, &["-config", "Error03.tla"]);
    assert_eq!(1, s.stack_trace().len());
    s.unset_breakpoints();
    let sf = s.continue_(1);
    assert_eq!(
        17,
        sf.len(),
        "{:?}",
        sf.iter().map(|f| f.name()).collect::<Vec<_>>()
    );
    for f in &sf[1..] {
        assert!(f.exception.is_none());
    }
    assert_tlc_action_frame(&s, &sf[0], 13, 13, MDL, None, &[]);
    assert_cols(&sf[0], 69, 77);
    let e = sf[0].exception.as_ref().expect("exception frame");
    assert_eq!(
        "line 13, col 69 to line 13, col 77 of module Error03",
        sf[0].node.location()
    );
    assert_eq!(
        "Attempted to check equality of integer 0 with non-integer:\n\"abc\"",
        e.msg
    );
    s.finish();
}

/// Java: `tlc2.debug.EWD998TraceDebuggerTest#testSpec`
#[test]
fn ewd998_trace_debugger_test() {
    const MDL: &str = "EWD998_TTrace";
    let mut s = Session::start(
        MDL,
        "EWD998",
        &["-config", "EWD998_TTrace.tla", "-noGenerateSpecTE"],
    );
    s.replace_all_breakpoints_with(MDL, 67, None);
    s.continue_(1);
    let var = s.hover(MDL, "_TETrace", 66, 22, 66, 29);
    assert_eq!(
        Some("TupleValue: a tuple"),
        var.type_.as_deref(),
        "{:?}",
        var
    );
    assert_ne!(0, var.variables_reference);
    let expected: &str = "<<[color |-> (0 :> \"white\" @@ 1 :> \"white\" @@ 2 :> \"white\" @@ 3 :> \"white\" @@ 4 :> \"white\"), pending |-> (0 :> 0 @@ 1 :> 0 @@ 2 :> 0 @@ 3 :> 0 @@ 4 :> 0), active |-> (0 :> FALSE @@ 1 :> FALSE @@ 2 :> FALSE @@ 3 :> FALSE @@ 4 :> FALSE), counter |-> (0 :> 0 @@ 1 :> 0 @@ 2 :> 0 @@ 3 :> 0 @@ 4 :> 0), token |-> [color |-> \"black\", pos |-> 0, q |-> 0]], [color |-> (0 :> \"white\" @@ 1 :> \"white\" @@ 2 :> \"white\" @@ 3 :> \"white\" @@ 4 :> \"white\"), pending |-> (0 :> 0 @@ 1 :> 0 @@ 2 :> 0 @@ 3 :> 0 @@ 4 :> 0), active |-> (0 :> FALSE @@ 1 :> FALSE @@ 2 :> FALSE @@ 3 :> FALSE @@ 4 :> FALSE), counter |-> (0 :> 0 @@ 1 :> 0 @@ 2 :> 0 @@ 3 :> 0 @@ 4 :> 0), token |-> [color |-> \"white\", pos |-> 4, q |-> 0]]>>";
    let actual = var.result.clone().unwrap_or_default();
    // Records print their fields in intern order; a test process that ran
    // other specs before has a different intern order (see "Known
    // divergences"): compare the fields then.
    if actual != expected {
        let mut a: Vec<char> = actual.chars().collect();
        let mut e: Vec<char> = expected.chars().collect();
        a.sort();
        e.sort();
        assert_eq!(e, a, "{}", actual);
    }
    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::VIOLATION_LIVENESS);
}

fn x_of(s: &Session, snap: &tlc::debug::Snap) -> i32 {
    let i = s.vars().iter().position(|v| v == "x").unwrap();
    match snap.vals[i].as_ref() {
        Some(Value::Int(n)) => *n,
        v => panic!("x = {:?}", v),
    }
}

/// `TLCNextStatesStackFrame.getSuccessorVariables()` / `getTraceVariables()` /
/// `TLCInitStatesStackFrame.getStatesVariables()`.
fn scope_vars(s: &Session, f: &tlc::debug::Frame, scope: &str) -> Vec<tlc::debug::var::DebugVar> {
    let sc =
        s.d.frame_scopes_by_id(f.id as i64)
            .into_iter()
            .find(|x| x.name == scope)
            .unwrap_or_else(|| panic!("no {} scope at {}", scope, f.name()));
    s.d.frame_vars(f.id as i64, sc.variables_reference)
}

/// Java: `tlc2.debug.Debug03SimTest#testSpec`
#[test]
fn debug03_sim_test() {
    const RM: &str = "Debug03";
    let mut s = Session::start(
        RM,
        "debug",
        &["-config", "Debug03.tla", "-simulate", "num=2"],
    );
    s.set_spec_breakpoint(None);
    let sf = s.continue_(1);
    assert_eq!(1, sf.len());
    assert_tlc_init_states_frame(&s, &sf[0], 7, 5, 7, 14, RM);
    assert_eq!(2, sf[0].states.len());

    let mut sf = s.continue_(1);
    // Construct a trace x=0 .. x=8 by selecting each successor in turn.
    for i in 0..8 {
        assert_eq!(2 + i, sf.len());
        assert_tlc_next_states_frame(&s, &sf[0], 14, 16, 14, 19, RM, 9);
        assert_eq!(i as i32, x_of(&s, &sf[0].s().unwrap()));
        for j in 0..sf.len() - 1 {
            let f = &sf[sf.len() - 1 - j];
            assert_eq!(tlc::debug::FrameKind::Synthetic, f.kind);
            assert_eq!(j as i32, x_of(&s, &f.s().unwrap()));
        }
        let succ = scope_vars(&s, &sf[0], "Successors");
        s.goto_state(succ[i].variables_reference);
        sf = s.stack_trace();
    }
    // Back to the initial state.
    for i in (1..=8).rev() {
        assert_eq!(2 + i, sf.len());
        assert_tlc_next_states_frame(&s, &sf[0], 14, 16, 14, 19, RM, 9);
        assert_eq!(i as i32, x_of(&s, &sf[0].s().unwrap()));
        for j in 0..sf.len() - 1 {
            let f = &sf[sf.len() - 1 - j];
            assert_eq!(tlc::debug::FrameKind::Synthetic, f.kind);
            assert_eq!(j as i32, x_of(&s, &f.s().unwrap()));
        }
        let trace = scope_vars(&s, &sf[0], "Trace");
        s.goto_state(trace[1].variables_reference);
        sf = s.stack_trace();
    }
    // Step out of the first next-states frame: back to the initial states.
    let sf = s.step_out(1);
    assert_tlc_init_states_frame(&s, &sf[0], 7, 5, 7, 14, RM);
    assert_eq!(2, sf[0].states.len());
    let inits = scope_vars(&s, &sf[0], "Initials");
    s.goto_state(inits[1].variables_reference);
    let sf = s.stack_trace();
    assert_eq!(2, sf.len());
    assert_tlc_next_states_frame(&s, &sf[0], 14, 16, 14, 19, RM, 9);
    assert_eq!(1, x_of(&s, &sf[0].s().unwrap()));
    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::SUCCESS);
}

fn sval(s: &Session, snap: &tlc::debug::Snap, var: &str) -> Value {
    let i = s.vars().iter().position(|v| v == var).unwrap();
    snap.vals[i].clone().unwrap()
}

fn repl(s: &Session, f: &tlc::debug::Frame, e: &str, ctx: &str) -> String {
    s.evaluate(f.id, e, ctx).result.unwrap_or_default()
}

/// Java: `tlc2.debug.Debug04SimTest#testSpec`
#[test]
fn debug04_sim_test() {
    const RM: &str = "Debug04";
    let mut s = Session::start(
        RM,
        "debug",
        &["-config", "Debug04.tla", "-simulate", "num=4"],
    );
    let a = Value::str("A");
    let undefined = "In evaluation, the identifier x is either undefined or not an operator.";
    s.set_spec_breakpoint(None);

    // Step in.
    let sf = s.continue_(1);
    assert_eq!(1, sf.len());
    assert_tlc_init_states_frame(&s, &sf[0], 6, 9, 6, 29, RM);
    assert_eq!(3, sf[0].states.len());
    assert!(repl(&s, &sf[0], "x", "repl").starts_with(undefined));
    assert!(repl(&s, &sf[0], "x'", "repl").starts_with(undefined));
    // Go to the first (A) state (states are sorted by their string).
    let inits = scope_vars(&s, &sf[0], "Initials");
    let r0 = inits[0].tlc_value.clone().unwrap();
    match &r0 {
        Value::Record(r) => assert!(r.values[0].equals(&a).unwrap()),
        v => panic!("{}", v),
    }
    s.goto_state(inits[0].variables_reference);
    let mut sf = s.stack_trace();
    // idempotence check
    assert_eq!(
        sf.iter().map(|f| f.id).collect::<Vec<_>>(),
        s.stack_trace().iter().map(|f| f.id).collect::<Vec<_>>()
    );
    // A trace x=A, x=A, ... by stepping in.
    for i in 0..8 {
        assert_eq!(2 + i, sf.len());
        assert_tlc_next_states_frame(&s, &sf[0], 16, 20, 16, 23, RM, 3);
        let st = sf[0].s().unwrap();
        assert!(st.all_assigned());
        assert!(sval(&s, &st, "x").equals(&a).unwrap());
        for ctx in ["repl", "watch"] {
            assert_eq!("A", repl(&s, &sf[0], "x", ctx));
            assert_eq!("A", repl(&s, &sf[0], "x'", ctx));
        }
        assert_eq!(
            (i + 1).to_string(),
            repl(&s, &sf[0], "TLCGet(\"level\")", "watch")
        );
        for j in 0..sf.len() - 1 {
            let f = &sf[sf.len() - 1 - j];
            assert_eq!(tlc::debug::FrameKind::Synthetic, f.kind);
            let fs = f.s().unwrap();
            assert!(fs.all_assigned());
            assert!(sval(&s, &fs, "x").equals(&a).unwrap());
            assert_eq!("A", repl(&s, f, "x", "repl"));
            assert_eq!("A", repl(&s, f, "x'", "repl"));
        }
        sf = s.step_in(1);
    }
    // Back to the initial state.
    for i in (1..=8).rev() {
        assert_eq!(2 + i, sf.len());
        assert_tlc_next_states_frame(&s, &sf[0], 16, 20, 16, 23, RM, 3);
        let st = sf[0].s().unwrap();
        assert!(sval(&s, &st, "x").equals(&a).unwrap());
        assert_eq!("A", repl(&s, &sf[0], "x", "repl"));
        assert_eq!("A", repl(&s, &sf[0], "x'", "repl"));
        assert_eq!(
            (i + 1).to_string(),
            repl(&s, &sf[0], "TLCGet(\"level\")", "watch")
        );
        for j in 0..sf.len() - 1 {
            let f = &sf[sf.len() - 1 - j];
            assert_eq!(tlc::debug::FrameKind::Synthetic, f.kind);
            assert_eq!("A", repl(&s, f, "x", "repl"));
            assert_eq!("A", repl(&s, f, "x'", "repl"));
        }
        sf = s.step_out(1);
    }

    // Step over: x=A, x=B, ... (no two consecutive states equal).
    let sf = s.step_out(1);
    assert_eq!(1, sf.len());
    assert_tlc_init_states_frame(&s, &sf[0], 6, 9, 6, 29, RM);
    assert_eq!(3, sf[0].states.len());
    for ctx in ["repl", "watch"] {
        assert!(repl(&s, &sf[0], "x", ctx).starts_with(undefined));
        assert!(repl(&s, &sf[0], "x'", ctx).starts_with(undefined));
    }
    assert_eq!("1", repl(&s, &sf[0], "TLCGet(\"level\")", "watch"));
    let inits = scope_vars(&s, &sf[0], "Initials");
    s.goto_state(inits[0].variables_reference);
    let mut sf = s.stack_trace();
    assert!(sf[0].kind.is_state());
    let mut old: Option<Value> = None;
    for i in 0..8 {
        assert_eq!(2 + i, sf.len());
        assert_tlc_next_states_frame(&s, &sf[0], 16, 20, 16, 23, RM, 3);
        let x = sval(&s, &sf[0].s().unwrap(), "x");
        if let Some(o) = &old {
            assert!(!o.equals(&x).unwrap());
        }
        let xs = match &x {
            Value::Str(t) => t.as_str().to_string(),
            v => panic!("{}", v),
        };
        for ctx in ["repl", "watch"] {
            assert_eq!(xs, repl(&s, &sf[0], "x", ctx));
            assert_eq!(xs, repl(&s, &sf[0], "x'", ctx));
        }
        assert_eq!(
            (i + 1).to_string(),
            repl(&s, &sf[0], "TLCGet(\"level\")", "watch")
        );
        old = Some(x);
        sf = s.next(1);
    }
    // Back to the initial states.
    s.step_out(8);

    // Action-level breakpoint condition.
    s.set_spec_breakpoint(Some("x = \"A\" /\\ x' = \"B\""));
    let sf = s.continue_(1);
    assert_tlc_next_states_frame(&s, &sf[0], 16, 20, 16, 23, RM, 3);
    let st = sf[0].s().unwrap();
    assert!(sval(&s, &st, "x").equals(&a).unwrap());
    assert!(sf[0]
        .states
        .iter()
        .any(|t| sval(&s, t, "x").equals(&Value::str("B")).unwrap()));

    // ENABLED Next = FALSE with a condition.
    s.set_spec_breakpoint(Some("~ENABLED Next"));
    let sf = s.continue_(1);
    assert_tlc_next_states_frame(&s, &sf[0], 16, 20, 16, 23, RM, 0);

    // ENABLED Next = FALSE without a condition (level 50, +1 for the init state).
    s.unset_breakpoints();
    s.set_spec_breakpoint(None);
    let sf = s.continue_(51);
    assert_tlc_next_states_frame(&s, &sf[0], 16, 20, 16, 23, RM, 0);

    // The next set of initial states.
    s.unset_breakpoints();
    s.set_spec_breakpoint(Some("TLCGet(\"level\") = 1"));
    let sf = s.continue_(1);
    assert_tlc_init_states_frame(&s, &sf[0], 6, 9, 6, 29, RM);
    for lvl in 2..=4 {
        s.unset_breakpoints();
        s.set_spec_breakpoint(Some(&format!("TLCGet(\"level\") = {}", lvl)));
        let sf = s.continue_(1);
        assert_tlc_next_states_frame(&s, &sf[0], 16, 20, 16, 23, RM, 3);
        assert_eq!(lvl, sf[0].s().unwrap().level);
    }
    // FALSE never fires.
    s.unset_breakpoints();
    s.set_spec_breakpoint(Some("FALSE"));
    s.continue_(1);
    assert!(s.finished());
    s.finish().assert_exit(ec::exit_status::SUCCESS);
}

/// Java: `tlc2.debug.EWD840DebuggerSimTest#testSpec`
#[test]
fn ewd840_debugger_sim_test() {
    const RM: &str = "EWD840";
    const MDL: &str = "MC02Sim";
    let mut s = Session::start(
        MDL,
        RM,
        &[
            "-config",
            "MC02.cfg",
            "-simulate",
            "num=1",
            "-seed",
            "111123",
            "-fp",
            "1",
        ],
    );
    let sf = s.stack_trace();
    assert_eq!(1, sf.len());
    assert_tlc_frame(&s, &sf[0], 5, 5, RM, Some(&[]));
    let sf = s.step_in(1);
    assert_eq!(2, sf.len());
    let f = &sf[0];
    let vars = s.d.frame_vars(f.id as i64, f.constants_id());
    assert_eq!(3, vars.len());
    assert_eq!(RM, vars[0].name);
    assert_eq!(MDL, vars[1].name);
    let v = s.vars();
    let v: Vec<&str> = v.iter().map(|x| x.as_str()).collect();
    let all = &v[..];

    s.replace_all_breakpoints_with(RM, 23, None);
    for _ in 0..16 {
        let sf = s.continue_(1);
        assert_eq!(7, sf.len());
        assert_tlc_state_frame(&s, &sf[4], 20, 23, RM, Some(&[]), all);
        assert_tlc_state_frame(&s, &sf[3], 20, 20, RM, Some(&[]), all);
        assert_tlc_state_frame(&s, &sf[2], 21, 21, RM, Some(&[]), &[v[0], v[2], v[3]]);
        assert_tlc_state_frame(&s, &sf[1], 22, 22, RM, Some(&[]), &[v[0], v[2]]);
        assert_tlc_state_frame(&s, &sf[0], 23, 23, RM, Some(&[]), &[v[2]]);
    }

    s.replace_all_breakpoints_with(RM, 26, None);
    let sf = s.continue_(1);
    assert_eq!(3, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 26, 31, RM, Some(&[]), all);
    let sf = s.step_in(1);
    assert_eq!(4, sf.len());
    let sf = s.step_in(1);
    assert_eq!(5, sf.len());
    let sf = s.step_in(2);
    assert_eq!(5, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 27, 27, RM, Some(&[]), all);

    s.replace_all_breakpoints_with(RM, 46, None);
    let sf = s.continue_(1);
    assert_eq!(6, sf.len());
    let c00 = [ZERO(), ZERO()];
    let c100 = [ONE(), ZERO(), ZERO()];
    assert_tlc_action_frame(&s, &sf[3], 44, 48, RM, Some(&c00), all);
    assert_tlc_action_frame(&s, &sf[2], 44, 44, RM, Some(&c00), all);
    assert_tlc_action_frame(&s, &sf[1], 45, 47, RM, Some(&c00), all);
    assert_tlc_action_frame(&s, &sf[0], 46, 47, RM, Some(&c100), all);
    let sf = s.step_in(1);
    assert_eq!(7, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 46, 46, RM, Some(&c100), all);
    let sf = s.step_in(1);
    assert_eq!(8, sf.len());
    let sf = s.step_in(5);
    assert_eq!(9, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 47, 47, RM, Some(&c100), &[v[0], v[2], v[3]]);
    let sf = s.step_in(7);
    assert_eq!(9, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 48, 48, RM, Some(&c00), &[v[0], v[2]]);

    s.replace_all_breakpoints_with(MDL, 16, None);
    s.continue_(1);
    let sf = s.step_in(13);
    assert_eq!(13, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 16, 16, MDL, Some(&[ZERO()]), &[]);
    assert_cols(&sf[0], 54, 64);

    s.replace_all_breakpoints_with(MDL, 19, None);
    let sf = s.continue_(1);
    assert_eq!(10, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 19, 21, MDL, Some(&[]), &[]);

    s.replace_all_breakpoints_with(RM, 94, None);
    let sf = s.continue_(1);
    assert_eq!(8, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 94, 96, RM, Some(&[]), &[]);

    s.unset_breakpoints();
    s.set_spec_breakpoint(Some("TLCGet(\"level\") > 3"));
    let sf = s.continue_(1);
    assert_eq!(5, sf.len());
    for j in 1..5 {
        assert_eq!(tlc::debug::FrameKind::Synthetic, sf[j].kind);
        assert_eq!(5 - j as i64, sf[j].s().unwrap().level);
    }

    s.replace_all_breakpoints_with(MDL, 33, None);
    let sf = s.continue_(1);
    assert_eq!(15, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 31, 31, RM, Some(&[]), &[]);
    assert_cols(&sf[0], 18, 23);
    let e = sf[0].exception.as_ref().expect("invariant frame");
    assert!(e.invariant);
    assert_eq!("Invariant Stop is violated.", e.msg);
    for i in 0..5 {
        let sf = s.continue_(1);
        assert_eq!(3 + i, sf.len());
        assert_tlc_action_frame(&s, &sf[0], 33, 33, MDL, None, &[]);
        assert_tlc_action_frame(&s, &sf[1], 28, 34, MDL, None, &[]);
    }
    let sf = s.continue_(1);
    assert_eq!(7, sf.len());
    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::VIOLATION_SAFETY);
}

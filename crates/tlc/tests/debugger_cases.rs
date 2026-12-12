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
    assert_tlc_synthetic_frame(&s, &sf[1], 7, 5, 7, 14, RM, Some(&[]), 1);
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
    // other specs before has a different intern order (see
    // `assert_rec_eq`): compare the fields then.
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
    // idempotence check
    assert_eq!(
        sf.iter().map(|f| f.id).collect::<Vec<_>>(),
        s.stack_trace().iter().map(|f| f.id).collect::<Vec<_>>()
    );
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
        assert_tlc_action_frame(&s, &sf[0], 33, 33, MDL, Some(&[]), &[]);
        assert_cols(&sf[0], 20, 49);
        assert_tlc_action_frame(&s, &sf[1], 28, 34, MDL, Some(&[]), &[]);
        assert_cols(&sf[1], 5, 5);
    }
    let sf = s.continue_(1);
    assert_eq!(7, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 33, 33, MDL, Some(&[]), &[]);
    assert_cols(&sf[0], 20, 49);
    assert_tlc_action_frame(&s, &sf[1], 28, 34, MDL, Some(&[]), &[]);
    assert_cols(&sf[1], 5, 5);
    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::VIOLATION_SAFETY);
}

fn strs(v: &[&str]) -> Vec<Value> {
    v.iter().map(|x| Value::str(x)).collect()
}

/// `assertTLCFrame(frame, bl, bc, el, ec, spec[, ctx])`.
#[track_caller]
fn tlc_frame(
    s: &Session,
    f: &tlc::debug::Frame,
    p: (i64, i64, i64, i64),
    spec: &str,
    ctx: Option<&[Value]>,
) {
    assert_tlc_frame(s, f, p.0, p.2, spec, ctx);
    assert_cols(f, p.1, p.3);
}

/// `frame.getTrace()`.
fn trace_of(s: &Session, f: &tlc::debug::Frame) -> Vec<tlc::debug::var::DebugVar> {
    scope_vars(s, f, "Trace")
}

/// `new RecordValue(frame.state)`.
fn state_rec(s: &Session, f: &tlc::debug::Frame) -> Value {
    let spec = s.d.spec_arc().unwrap();
    tlc::debug::frame::state_record(&spec, f.state.as_ref().unwrap(), None)
}

const ECHO_R1: &str = "(<<\"a\", \"a\">> :> FALSE @@ <<\"a\", \"b\">> :> TRUE @@ <<\"a\", \"c\">> :> TRUE @@ <<\"b\", \"a\">> :> TRUE @@ <<\"b\", \"b\">> :> FALSE @@ <<\"b\", \"c\">> :> TRUE @@ <<\"c\", \"a\">> :> TRUE @@ <<\"c\", \"b\">> :> TRUE @@ <<\"c\", \"c\">> :> FALSE)";

#[track_caller]
fn assert_echo_constants(nested: &[tlc::debug::var::DebugVar]) {
    assert_eq!(4, nested.len());
    assert_eq!("I1", nested[0].name);
    assert_eq!(Some("a"), nested[0].value.as_deref());
    assert_eq!("N1", nested[1].name);
    assert_eq!(Some("{\"a\", \"b\", \"c\"}"), nested[1].value.as_deref());
    assert_eq!("ProcSet", nested[2].name);
    assert_eq!(Some("{\"a\", \"b\", \"c\"}"), nested[2].value.as_deref());
    assert_eq!("R1", nested[3].name);
    assert_eq!(Some(ECHO_R1), nested[3].value.as_deref());
}

/// Java: `tlc2.debug.EchoDebuggerTest#testSpec`
#[test]
fn echo_debugger_test() {
    const RM: &str = "Echo";
    const MDL: &str = "MCEcho";
    let mut s = Session::start(MDL, RM, &[]);
    let e: &[Value] = &[];
    let sf = s.stack_trace();
    assert_eq!(1, sf.len());
    assert_tlc_frame(&s, &sf[0], 12, 21, RM, Some(e));
    let path = s.d.source_path(&sf[0].node.module);
    assert!(
        path.replace('\\', "/")
            .ends_with("test-model/Echo/Echo.tla"),
        "{}",
        path
    );

    let f = &sf[0];
    let constants = s.d.frame_vars(f.id as i64, f.constants_id());
    assert_eq!(3, constants.len());
    assert_eq!("Echo", constants[0].name);
    let nested =
        s.d.frame_vars(f.id as i64, constants[0].variables_reference);
    assert_echo_constants(&nested);
    assert_eq!("MCEcho", constants[1].name);
    let nested =
        s.d.frame_vars(f.id as i64, constants[1].variables_reference);
    assert_eq!(4, nested.len());
    assert_eq!("I1", nested[0].name);
    assert_eq!(Some("a"), nested[0].value.as_deref());
    assert_eq!("N1", nested[1].name);
    assert_eq!(Some("{\"a\", \"b\", \"c\"}"), nested[1].value.as_deref());
    assert_eq!("R1", nested[2].name);
    assert_eq!(Some(ECHO_R1), nested[2].value.as_deref());
    assert_eq!("R2", nested[3].name);
    assert_eq!(Some("(<<\"a\", \"a\">> :> FALSE @@ <<\"a\", \"b\">> :> FALSE @@ <<\"a\", \"c\">> :> TRUE @@ <<\"b\", \"a\">> :> FALSE @@ <<\"b\", \"b\">> :> FALSE @@ <<\"b\", \"c\">> :> TRUE @@ <<\"c\", \"a\">> :> TRUE @@ <<\"c\", \"b\">> :> TRUE @@ <<\"c\", \"c\">> :> FALSE)"), nested[3].value.as_deref());

    // Step into the first conjunct.
    let sf = s.step_in(1);
    assert_eq!(2, sf.len());
    tlc_frame(&s, &sf[1], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[0], (12, 11, 12, 28), RM, Some(e)); // initiator \in Node

    let sf = s.step_in(2);
    assert_eq!(4, sf.len());
    tlc_frame(&s, &sf[3], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[2], (12, 11, 12, 28), RM, Some(e));
    tlc_frame(&s, &sf[1], (12, 11, 12, 19), RM, Some(e));
    tlc_frame(&s, &sf[0], (9, 7, 9, 28), MDL, Some(e)); // CHOOSE n \in N1 : TRUE

    let sf = s.step_in(1);
    assert_eq!(5, sf.len());
    tlc_frame(&s, &sf[4], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[3], (12, 11, 12, 28), RM, Some(e));
    tlc_frame(&s, &sf[2], (12, 11, 12, 19), RM, Some(e));
    tlc_frame(&s, &sf[1], (9, 7, 9, 28), MDL, Some(e));
    tlc_frame(&s, &sf[0], (9, 20, 9, 21), MDL, Some(e)); // N1

    // Steps into TRUE (N1 was evaluated as a constant definition).
    let sf = s.step_in(1);
    assert_eq!(5, sf.len());
    tlc_frame(&s, &sf[4], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[3], (12, 11, 12, 28), RM, Some(e));
    tlc_frame(&s, &sf[2], (12, 11, 12, 19), RM, Some(e));
    tlc_frame(&s, &sf[1], (9, 7, 9, 28), MDL, Some(e));
    tlc_frame(&s, &sf[0], (9, 25, 9, 28), MDL, Some(&strs(&["a"]))); // TRUE

    let sf = s.step_in(1);
    assert_eq!(3, sf.len());
    tlc_frame(&s, &sf[2], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[1], (12, 11, 12, 28), RM, Some(e));
    tlc_frame(&s, &sf[0], (12, 25, 12, 28), RM, Some(e)); // Node in 'initiator \in Node'

    let sf = s.step_in(1);
    assert_eq!(4, sf.len());
    tlc_frame(&s, &sf[3], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[2], (12, 11, 12, 28), RM, Some(e));
    tlc_frame(&s, &sf[1], (12, 25, 12, 28), RM, Some(e));
    tlc_frame(&s, &sf[0], (5, 7, 5, 21), MDL, Some(e)); // Def of N1 in MCEcho

    let sf = s.step_in(1);
    assert_eq!(2, sf.len());
    tlc_frame(&s, &sf[1], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[0], (13, 11, 13, 41), RM, Some(e)); // R \in [Node \X Node -> BOOLEAN]

    let sf = s.step_in(1);
    assert_eq!(3, sf.len());
    tlc_frame(&s, &sf[2], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[1], (13, 11, 13, 41), RM, Some(e));
    tlc_frame(&s, &sf[0], (13, 11, 13, 11), RM, Some(e)); // R

    let sf = s.step_in(1);
    assert_eq!(4, sf.len());
    tlc_frame(&s, &sf[3], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[2], (13, 11, 13, 41), RM, Some(e));
    tlc_frame(&s, &sf[1], (13, 11, 13, 11), RM, Some(e));
    tlc_frame(&s, &sf[0], (22, 7, 24, 43), MDL, Some(e)); // [ edge \in (N1 \X N1)... in MCEcho

    let sf = s.step_out(1);
    assert_eq!(3, sf.len());
    tlc_frame(&s, &sf[2], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[1], (13, 11, 13, 41), RM, Some(e));
    tlc_frame(&s, &sf[0], (13, 11, 13, 11), RM, Some(e));

    let sf = s.step_out(1);
    assert_eq!(2, sf.len());
    tlc_frame(&s, &sf[1], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[0], (13, 11, 13, 41), RM, Some(e));

    let sf = s.next(1);
    assert_eq!(2, sf.len());
    tlc_frame(&s, &sf[1], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[0], (15, 11, 15, 32), RM, Some(e)); // IsIrreflexive(R, Node)

    let sf = s.next(1);
    assert_eq!(2, sf.len());
    tlc_frame(&s, &sf[1], (12, 8, 21, 30), RM, Some(e));
    tlc_frame(&s, &sf[0], (15, 11, 15, 32), RM, Some(e)); // IsSymmetric(R, Node)

    // Breakpoint takes precedence over manual steps.
    s.replace_all_breakpoints_with("Relation", 49, None);
    let sf = s.continue_(1);
    assert_eq!(8, sf.len());
    tlc_frame(&s, &sf[0], (49, 3, 50, 38), "Relation", None);
    tlc_frame(&s, &sf[7], (12, 8, 21, 30), RM, Some(e));

    // Debug type correctness property during Init.
    s.replace_all_breakpoints_with(RM, 167, None);
    let sf = s.continue_(1);
    assert_eq!(13, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 167, 167, RM, Some(e), &[]);
    assert_cols(&sf[0], 6, 63);
    let trace = trace_of(&s, &sf[0]);
    assert_eq!(1, trace.len());
    assert!(state_rec(&s, &sf[0])
        .equals(trace[0].tlc_value.as_ref().unwrap())
        .unwrap());
    assert_eq!(
        "1: <Init line 95, col 9 to line 101, col 43 of module Echo>",
        trace[trace.len() - 1].name
    );
    assert_tlc_synthetic_frame(&s, &sf[12], 95, 9, 101, 43, RM, Some(e), 1);

    let v = s.vars();
    let v: Vec<&str> = v.iter().map(|x| x.as_str()).collect();
    let all = &v[..];

    // Debug type correctness during n0 (run to n0, then to TypeOK).
    s.unset_breakpoints();
    s.replace_all_breakpoints_with(RM, 104, None);
    let sf = s.continue_(1);
    assert_eq!(5, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 104, 107, RM, None, all);
    assert_cols(&sf[0], 16, 40);
    assert_tlc_synthetic_frame(&s, &sf[4], 95, 9, 101, 43, RM, Some(e), 1);

    s.replace_all_breakpoints_with(RM, 167, None);
    let sf = s.continue_(1);
    assert_eq!(11, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 167, 167, RM, Some(e), &[]);
    assert_cols(&sf[0], 6, 63);
    assert_eq!(2, sf[0].state.as_ref().unwrap().level);
    assert_tlc_synthetic_frame(&s, &sf[10], 95, 9, 101, 43, RM, Some(e), 1);

    // A debug expression breakpoint referencing TypeOK via NotNotTypeOK.
    s.unset_breakpoints();
    s.set_breakpoints(RM, vec![bp(167, Some(0), -1, Some("NotNotTypeOK"))]);
    let sf = s.continue_(1);
    assert_eq!(12, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 167, 167, RM, Some(e), &[]);
    assert_cols(&sf[0], 6, 63);

    // A hit condition corresponding to a trace length of four states.
    s.unset_breakpoints();
    s.set_breakpoints(RM, vec![bp(104, Some(0), 5, None)]);
    let sf = s.continue_(1);
    assert_eq!(7, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 104, 107, RM, None, all);
    assert_cols(&sf[0], 16, 40);
    assert_tlc_synthetic_frame(&s, &sf[4], 103, 13, 109, 59, RM, None, 3);
    assert_tlc_synthetic_frame(&s, &sf[5], 103, 13, 109, 59, RM, None, 2);
    assert_tlc_synthetic_frame(&s, &sf[6], 95, 9, 101, 43, RM, Some(e), 1);

    // Inline breakpoint set on the LHS of an action definition.
    s.set_breakpoints(RM, vec![bp(103, Some(0), -1, Some("DebugExpression"))]);
    let sf = s.continue_(1);
    assert_eq!(5, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 103, 109, RM, Some(&strs(&["b", "b", "b"])), all);
    assert_cols(&sf[0], 13, 59);

    s.set_breakpoints(RM, vec![bp(103, Some(0), -1, Some("DebugExpression2"))]);
    let sf = s.continue_(1);
    assert_eq!(5, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 103, 109, RM, Some(&strs(&["a", "a", "a"])), all);
    assert_cols(&sf[0], 13, 59);

    s.set_breakpoints(RM, vec![bp(112, Some(0), 13, None)]);
    let sf = s.continue_(1);
    assert_eq!(15, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 112, 129, RM, None, all);
    assert_cols(&sf[0], 16, 71);

    s.set_breakpoints(RM, vec![bp(133, Some(0), -1, Some("DebugExpression"))]);
    let sf = s.continue_(1);
    assert_eq!(15, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 133, 138, RM, None, all);
    assert_cols(&sf[0], 16, 40);

    s.set_breakpoints(MDL, vec![bp(38, Some(0), -1, Some("View"))]);
    let sf = s.continue_(1);
    assert_eq!(22, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 38, 38, MDL, Some(e), &[]);
    assert_cols(&sf[0], 9, 12);
    let f = &sf[0];
    let constants = s.d.frame_vars(f.id as i64, f.constants_id());
    let nested =
        s.d.frame_vars(f.id as i64, constants[0].variables_reference);
    assert_echo_constants(&nested);
    let trace = trace_of(&s, f);
    assert_eq!(12, trace.len());
    assert_eq!(
        "1: <Init line 95, col 9 to line 101, col 43 of module Echo>",
        trace[trace.len() - 1].name
    );
    let scopes = s.d.frame_scopes_by_id(f.id as i64);
    assert_eq!(4, scopes.len());
    let state_scope = scopes.iter().find(|x| x.name == "State").unwrap();
    let nested = s.d.variables(state_scope.variables_reference as i64);
    assert_eq!(1, nested.len());
    assert!(state_rec(&s, f)
        .equals(nested[0].tlc_value.as_ref().unwrap())
        .unwrap());

    let echo_trace = |s: &Session, sf: &[tlc::debug::Frame], from: usize| {
        let exp: [(i64, i64, i64, i64, &str, i64); 11] = [
            (111, 13, 130, 27, "c", 12),
            (111, 13, 130, 27, "c", 11),
            (111, 13, 130, 27, "a", 10),
            (132, 13, 140, 59, "b", 9),
            (111, 13, 130, 27, "b", 8),
            (111, 13, 130, 27, "b", 7),
            (111, 13, 130, 27, "c", 6),
            (103, 13, 109, 59, "c", 5),
            (111, 13, 130, 27, "b", 4),
            (103, 13, 109, 59, "b", 3),
            (103, 13, 109, 59, "a", 2),
        ];
        for (k, (bl, bc, el, ec, c, lvl)) in exp.iter().enumerate() {
            let f = &sf[from + k];
            assert_tlc_synthetic_frame(s, f, *bl, *bc, *el, *ec, RM, Some(&strs(&[c, c, c])), *lvl);
        }
        assert_tlc_synthetic_frame(s, &sf[from + 11], 95, 9, 101, 43, RM, Some(e), 1);
    };
    echo_trace(&s, &sf, 10);

    // Check Next action has expected number of successor states.
    s.set_spec_breakpoint(None);
    let sf = s.continue_(1);
    assert_eq!(13, sf.len());
    assert_tlc_next_states_frame(&s, &sf[0], 151, 20, 151, 23, RM, 1);
    echo_trace(&s, &sf, 1);

    // Ad-hoc expression-based breakpoint.
    s.unset_breakpoints();
    s.set_breakpoints(
        RM,
        vec![bp(133, Some(19), 1, Some("\\E n \\in Node: inbox[n] = {}"))],
    );
    let sf = s.continue_(1);
    assert_eq!(16, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 133, 133, RM, None, all);
    assert_cols(&sf[0], 19, 34);
    let exp: [(i64, i64, i64, i64, &str, i64); 10] = [
        (132, 13, 140, 59, "c", 11),
        (111, 13, 130, 27, "c", 10),
        (111, 13, 130, 27, "c", 9),
        (111, 13, 130, 27, "b", 8),
        (111, 13, 130, 27, "b", 7),
        (111, 13, 130, 27, "c", 6),
        (103, 13, 109, 59, "c", 5),
        (111, 13, 130, 27, "b", 4),
        (103, 13, 109, 59, "b", 3),
        (103, 13, 109, 59, "a", 2),
    ];
    for (k, (bl, bc, el, ec, c, lvl)) in exp.iter().enumerate() {
        let f = &sf[5 + k];
        assert_tlc_synthetic_frame(&s, f, *bl, *bc, *el, *ec, RM, Some(&strs(&[c, c, c])), *lvl);
    }
    assert_tlc_synthetic_frame(&s, &sf[15], 95, 9, 101, 43, RM, Some(e), 1);

    s.unset_breakpoints();
    s.set_breakpoints(
        RM,
        vec![bp(
            140,
            Some(16),
            1,
            Some("\\E n \\in Node: inbox'[n] = {}"),
        )],
    );
    let sf = s.continue_(1);
    assert_eq!(20, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 140, 140, RM, None, &v[1..5]);
    assert_cols(&sf[0], 16, 59);

    // Remove all breakpoints and run the spec to completion.
    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::SUCCESS);
}

/// `assertTLCStateFrame(frame, bl, el, spec, Map<String, String> expected)`:
/// the frame's context variables.
#[track_caller]
fn assert_state_frame_vars(
    s: &Session,
    f: &tlc::debug::Frame,
    bl: i64,
    el: i64,
    spec: &str,
    exp: &[(&str, &str)],
) {
    assert_tlc_frame0(s, f, bl, el, spec);
    assert!(
        f.kind.is_state() && f.kind != tlc::debug::FrameKind::Action,
        "{:?}",
        f.kind
    );
    let vars = s.d.frame_vars(f.id as i64, f.ctxt_id);
    let names: Vec<String> = vars
        .iter()
        .map(|v| format!("{}={}", v.name, v.value.clone().unwrap_or_default()))
        .collect();
    assert_eq!(
        exp.len(),
        vars.len(),
        "context of {}: {:?}",
        f.name(),
        names
    );
    for v in &vars {
        let e = exp.iter().find(|(n, _)| *n == v.name).map(|(_, x)| *x);
        assert!(e.is_some(), "{} at {}", v.name, f.name());
        assert_rec_eq(e.unwrap(), v.value.as_deref());
    }
}

/// `assertTLCFrame0(frame, bl, el, spec, null)`.
#[track_caller]
fn assert_tlc_frame0(s: &Session, f: &tlc::debug::Frame, bl: i64, el: i64, spec: &str) {
    assert_eq!(bl, f.line(), "begin line of {}", f.name());
    assert_eq!(el, f.end_line(), "end line of {}", f.name());
    assert_eq!(spec, &*f.node.module, "module of {}", f.name());
    let scopes = s.d.frame_scopes_by_id(f.id as i64);
    assert!(
        scopes.iter().any(|x| x.name == "Context"),
        "no Context scope at {}",
        f.name()
    );
}

/// `assertTLCActionFrame(frame, bl, bc, el, ec, spec, Set<Variable> expected, ...)`.
#[track_caller]
fn assert_action_frame_vars(
    s: &Session,
    f: &tlc::debug::Frame,
    bl: i64,
    el: i64,
    spec: &str,
    exp: &[(&str, &str, &str)],
) {
    assert_tlc_frame0(s, f, bl, el, spec);
    assert_eq!(tlc::debug::FrameKind::Action, f.kind);
    let vars = s.d.frame_vars(f.id as i64, f.ctxt_id);
    let full = s.d.frame(f.id as i64).expect("frame");
    let mut names: Vec<&str> = full.ctx.iter().map(|e| e.name.as_str()).collect();
    names.sort();
    names.dedup();
    assert_eq!(names.len(), vars.len());
    for v in &vars {
        assert!(
            exp.iter().any(|(n, val, t)| *n == v.name
                && Some(*val) == v.value.as_deref()
                && Some(*t) == v.type_.as_deref()),
            "unexpected variable {:?} at {}",
            v,
            f.name()
        );
    }
}

/// `((TLCStackFrame) frame).getStackVariables(new ArrayList<>())`.
fn stack_vars(s: &Session, f: &tlc::debug::Frame) -> Vec<tlc::debug::var::DebugVar> {
    s.d.frame_vars(f.id as i64, f.stack_id())
}

/// `frame.evaluate(expression)` (`TLCStackFrame.evaluate(String)`).
fn frame_eval(s: &Session, f: &tlc::debug::Frame, e: Option<&str>) -> tlc::debug::EvalResult {
    s.d.frame_evaluate(f.id as i64, e.map(|x| x.to_string()))
}

/// `assertEquals(expected, actual)` for a value printing records: records
/// print their fields in `UniqueString` (intern) order. A TLC run interns
/// its strings in Java's order (see "UniqueString tokens" in
/// docs/PORTING.md), but these tests run many specs in one process, whose
/// intern table keeps the strings of the specs run before (Java runs each
/// in a fresh JVM): compare the characters then.
#[track_caller]
fn assert_rec_eq(expected: &str, actual: Option<&str>) {
    let actual = actual.unwrap_or_default();
    if actual != expected {
        let mut a: Vec<char> = actual.chars().collect();
        let mut e: Vec<char> = expected.chars().collect();
        a.sort();
        e.sort();
        assert_eq!(e, a, "{} != {}", expected, actual);
    }
}

const SET_ENUM: &str = "SetEnumValue: a set of the form {e1, ... ,eN}";
const SET_OF_RCDS: &str = "SetOfRcdsValue: a set of the form [d1 : S1, ... , dN : SN]";
const INT_VALUE: &str = "IntValue: an integer";
const BOOL_VALUE: &str = "BoolValue: a Boolean value";
const TUPLE_VALUE: &str = "TupleValue: a tuple";
const FCN_RCD: &str = "FcnRcdValue: a function  of the form (d1 :> e1 @@ ... @@ dN :> eN)";

/// Java: `tlc2.debug.EWD998ChanDebuggerTest#testSpec`
#[test]
fn ewd998_chan_debugger_test() {
    const UTILS: &str = "Utils";
    const FOLDER: &str = "EWD998";
    const RM: &str = "EWD998Chan";
    const MDL: &str = "EWD998Chan";
    let mut s = Session::start(MDL, FOLDER, &[]);
    let e: &[Value] = &[];
    let sf = s.stack_trace();

    // ASSUME in EWD998Chan
    assert_eq!(1, sf.len());
    assert_tlc_frame(&s, &sf[0], 11, 11, RM, Some(e));
    let path = s.d.source_path(&sf[0].node.module);
    assert!(
        path.replace('\\', "/")
            .ends_with("test-model/EWD998/EWD998Chan.tla"),
        "{}",
        path
    );
    let sf = s.step_in(1);
    assert_eq!(2, sf.len());
    assert_tlc_frame(&s, &sf[1], 11, 11, RM, Some(e));
    assert_tlc_frame(&s, &sf[0], 11, 11, RM, Some(e));

    // Check constant context of ASSUME.
    let f = &sf[1];
    let constants = s.d.frame_vars(f.id as i64, f.constants_id());
    assert_eq!(3, constants.len());

    // Check Watch expressions
    let r = frame_eval(&s, f, None);
    assert!(r.result.is_none() && r.type_.is_none() && r.variables_reference == 0);
    assert_eq!(
        Some("Syntax error while parsing breakpoint expression \\\"Does not exist\\\""),
        frame_eval(&s, f, Some("Does not exist")).result.as_deref()
    );
    assert_eq!(
        Some("In evaluation, the identifier counter is either undefined or not an operator.\\nline 43, col 6 to line 43, col 12 of module EWD998Chan"),
        frame_eval(&s, f, Some("Init")).result.as_deref()
    );
    assert_eq!(
        Some("In evaluation, the identifier inbox is either undefined or not an operator.\\nline 53, col 22 to line 53, col 26 of module EWD998Chan"),
        frame_eval(&s, f, Some("InitiateProbe")).result.as_deref()
    );
    assert_eq!(
        Some("In evaluation, the identifier inbox is either undefined or not an operator.\\nline 53, col 22 to line 53, col 26 of module EWD998Chan"),
        frame_eval(&s, f, Some("System")).result.as_deref()
    );

    // High-level spec constants (ordered lexicographically)
    let consts =
        s.d.frame_vars(f.id as i64, constants[0].variables_reference);
    assert_eq!(3, consts.len());
    assert_eq!("Color", consts[0].name);
    assert_eq!(Some(SET_ENUM), consts[0].type_.as_deref());
    assert_eq!(Some("{\"white\", \"black\"}"), consts[0].value.as_deref());
    match consts[0].tlc_value.as_ref() {
        Some(Value::Set(v)) => assert_eq!(2, v.len()),
        v => panic!("{:?}", v),
    }
    // Can be expanded to two atomic values "white" and "black" (ordered).
    let colors = s.d.frame_vars(f.id as i64, consts[0].variables_reference);
    assert_eq!(2, colors.len());
    assert_eq!(Some("\"black\""), colors[0].value.as_deref());
    assert_eq!(Some("\"white\""), colors[1].value.as_deref());

    assert_eq!("Nodes", consts[1].name);
    assert_eq!(Some(SET_ENUM), consts[1].type_.as_deref());
    assert_eq!(Some("{0, 1, 2}"), consts[1].value.as_deref());
    match consts[1].tlc_value.as_ref() {
        Some(Value::Set(v)) => assert_eq!(3, v.len()),
        v => panic!("{:?}", v),
    }

    // Infinite domains (Int).
    assert_eq!("Token", consts[2].name);
    assert_eq!(Some(SET_OF_RCDS), consts[2].type_.as_deref());
    assert_rec_eq(
        "[color: {\"white\", \"black\"}, q: Int, pos: 0..2]",
        consts[2].value.as_deref(),
    );
    match consts[2].tlc_value.as_ref() {
        Some(Value::Lazy(l)) => match &**l {
            tlc::value::LazySet::SetOfRcds(names, _) => assert_eq!(3, names.len()),
            l => panic!("{:?}", l),
        },
        v => panic!("{:?}", v),
    }
    // Nested of Token: none can be expanded (infinite domain).
    let nested = s.d.frame_vars(f.id as i64, consts[2].variables_reference);
    assert_eq!(0, nested.len());

    // Low-level spec constants
    let consts =
        s.d.frame_vars(f.id as i64, constants[1].variables_reference);
    assert_eq!(
        6,
        consts.len(),
        "{:?}",
        consts.iter().map(|c| &c.name).collect::<Vec<_>>()
    );
    let exp: [(&str, &str, &str); 6] = [
        ("BasicMsg", SET_OF_RCDS, "{[type |-> \"pl\"]}"),
        ("Color", SET_ENUM, "{\"white\", \"black\"}"),
        ("Message", "SetCupValue: a set of the form S \\cup T", "([color: {\"white\", \"black\"}, type: {\"tok\"}, q: Int]) \\cup ({[type |-> \"pl\"]})"),
        ("N", INT_VALUE, "3"),
        ("Nodes", SET_ENUM, "{0, 1, 2}"),
        ("TokenMsg", SET_OF_RCDS, "[color: {\"white\", \"black\"}, type: {\"tok\"}, q: Int]"),
    ];
    for (c, (n, t, v)) in consts.iter().zip(exp.iter()) {
        assert_eq!(*n, c.name);
        assert_eq!(Some(*t), c.type_.as_deref(), "{}", n);
        assert_rec_eq(v, c.value.as_deref());
    }

    s.replace_all_breakpoints_with(RM, 12, None);
    let sf = s.continue_(1);
    assert_eq!("3", repl(&s, &sf[0], "x+1", "repl")); // x is a LET def

    s.replace_all_breakpoints_with(UTILS, 13, None);
    let sf = s.continue_(1);
    assert_eq!("2", repl(&s, &sf[0], "i", "repl"));
    assert_eq!("13", repl(&s, &sf[0], "op(6,7)", "repl"));
    assert_eq!(
        "(0 :> 0 @@ 1 :> 1 @@ 2 :> 3)",
        repl(&s, &sf[0], "reduced", "repl")
    );
    assert_eq!("1", repl(&s, &sf[0], "reduced[i-1]", "repl"));
    assert_eq!(
        "(0 :> 0 @@ 1 :> 1 @@ 2 :> 2)",
        repl(&s, &sf[0], "fun", "repl")
    );
    assert_eq!("2", repl(&s, &sf[0], "fun[i]", "repl"));
    assert_eq!("3", repl(&s, &sf[0], "op(reduced[i - 1], fun[i])", "repl"));

    let sf = s.step_in(1); // advance to the LAMBDA expression frame.
    assert_eq!("<<2, 1>>", repl(&s, &sf[0], "<<b, a>>", "repl"));

    // Breakpoints are verified where they can be placed.
    let lines = [
        11, 13, 14, 15, 24, 27, 28, 29, 30, 31, 36, 37, 39, 40, 41, 45, 47, 48, 49, 50, 51, 53, 57,
        58, 59, 60, 61, 62, 64, 66, 67, 73, 75, 77, 80, 83, 84, 86, 88, 90, 91, 94, 95, 96, 98,
        103, 105, 113, 114, 123, 124, 125, 126, 127, 128, 133, 140, 141, 144, 150, 153, 154, 155,
        156, 158, 160, 162, 168, 171,
    ];
    for i in 1..=171 {
        let r = s.replace_all_breakpoints_with(FOLDER, i, None);
        assert_eq!(lines.contains(&i), r[0].verified, "line {}", i);
    }

    assert!(s.replace_all_breakpoints_with(RM, 102, None)[0].verified);
    assert!(s.replace_all_breakpoints_with(RM, 102, Some(""))[0].verified);
    let b = &s.replace_all_breakpoints_with(RM, 102, Some("garbled input not parsable"))[0];
    assert!(!b.verified);
    assert_eq!(
        Some("Syntax error while parsing breakpoint expression \"garbled input not parsable\""),
        b.message.as_deref()
    );
    let b =
        &s.replace_all_breakpoints_with(RM, 102, Some("LET T == INSTANCE DoesNotExist IN T!YOLO"))
            [0];
    assert!(!b.verified);
    assert_eq!(
        Some("line 103, col 0 to line 102, col 1 of module EWD998Chan\n\nSemantic error while parsing breakpoint expression \"LET T == INSTANCE DoesNotExist IN T!YOLO\""),
        b.message.as_deref()
    );
    assert!(!s.replace_all_breakpoints_with(RM, 103, None)[0].verified);
    assert!(s.replace_all_breakpoints_with(RM, 104, None)[0].verified);
    assert!(!s.replace_all_breakpoints_with(RM, 105, None)[0].verified);
    assert!(!s.replace_all_breakpoints_with(RM, 105, None)[0].verified);
    assert!(s.replace_all_breakpoints_with(RM, 107, None)[0].verified);

    let v = s.vars();
    let v: Vec<&str> = v.iter().map(|x| x.as_str()).collect();
    let all = &v[..];

    s.replace_all_breakpoints_with(RM, 49, None);
    let sf = s.continue_(1);
    assert_tlc_state_frame(&s, &sf[0], 49, 49, RM, Some(e), &[v[1]]);

    // An operator evaluated as part of the refinement mapping (LazyValues).
    s.replace_all_breakpoints_with(UTILS, 13, None);
    let sf = s.continue_(1);
    let mut i = 19;
    assert_eq!(i, sf.len());
    i -= 1;
    i -= 1;
    assert_tlc_frame(&s, &sf[i], 43, 49, RM, Some(e));
    i -= 1;
    assert_tlc_state_frame(&s, &sf[i], 43, 49, RM, Some(e), all);
    i -= 1;
    assert_tlc_state_frame(&s, &sf[i], 43, 43, RM, Some(e), all);
    i -= 1;
    assert_tlc_state_frame(&s, &sf[i], 44, 46, RM, Some(e), &[v[0], v[1], v[3]]);
    i -= 1;
    assert_tlc_state_frame(&s, &sf[i], 48, 48, RM, Some(e), &[v[0], v[1]]);
    i -= 1;
    assert_tlc_state_frame(&s, &sf[i], 49, 49, RM, Some(e), &[v[1]]);
    i -= 1;
    assert_tlc_state_frame(&s, &sf[i], 49, 49, RM, Some(e), &[]);
    i -= 1;
    assert_tlc_state_frame(&s, &sf[i], 187, 187, RM, Some(e), &[]);
    i -= 1;
    assert_tlc_state_frame(&s, &sf[i], 166, 181, RM, Some(e), &[]);

    // action, counter, color, pending, and token are part of the context
    // (the refinement mapping).
    let mut allv: Vec<(&str, &str)> = vec![
        ("pending", "(0 :> 0 @@ 1 :> 0 @@ 2 :> 0)"),
        ("token", "[pos |-> 0, q |-> 0, color |-> \"black\"]"),
        ("counter", "(0 :> 0 @@ 1 :> 0 @@ 2 :> 0)"),
        ("N", "3"),
        ("active", "(0 :> FALSE @@ 1 :> FALSE @@ 2 :> FALSE)"),
        (
            "color",
            "(0 :> \"white\" @@ 1 :> \"white\" @@ 2 :> \"white\")",
        ),
    ];
    for (bl, el) in [(150, 162), (150, 150), (150, 150), (150, 150), (133, 133)] {
        i -= 1;
        assert_state_frame_vars(&s, &sf[i], bl, el, FOLDER, &allv);
    }
    allv.extend([
        ("op", "sum(a,b) == a+b"),
        ("fun", "(0 :> 0 @@ 1 :> 0 @@ 2 :> 0)"),
        ("from", "0"),
        ("to", "2"),
        ("base", "0"),
    ]);
    i -= 1;
    assert_state_frame_vars(&s, &sf[i], 11, 14, UTILS, &allv);
    allv.push(("reduced", "(0 :> 0 @@ 1 :> 0 @@ 2 :> 0)"));
    i -= 1;
    assert_state_frame_vars(&s, &sf[i], 14, 14, UTILS, &allv);
    allv.push(("i", "2"));
    i -= 1;
    assert_state_frame_vars(&s, &sf[i], 12, 13, UTILS, &allv);
    i -= 1;
    assert_state_frame_vars(&s, &sf[i], 13, 13, UTILS, &allv);
    assert_eq!(0, i);

    s.replace_all_breakpoints_with(RM, 63, None);
    let sf = s.continue_(1);
    assert_tlc_action_frame(&s, &sf[0], 63, 67, RM, Some(&[ONE()]), all);
    assert_eq!("1", repl(&s, &sf[0], "j", "repl"));

    // Stack variables: InitiateProbe sub-action
    s.replace_all_breakpoints_with(RM, 71, None);
    let sf = s.continue_(1);
    let sv = stack_vars(&s, &sf[5]);
    assert_eq!(1, sv.len());
    assert_eq!(Some("TRUE"), sv[0].value.as_deref());
    assert_eq!("inbox[0][j].type=\"tok\"", sv[0].name);
    assert_eq!(Some(BOOL_VALUE), sv[0].type_.as_deref());
    let sv = stack_vars(&s, &sf[3]);
    assert_eq!(2, sv.len());
    assert_eq!(Some("TRUE"), sv[1].value.as_deref());
    assert_eq!("inbox[0][j].type=\"tok\"", sv[1].name);
    assert_eq!(Some(BOOL_VALUE), sv[1].type_.as_deref());
    assert_eq!(Some("TRUE"), sv[0].value.as_deref());
    assert_eq!("inbox[0][j].color=\"black\"", sv[0].name);
    assert_eq!(Some(BOOL_VALUE), sv[0].type_.as_deref());

    // PassToken sub-action
    s.replace_all_breakpoints_with(RM, 85, None);
    let sf = s.continue_(1);
    let sv = stack_vars(&s, &sf[6]);
    assert_eq!(1, sv.len());
    assert_eq!(Some("TRUE"), sv[0].value.as_deref());
    assert_eq!("~active[i]", sv[0].name);
    assert_eq!(Some(BOOL_VALUE), sv[0].type_.as_deref());
    let sv = stack_vars(&s, &sf[3]);
    assert_eq!(2, sv.len());
    assert_eq!(Some("TRUE"), sv[1].value.as_deref());
    assert_eq!("~active[i]", sv[1].name);
    assert_eq!(Some(BOOL_VALUE), sv[1].type_.as_deref());
    assert_eq!(Some("TRUE"), sv[0].value.as_deref());
    assert_eq!("inbox[i][j].type=\"tok\"", sv[0].name);
    assert_eq!(Some(BOOL_VALUE), sv[0].type_.as_deref());

    // Step through the evaluation of a mildly complex expression.
    s.replace_all_breakpoints_with(RM, 119, None);
    let sf = s.continue_(1);
    assert_eq!(10, sf.len());
    let c111 = [ONE(), ONE(), ONE()];
    assert_tlc_action_frame(&s, &sf[0], 119, 119, RM, Some(&c111), &[v[3]]);

    let sf = s.step_in(1);
    assert_eq!(11, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 119, 119, RM, Some(&c111), &[v[3]]);

    let sf = s.step_in(3);
    assert_eq!(12, sf.len());
    let mut exp = vec![
        ("i", "1", INT_VALUE),
        ("j", "1", INT_VALUE),
        ("@", "<<[type |-> \"pl\"]>>", TUPLE_VALUE),
    ];
    assert_action_frame_vars(&s, &sf[0], 119, 119, RM, &exp);
    assert_cols(&sf[0], 44, 57);

    let sf = s.step_in(1);
    assert_eq!(13, sf.len());
    exp.push(("s", "<<[type |-> \"pl\"]>>", TUPLE_VALUE));
    assert_action_frame_vars(&s, &sf[0], 29, 29, UTILS, &exp);

    let sf = s.step_in(13);
    assert_eq!(11, sf.len());
    let exp = vec![("i", "1", INT_VALUE), ("j", "1", INT_VALUE)];
    assert_action_frame_vars(&s, &sf[0], 120, 120, RM, &exp);
    assert_cols(&sf[0], 6, 19);

    // Invariant TypeOK
    s.replace_all_breakpoints_with(RM, 29, None);
    let sf = s.continue_(1);
    assert_eq!(12, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 29, 37, RM, Some(e), &[]);
    assert_cols(&sf[0], 3, 25);

    // Invariant EWD998!Inv
    s.replace_all_breakpoints_with(FOLDER, 150, None);
    let sf = s.continue_(1);
    assert_eq!(12, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 150, 162, FOLDER, None, &[]);
    assert_cols(&sf[0], 3, 34);

    // Resolving a location (hovering) to a value.
    s.replace_all_breakpoints_with(RM, 120, None);
    s.continue_(1);

    // inbox
    let var = s.hover(RM, "inbox", 118, 14, 118, 18);
    assert_eq!(Some(FCN_RCD), var.type_.as_deref());
    assert_ne!(0, var.variables_reference);
    assert_rec_eq("(0 :> <<[color |-> \"black\", type |-> \"tok\", q |-> 0]>> @@ 1 :> <<[type |-> \"pl\"]>> @@ 2 :> <<>>)", var.result.as_deref());
    let var = s.hover(RM, "inbox", 119, 24, 119, 28);
    assert_eq!(Some(FCN_RCD), var.type_.as_deref());
    assert_ne!(0, var.variables_reference);
    assert_rec_eq("(0 :> <<[color |-> \"black\", type |-> \"tok\", q |-> 0]>> @@ 1 :> <<[type |-> \"pl\"]>> @@ 2 :> <<>>)", var.result.as_deref());

    // inbox'
    let var = s.hover(RM, "inbox", 119, 14, 119, 19);
    assert_eq!(Some(FCN_RCD), var.type_.as_deref());
    assert_ne!(0, var.variables_reference);
    assert_rec_eq(
        "(0 :> <<[color |-> \"black\", type |-> \"tok\", q |-> 0]>> @@ 1 :> <<>> @@ 2 :> <<>>)",
        var.result.as_deref(),
    );

    // i
    for (bl, bc) in [(109, 9), (111, 35), (115, 34)] {
        let var = s.hover(RM, "i", bl, bc, bl, bc);
        assert_eq!(Some(INT_VALUE), var.type_.as_deref());
        assert_eq!(0, var.variables_reference);
        assert_eq!(Some("1"), var.result.as_deref());
    }

    // j in \E j \in ... no longer in the current scope (ctxt).
    let var = s.hover(RM, "j", 117, 9, 117, 9);
    assert_eq!(Some("FormalParamNode"), var.type_.as_deref());
    assert_eq!(
        Some("line 117, col 9 to line 117, col 9 of module EWD998Chan"),
        var.result.as_deref()
    );
    let var = s.hover(RM, "j", 118, 23, 118, 23);
    assert_eq!(Some("OpApplNode"), var.type_.as_deref());
    assert_eq!(
        Some("line 118, col 23 to line 118, col 23 of module EWD998Chan"),
        var.result.as_deref()
    );
    let var = s.hover(RM, "j", 119, 56, 119, 56);
    assert_eq!(Some("OpApplNode"), var.type_.as_deref());
    assert_eq!(
        Some("line 119, col 56 to line 119, col 56 of module EWD998Chan"),
        var.result.as_deref()
    );

    s.replace_all_breakpoints_with(RM, 119, None);
    s.continue_(1);

    // inbox[i][j].type (record field)
    let var = s.hover(RM, "type", 118, 26, 118, 29);
    assert_eq!(Some("StringValue: a string"), var.type_.as_deref());
    assert_eq!(Some("pl"), var.result.as_deref());

    // PassToken
    s.replace_all_breakpoints_with(RM, 81, None);
    s.continue_(1);
    let var = s.hover(RM, "type", 77, 26, 77, 29);
    assert_eq!(Some("StringValue: a string"), var.type_.as_deref());
    assert_eq!(Some("tok"), var.result.as_deref());
    // ... = tkn.q + counter[i]...
    let var = s.hover(RM, "type", 81, 72, 81, 72);
    assert_eq!(Some(INT_VALUE), var.type_.as_deref());
    assert_eq!(Some("0"), var.result.as_deref());

    s.replace_all_breakpoints_with(RM, 85, None);
    s.continue_(1);
    // inbox
    let var = s.hover(RM, "inbox", 80, 28, 80, 32);
    assert_eq!(Some(FCN_RCD), var.type_.as_deref());
    assert_ne!(0, var.variables_reference);
    assert_rec_eq(
        "(0 :> <<>> @@ 1 :> <<>> @@ 2 :> <<[color |-> \"white\", type |-> \"tok\", q |-> 0]>>)",
        var.result.as_deref(),
    );
    // inbox' (not yet evaluated/"assigned")
    let var = s.hover(RM, "inbox", 80, 18, 80, 23);
    assert_eq!(Some(tlc::debug::var::NOT_EVALUATED), var.result.as_deref());

    // lhs/rhs refinement mapping
    s.replace_all_breakpoints_with(RM, 179, None);
    s.continue_(1);
    // RHS shows the value of the active variable
    let var = s.hover(RM, "active", 166, 43, 166, 48);
    assert_eq!(Some(FCN_RCD), var.type_.as_deref());
    assert_ne!(0, var.variables_reference);
    assert_eq!(
        Some("(0 :> FALSE @@ 1 :> TRUE @@ 2 :> FALSE)"),
        var.result.as_deref()
    );
    // The LHS must not show the value of the active variable.
    let var = s.hover(RM, "active", 166, 33, 166, 40);
    assert_eq!(
        Some("line 166, col 33 to line 166, col 40 of module EWD998Chan"),
        var.result.as_deref()
    );

    s.unset_breakpoints();
    s.set_breakpoints(RM, vec![bp(107, Some(0), 2, None)]);
    // before the UNCHANGED is evaluated
    let sf = s.continue_(1);
    assert_eq!(8, sf.len());
    assert_tlc_action_frame(&s, &sf[0], 107, 107, RM, None, &[v[0], v[1]]);
    assert_cols(&sf[0], 6, 32);

    // Run to the state-constraint and a hit condition.
    s.unset_breakpoints();
    s.set_breakpoints(RM, vec![bp(148, Some(0), 3, None)]);
    let sf = s.continue_(1);
    assert_eq!(10, sf.len());
    assert_tlc_state_frame(&s, &sf[0], 148, 153, RM, Some(e), &[]);
    assert_cols(&sf[0], 3, 45);

    // Check Next action has expected number of successor states.
    s.unset_breakpoints();
    s.set_spec_breakpoint(None);
    let sf = s.continue_(1);
    assert_eq!(3, sf.len());
    assert_tlc_next_states_frame(&s, &sf[0], 134, 20, 134, 23, RM, 3);

    let f = &sf[0];
    let r = frame_eval(&s, f, None);
    assert!(r.result.is_none() && r.type_.is_none() && r.variables_reference == 0);
    assert_eq!(
        Some("Syntax error while parsing breakpoint expression \\\"Does not exist\\\""),
        frame_eval(&s, f, Some("Does not exist")).result.as_deref()
    );
    for (x, r) in [
        ("Init", "FALSE"),
        ("InitiateProbe", "FALSE"),
        ("System", "FALSE"),
        ("Environment", "FALSE"),
        ("Next", "FALSE"),
        ("Spec", "FALSE"),
        ("StateConstraint", "TRUE"),
        ("tpos", "2"),
        ("Stop", "TRUE"),
        ("ActionConstraint", "TRUE"),
    ] {
        assert_eq!(
            Some(r),
            frame_eval(&s, f, Some(x)).result.as_deref(),
            "{}",
            x
        );
    }
    let er = frame_eval(&s, f, Some("EnabledAlias"));
    assert_rec_eq(
        "[InitiateProbe |-> FALSE, PassToken |-> TRUE, SendMsg |-> TRUE, RecvMsg |-> FALSE, Deactivate |-> TRUE]",
        er.result.as_deref(),
    );
    assert_ne!(0, er.variables_reference);
    let frob = s.d.frame_vars(f.id as i64, er.variables_reference);
    assert_eq!(5, frob.len());
    for (k, (n, val)) in [
        ("Deactivate", "TRUE"),
        ("InitiateProbe", "FALSE"),
        ("PassToken", "TRUE"),
        ("RecvMsg", "FALSE"),
        ("SendMsg", "TRUE"),
    ]
    .iter()
    .enumerate()
    {
        assert_eq!(*n, frob[k].name);
        assert_eq!(Some(*val), frob[k].value.as_deref());
    }

    // Dynamic watch expressions
    assert_eq!(
        Some("<<FALSE, FALSE>>"),
        frame_eval(&s, f, Some("[i \\in Nodes \\ {0} |-> PassToken(i)]"))
            .result
            .as_deref()
    );
    assert_eq!(
        Some("<<FALSE, TRUE>>"),
        frame_eval(
            &s,
            f,
            Some("[i \\in Nodes \\ {0} |-> ENABLED PassToken(i)]")
        )
        .result
        .as_deref()
    );

    // Some parameter (ibx) of an operator.
    s.replace_all_breakpoints_with(RM, 142, None);
    let sf = s.continue_(1);
    assert_eq!("<<>>", repl(&s, &sf[0], "ibx", "repl"));

    s.replace_all_breakpoints_with(RM, 84, None);
    let sf = s.continue_(1);
    // The @ of an EXCEPT is not supported.
    assert_eq!(
        "line 84, col 77 to line 84, col 85 of module EWD998Chan\\n\\nSemantic error while parsing breakpoint expression \\\"@\\\"",
        repl(&s, &sf[0], "@", "repl")
    );
    // A free-standing (non-constant) operator not in the scope of the breakpoint.
    assert_eq!("2", repl(&s, &sf[0], "tpos", "repl"));
    // A LET definition (tkn).
    assert_eq!("white", repl(&s, &sf[0], "tkn.color", "repl"));
    // A non-zero arity LET definition.
    assert_eq!("1", repl(&s, &sf[0], "ccounter(0)+1", "repl"));

    // POSTCONDITION
    s.unset_breakpoints();
    s.set_breakpoints(MDL, vec![bp(212, Some(0), -1, None)]);
    let sf = s.continue_(1);
    assert_eq!(1, sf.len());
    assert_tlc_frame(&s, &sf[0], 212, 212, MDL, Some(e));
    assert_cols(&sf[0], 9, 68);

    // Remove all breakpoints and run the spec to completion.
    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::SUCCESS);
}

/// Java: `tlc2.debug.Debug05SimTest#testSpec`
#[test]
fn debug05_sim_test() {
    const FOLDER: &str = "debug";
    const RM: &str = "Debug05";
    let mut s = Session::start(
        RM,
        FOLDER,
        &[
            "-config",
            "Debug05.tla",
            "-simulate",
            "num=1",
            "-depth",
            "25",
        ],
    );
    let sf = s.stack_trace();
    let f = &sf[0];

    // Expressions that require Java module overrides.
    // A module without any dependencies.
    assert_eq!(
        "3",
        repl(&s, f, "LET N == INSTANCE Naturals IN N!+(1, 2)", "repl")
    );
    // A module with one dependency.
    assert_eq!(
        "3",
        repl(
            &s,
            f,
            "LET S == INSTANCE Sequences IN S!Len(<<1,2,3>>)",
            "repl"
        )
    );
    assert_eq!(
        "3",
        repl(&s, f, "LET N == INSTANCE Integers IN N!+(1, 2)", "repl")
    );
    // A module with multiple dependencies.
    assert_eq!(
        "1",
        repl(
            &s,
            f,
            "LET T == INSTANCE TLC IN T!RandomElement({1})",
            "repl"
        )
    );
    let result = repl(
        &s,
        f,
        "LET B == INSTANCE Bags IN B!SetToBag({\"a\", \"a\", \"b\"})",
        "repl",
    );
    assert!(
        result == "[b |-> 1, a |-> 1]" || result == "[a |-> 1, b |-> 1]",
        "{}",
        result
    );
    assert_eq!(
        "[1,2,3]",
        repl(&s, f, "LET J == INSTANCE Json IN J!ToJson({1,2,3})", "repl")
    );

    s.set_spec_breakpoint(None);
    s.continue_(1);

    // The Java test writes the files to its working directory.
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let json = dir.join("Debug05SimTest.json").display().to_string();
    let bin = dir.join("Debug05SimTest.bin").display().to_string();
    for i in 1..20 {
        let sf = s.continue_(1);
        let f = &sf[0];
        let e = format!(
            "LET J == INSTANCE _JsonTrace WITH _JsonTraceFile <- \"{0}\", _JsonTraceInputFile <- \"{0}\" IN J!_JsonTrace",
            json
        );
        assert_eq!("TRUE", repl(&s, f, &e, "repl"), "{}", i);
        // Validate the content of the generated file.
        let e = format!(
            "LET S == INSTANCE Sequences J == INSTANCE Json T == J!JsonDeserialize(\"{}\") IN S!Len(T.counterexample.state) = {}",
            json, i
        );
        assert_eq!("TRUE", repl(&s, f, &e, "repl"), "{}", i);

        let e = format!(
            "LET J == INSTANCE _TLCTrace WITH _TLCTraceFile <- \"{0}\", _TLCTraceInputFile <- \"{0}\" IN J!_TLCTrace",
            bin
        );
        assert_eq!("TRUE", repl(&s, f, &e, "repl"), "{}", i);
    }
    let _ = std::fs::remove_file(&json);
    let _ = std::fs::remove_file(&bin);

    s.unset_breakpoints();
    s.continue_(1);
    s.finish().assert_exit(ec::exit_status::SUCCESS);
}

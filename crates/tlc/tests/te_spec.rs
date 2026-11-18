//! Hand ports of `tlc2.TraceExpressionSpec*Test` (`TraceExpressionSpecTest`
//! and its subclasses): TLC runs on a spec in `test-model/TESpecTest` and
//! generates a trace exploration spec (SpecTE) into its "metadir"
//! (`getTESpecOutDir()`); the test then loads the generated
//! `<Spec>_TTrace_<secs>.tla` (with itself as the configuration) and checks
//! its actions, invariants/properties and the behavior it defines.
//!
//! Java's `FastTool` API is mapped onto `driver::build` (the `Built` model)
//! and `enumerate::{init_states, next_states}`.
mod common;
use common::*;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering::Relaxed;
use tlc::eval::{eval_bool, runtime, Ctx, StateView};
use tlc::value::Value;

/// `TraceExpressionSpecTest(specName, "TESpecTest", configName, mode, exit)`:
/// runs TLC and returns the path of the generated TE spec.
fn run_original(spec: &str, cfg: &str, mode: &str, exit: i32, check_deadlock: bool) -> PathBuf {
    run_original_with(spec, cfg, mode, exit, check_deadlock, |s| s)
}

/// [`run_original`] with the test's overrides applied to its setup.
fn run_original_with(
    spec: &str,
    cfg: &str,
    mode: &str,
    exit: i32,
    check_deadlock: bool,
    f: impl FnOnce(Setup) -> Setup,
) -> PathBuf {
    let dir = te_root().join(format!("te_spec-{}", spec_test_name()));
    let _ = std::fs::remove_dir_all(&dir);
    let mut s = Setup::new(spec)
        .path("TESpecTest")
        .args(&["-noGenerateSpecTEBin", "-config", cfg, mode])
        .te_spec_out_dir(&dir);
    if check_deadlock {
        s = s.check_deadlock();
    }
    let t = f(s).run();
    t.assert_exit(exit);
    t.assert_recorded(ec::TLC_TE_SPEC_GENERATION_COMPLETE);
    // TraceExplorationSpec.deriveTESpecModuleName(spec, startTime)
    let prefix = format!("{}_TTrace_", spec);
    let te: Vec<PathBuf> = std::fs::read_dir(&dir)
        .expect("TE spec directory")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| {
            let n = p.file_name().unwrap().to_string_lossy();
            n.starts_with(&prefix) && n.ends_with(".tla")
        })
        .collect();
    assert_eq!(te.len(), 1, "expected one TE spec in {}", dir.display());
    let rec = t.recorder.get_records(ec::TLC_TE_SPEC_GENERATION_COMPLETE);
    assert_eq!(rec[0][0], te[0].display().to_string());
    te[0].clone()
}

fn spec_test_name() -> String {
    std::thread::current()
        .name()
        .unwrap_or("")
        .rsplit("::")
        .next()
        .unwrap_or("")
        .to_string()
}

/// `new FastTool(traceSpecName, traceSpecName + ".tla", resolver)`.
fn tool(te: &Path) -> tlc::driver::Built {
    let mut o = tlc::driver::Options::new(te);
    o.config = Some(te.to_path_buf());
    o.extra_paths = vec![base_path().join("TESpecTest")];
    match tlc::driver::build(&o) {
        Ok(b) => b,
        Err((code, params)) => panic!("failed to process {}: {} {:?}", te.display(), code, params),
    }
}

type St = Vec<Value>;

fn collect(f: impl FnOnce(&mut tlc::enumerate::Sink) -> tlc::value::VResult<()>) -> Vec<St> {
    let mut out: Vec<St> = vec![];
    let mut sink = |st: &[Option<Value>]| -> tlc::value::VResult<bool> {
        // isGoodState: every variable has a value.
        out.push(st.iter().map(|v| v.clone().expect("isGoodState")).collect());
        Ok(true)
    };
    f(&mut sink).expect("state generation");
    out
}

/// `tool.getInitStates()` (TLCGet("level") is 0 in the initial predicate).
fn init_states(b: &tlc::driver::Built) -> Vec<St> {
    runtime().level.store(0, Relaxed);
    collect(|sink| tlc::enumerate::init_states(&b.model.spec, &b.model.init, sink))
}

/// `tool.getNextStates(actions[0], s)` for a state `s` of the given level.
fn next_states(b: &tlc::driver::Built, s: &St, level: i64) -> Vec<St> {
    runtime().level.store(level, Relaxed);
    let a = &b.model.actions[0];
    collect(|sink| tlc::enumerate::next_states(&b.model.spec, &a.ir, &a.env, s, sink))
}

/// `tool.isValid(invariants[0], s)` for a state `s` of the given level.
fn is_valid(b: &tlc::driver::Built, s: &St, level: i64) -> bool {
    runtime().level.store(level, Relaxed);
    let (_, ir, env) = &b.model.invariants[0];
    let ctx = Ctx::new(&b.model.spec, StateView::Full(s), StateView::None);
    eval_bool(&ctx, ir, env).expect("invariant evaluation")
}

/// `tool.isInModel(s)`: all state constraints hold.
fn is_in_model(b: &tlc::driver::Built, s: &St) -> bool {
    b.model.constraints.iter().all(|c| {
        let ctx = Ctx::new(&b.model.spec, StateView::Full(s), StateView::None);
        eval_bool(&ctx, c, &tlc::eval::Env::empty()).expect("constraint")
    })
}

fn val(b: &tlc::driver::Built, s: &St, var: &str) -> String {
    let i = b.model.spec.var_index(var).expect("variable");
    s[i].to_string()
}

fn has_module(b: &tlc::driver::Built, m: &str) -> bool {
    b.model.spec.module_names.iter().any(|n| n == m)
}

/// The steps of `TraceExpressionSpecSafetyTest.doTest` and its variants:
/// `expected[i]` are the (x, y) values of state i+1 and `valid[i]` whether
/// the TE spec's invariant holds in it.
fn assert_behavior(b: &tlc::driver::Built, expected: &[(&str, &str)], valid: Option<&[bool]>) {
    let mut sv = init_states(b);
    for (i, (x, y)) in expected.iter().enumerate() {
        let level = i as i64 + 1;
        if i > 0 {
            let cur = sv[0].clone();
            sv = next_states(b, &cur, level - 1);
        }
        assert_eq!(1, sv.len(), "number of states at level {}", level);
        let s = &sv[0];
        assert!(is_in_model(b, s));
        if let Some(v) = valid {
            assert_eq!(v[i], is_valid(b, s, level), "isValid at level {}", level);
        }
        assert_eq!(*x, val(b, s, "x"), "x at level {}", level);
        assert_eq!(*y, val(b, s, "y"), "y at level {}", level);
    }
}

fn safety(mode: &str) {
    let te = run_original(
        "TESpecTest",
        "TESpecSafetyTest.cfg",
        mode,
        ec::exit_status::VIOLATION_SAFETY,
        false,
    );
    let _g = lock();
    let b = tool(&te);
    assert_eq!(1, b.model.actions.len());
    // One invariant, one initial predicate and a next-state relation.
    assert_eq!(1, b.model.invariants.len());
    assert_behavior(
        &b,
        &[("0", "FALSE"), ("1", "TRUE"), ("2", "FALSE"), ("3", "TRUE")],
        Some(&[true, true, true, false]),
    );
    assert!(!b.cfg.get_alias().is_empty());
    assert!(!b.cfg.get_check_deadlock());
}

/// Java: `tlc2.TraceExpressionSpecSafetyBFSTest#testSpec`
#[test]
fn trace_expression_spec_safety_bfs_test() {
    safety("-modelcheck");
}

/// Java: `tlc2.TraceExpressionSpecSafetySimTest#testSpec`
#[test]
fn trace_expression_spec_safety_sim_test() {
    safety("-simulate");
}

/// Java: `tlc2.TraceExpressionSpecDeadlockTest#testSpec`
#[test]
fn trace_expression_spec_deadlock_test() {
    let te = run_original(
        "TESpecDeadlockTest",
        "TESpecDeadlockTest",
        "-modelcheck",
        ec::exit_status::VIOLATION_DEADLOCK,
        true,
    );
    let _g = lock();
    let b = tool(&te);
    assert_eq!(1, b.model.actions.len());
    assert_eq!(1, b.model.invariants.len());
    assert_behavior(
        &b,
        &[("0", "FALSE"), ("1", "TRUE"), ("2", "FALSE"), ("3", "TRUE")],
        Some(&[true, true, true, true]),
    );
    assert!(!b.cfg.get_alias().is_empty());
    // All three sub-modules exist.
    assert!(has_module(&b, "TESpecDeadlockTest"));
    assert!(has_module(&b, "TESpecDeadlockTest_TEExpression"));
    assert!(has_module(&b, "TESpecDeadlockTest_TETrace"));
}

/// Java: `tlc2.TraceExpressionSpecRuntimeTest#testSpec`
#[test]
fn trace_expression_spec_runtime_test() {
    let te = run_original(
        "TESpecRuntimeErrorTest",
        "TESpecRuntimeErrorTest.cfg",
        "-modelcheck",
        ec::exit_status::FAILURE_SPEC_EVAL,
        false,
    );
    let _g = lock();
    let b = tool(&te);
    assert_eq!(1, b.model.actions.len());
    assert_eq!(1, b.model.invariants.len());
    let expected = [
        "[val |-> 0]",
        "[val |-> 1]",
        "[val |-> 2]",
        "[val |-> 3]",
        "[val2 |-> 4]",
    ];
    let valid = [true, true, true, true, false];
    let mut sv = init_states(&b);
    for (i, x) in expected.iter().enumerate() {
        let level = i as i64 + 1;
        if i > 0 {
            let cur = sv[0].clone();
            sv = next_states(&b, &cur, level - 1);
        }
        assert_eq!(1, sv.len());
        assert!(is_in_model(&b, &sv[0]));
        assert_eq!(
            valid[i],
            is_valid(&b, &sv[0], level),
            "isValid at level {}",
            level
        );
        assert_eq!(*x, val(&b, &sv[0], "x"));
    }
    assert!(!b.cfg.get_alias().is_empty());
    assert!(!b.cfg.get_check_deadlock());
}

/// Java: `tlc2.TraceExpressionSpecLassoTest#testSpec`
#[test]
fn trace_expression_spec_lasso_test() {
    // getLivenessThreshold() returns TLCGlobals.livenessThreshold: TLC checks
    // liveness on the incomplete (infinite) state graph periodically.
    let te = run_original_with(
        "TESpecTest",
        "TESpecLassoTest.cfg",
        "-modelcheck",
        ec::exit_status::VIOLATION_LIVENESS,
        false,
        |s| s.default_liveness_threshold(),
    );
    {
        let _g = lock();
        let b = tool(&te);
        assert_eq!(1, b.model.actions.len());
        assert_eq!(0, b.model.invariants.len());
        // One (implied temporal) property.
        assert_eq!(1, b.implied_temporals.len());
        assert!(!b.cfg.get_alias().is_empty());
        assert!(!b.cfg.get_check_deadlock());
        assert!(has_module(&b, "TESpecTest"));
        assert!(has_module(&b, "TESpecTest_TEExpression"));
        assert!(has_module(&b, "TESpecTest_TETrace"));
        assert_behavior(&b, &[("0", "FALSE"), ("1", "TRUE"), ("0", "FALSE")], None);
    }
    // LiveCheck1.finalCheck on the behavior above throws a LiveException:
    // checking the TE spec finds the violation of its property.
    let name = te.file_name().unwrap().to_string_lossy().to_string();
    let mut s = Setup::new(&name)
        .args(&["-config", &name])
        .no_generate_spec();
    s.spec_dir = Some(te.parent().unwrap().to_path_buf());
    s.lib_paths = vec![base_path().join("TESpecTest")];
    let t = s.run();
    t.assert_recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED);
    t.assert_exit(ec::exit_status::VIOLATION_LIVENESS);
}

//! The user-override API (`tlc::overrides`, the port of Java's
//! `tlc2.overrides`): validation messages, precedence over TLC's built-in
//! overrides, levels, `@Evaluation` state binding (also with several
//! workers), priorities, fallbacks, callables and errors raised by
//! overrides. (Not generated: these are not ports of Java tests; the
//! expected messages follow `SpecProcessor.processModuleOverrides`,
//! `MethodValue`, `EvaluatingValue` and `PriorityEvaluatingValue`.)
mod common;
use common::*;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use tlc::ec;
use tlc::overrides::{
    eval_control, eval_exception, runtime_error, Evaluation, ModuleOverride, OverrideSet,
    TlaPlusCallable, TlaPlusOperator, UserOverrides,
};
use tlc::value::{Value, TRUE};

/// Write `files` into a fresh directory for one test (removed by `Dir`'s drop).
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn spec_dir(test: &str, files: &[(&str, &str)]) -> Dir {
    let d = std::env::temp_dir().join(format!("tlc-user-ovr-{}-{}", test, std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    for (name, text) in files {
        std::fs::write(d.join(name), text).unwrap();
    }
    Dir(d)
}

fn setup(spec: &str, dir: &Dir, o: UserOverrides) -> Setup {
    let mut s = Setup::new(spec)
        .coverage(false)
        .no_generate_spec()
        .dump_dot(false)
        .dump_trace(false)
        .overrides(o);
    s.spec_dir = Some(dir.0.clone());
    s
}

fn int(v: &Value) -> i32 {
    match v {
        Value::Int(i) => *i,
        v => panic!("not an int: {:?}", v),
    }
}

fn stats(t: &ModelCheckerTestCase) -> Vec<Vec<String>> {
    t.recorder.get_records(ec::TLC_STATS)
}

const COUNTER: &str = r#"---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Inc(a, b) == a + b
Limit == 3
Init == x = 0
Next == x < Limit /\ x' = Inc(x, 1)
====
"#;

const COUNTER_CFG: &str = "INIT Init\nNEXT Next\n";

#[test]
fn operator_loaded_and_mismatches() {
    let d = spec_dir(
        "msgs",
        &[("Counter.tla", COUNTER), ("Counter.cfg", COUNTER_CFG)],
    );
    let set = OverrideSet::new("my.Overrides")
        // Matches: Inc(a, b) == a + 2 * b
        .operator(TlaPlusOperator::new("Inc", "Counter", 2, |a| {
            Ok(Value::Int(int(&a[0]) + 2 * int(&a[1])))
        }))
        // Arity mismatch.
        .operator(TlaPlusOperator::new("Limit", "Counter", 1, |_| {
            Ok(Value::Int(0))
        }))
        // No such operator / module.
        .operator(TlaPlusOperator::new("NoSuch", "Counter", 0, |_| Ok(TRUE)))
        .operator(TlaPlusOperator::new("Limit", "NoSuchModule", 0, |_| {
            Ok(TRUE)
        }))
        // warn = false: neither loaded message nor warnings.
        .operator(TlaPlusOperator::new("Gone", "Counter", 0, |_| Ok(TRUE)).warn(false))
        .operator(
            TlaPlusOperator::new("Limit", "Counter", 0, |_| Ok(Value::Int(4)))
                .warn(false)
                .signature("public static Value my.Overrides.limit()"),
        );
    let t = setup("Counter", &d, UserOverrides::new().set(set)).run();
    t.assert_exit(ec::exit_status::SUCCESS);
    let rec = &t.recorder;
    assert!(rec.recorded_with_string_values(
        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED,
        &[
            "Inc",
            "my.Overrides",
            "<Java Method: my.Overrides::Inc(Value,Value)>"
        ]
    ));
    assert_eq!(
        rec.get_records(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED)
            .len(),
        1
    );
    assert_eq!(
        rec.get_records(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MISMATCH),
        vec![vec![
            "Limit".to_string(),
            "my.Overrides".to_string(),
            "<Java Method: my.Overrides::Limit(Value)>".to_string()
        ]]
    );
    assert_eq!(
        rec.get_records(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_IDENTIFIER_MISMATCH),
        vec![vec![
            "NoSuch".to_string(),
            "Counter".to_string(),
            "my.Overrides::NoSuch()".to_string()
        ]]
    );
    assert_eq!(
        rec.get_records(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MODULE_MISMATCH),
        vec![vec![
            "Limit".to_string(),
            "NoSuchModule".to_string(),
            "my.Overrides::Limit()".to_string()
        ]]
    );
    // MP.printWarning (TLAPlusOperator mismatches) vs MP.printMessage.
    assert!(t.output.contains(
        "Failed to match Limit operator override from my.Overrides with signature: <Java Method: my.Overrides::Limit(Value)>."
    ));
    assert!(t.output.contains(
        "Loading Inc operator override from my.Overrides with signature: <Java Method: my.Overrides::Inc(Value,Value)>."
    ));
    // x = 0, 2, 4 (Limit is 4, Inc adds 2).
    assert!(rec.recorded_with_string_values(ec::TLC_STATS, &["3", "3", "0"]));
}

#[test]
fn evaluation_messages() {
    let d = spec_dir(
        "evmsgs",
        &[("Counter.tla", COUNTER), ("Counter.cfg", COUNTER_CFG)],
    );
    let set = OverrideSet::new("my.Evals")
        .resource("file:/somewhere/my/Evals.class")
        .evaluation(Evaluation::new("Limit", "Counter", |_| {
            Ok(Some(Value::Int(1)))
        }))
        .evaluation(Evaluation::new("Limit", "Nope", |_| Ok(None)))
        .evaluation(Evaluation::new("Nope", "Counter", |_| Ok(None)))
        .evaluation(Evaluation::new("Nope", "Counter", |_| Ok(None)).warn(false))
        .evaluation(Evaluation::new("Inc", "Counter", |_| Ok(None)).silent(true));
    let t = setup("Counter", &d, UserOverrides::new().set(set)).run();
    t.assert_exit(ec::exit_status::SUCCESS);
    let rec = &t.recorder;
    let loaded = rec.get_records(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED);
    assert_eq!(
        loaded,
        vec![vec![
            "Counter!Limit".to_string(),
            "file:/somewhere/my/Evals.class".to_string(),
            "<Java Method: my.Evals::Limit(EvalContext)>".to_string()
        ]]
    );
    assert_eq!(
        rec.get_records(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MODULE_MISMATCH)[0][0],
        "Nope!Limit"
    );
    assert_eq!(
        rec.get_records(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_IDENTIFIER_MISMATCH)
            .len(),
        1
    );
    // @Evaluation mismatches are messages (not warnings).
    assert!(t.output.contains(
        "Failed to match Counter!Nope operator override from file:/somewhere/my/Evals.class with signature: <Java Method: my.Evals::Nope(EvalContext)> (no such operator)."
    ));
    // Limit is 1; Inc falls back to its definition.
    assert!(rec.recorded_with_string_values(ec::TLC_STATS, &["2", "2", "0"]));
}

#[test]
fn precedence_over_builtin_overrides() {
    const S: &str = r#"---- MODULE Prec ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 1 + 1
Next == x' = Len(<<1, 2, 3>>) + x /\ x < 200
====
"#;
    let d = spec_dir("prec", &[("Prec.tla", S), ("Prec.cfg", COUNTER_CFG)]);
    let set = OverrideSet::new("my.Prec")
        // Naturals' + (a Java override of TLC) is replaced: a + b + 100.
        .operator(TlaPlusOperator::new("+", "Naturals", 2, |a| {
            Ok(Value::Int(int(&a[0]) + int(&a[1]) + 100))
        }))
        // A definition of a module the spec extends, named through the
        // extending module (ModuleNode.getOpDef sees EXTENDS).
        .operator(TlaPlusOperator::new("Len", "Prec", 1, |_| {
            Ok(Value::Int(0))
        }));
    let t = setup("Prec", &d, UserOverrides::new().set(set)).run();
    t.assert_exit(ec::exit_status::SUCCESS);
    // x = 102, then 0 + 102 + 100 = 202 (and 202 >= 200).
    assert!(
        t.recorder
            .recorded_with_string_values(ec::TLC_STATS, &["2", "2", "0"]),
        "{}",
        t.summary()
    );
}

#[test]
fn module_override_class() {
    const S: &str = r#"---- MODULE Mod ----
EXTENDS Naturals, Lib
VARIABLE x
Init == x = F(1)
Next == UNCHANGED x
Inv == x = 42
====
"#;
    const LIB: &str = "---- MODULE Lib ----\nF(a) == a\nG == 0\n====\n";
    let d = spec_dir(
        "modcls",
        &[
            ("Mod.tla", S),
            ("Lib.tla", LIB),
            ("Mod.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        ],
    );
    let m = ModuleOverride::new("Lib")
        .resource("file:/x/Lib.class")
        .method("F", 1, None, |a| Ok(Value::Int(int(&a[0]) + 41)))
        .method("G", 1, None, |_| Ok(TRUE))
        .method("H", 0, None, |_| Ok(TRUE));
    let t = setup("Mod", &d, UserOverrides::new().module(m)).run();
    t.assert_exit(ec::exit_status::SUCCESS);
    let rec = &t.recorder;
    assert!(rec.recorded_with_string_values(
        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED,
        &["F", "file:/x/Lib.class", "<Java Method: Lib::F(Value)>"]
    ));
    let mut mm = rec.get_records(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MISMATCH);
    mm.sort();
    assert_eq!(mm.len(), 2);
    assert_eq!(mm[0][0], "G");
    assert_eq!(mm[1][0], "H");
}

/// `@Evaluation` binding the successor's variables, with several workers.
const RING: &str = r#"---- MODULE Ring ----
EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Init == x \in 0..(N-1) /\ y = 0
Step == x' = 99 \* replaced by the override
Next == Step /\ UNCHANGED y
Inv == x < N
====
"#;

fn ring_overrides(calls: Arc<AtomicUsize>) -> UserOverrides {
    UserOverrides::new().set(OverrideSet::new("my.Ring").evaluation(Evaluation::new(
        "Step",
        "Ring",
        move |ctx| {
            calls.fetch_add(1, Ordering::Relaxed);
            assert_eq!(ctx.control(), eval_control::CLEAR);
            let x = int(&ctx.s0_value("x").unwrap());
            assert!(ctx.s1_value("x").is_none());
            ctx.bind("x", Value::Int((x * 7 + 3) % 1000))?;
            Ok(Some(TRUE))
        },
    )))
}

#[test]
fn evaluation_binds_with_workers() {
    let d = spec_dir(
        "ring",
        &[
            ("Ring.tla", RING),
            (
                "Ring.cfg",
                "CONSTANT N = 1000\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
            ),
        ],
    );
    let mut results = vec![];
    for workers in [1, 4] {
        let calls = Arc::new(AtomicUsize::new(0));
        let t = setup("Ring", &d, ring_overrides(calls.clone()))
            .workers(workers)
            .run();
        t.assert_exit(ec::exit_status::SUCCESS);
        // Every state's successor is computed once.
        assert_eq!(calls.load(Ordering::Relaxed), 1000, "workers {}", workers);
        results.push(stats(&t));
    }
    assert_eq!(results[0], results[1]);
    assert_eq!(results[0][0][..3], ["2000", "1000", "0"]);
}

#[test]
fn evaluation_init_binds_partial_state_and_fallback() {
    const S: &str = r#"---- MODULE InitB ----
EXTENDS Naturals
VARIABLES x, y
SetY == y = 5            \* replaced: binds y = x + 1
Twice(a) == 2 * a        \* the override declines (TLA+ definition)
Init == x \in {1, 2} /\ SetY
Next == x' = Twice(x) /\ y' = y /\ x < 4
====
"#;
    let d = spec_dir("initb", &[("InitB.tla", S), ("InitB.cfg", COUNTER_CFG)]);
    let set = OverrideSet::new("my.InitB")
        .evaluation(Evaluation::new("SetY", "InitB", |ctx| {
            assert_eq!(ctx.control(), eval_control::INIT);
            let x = int(&ctx.s0_value("x").unwrap());
            // Like Java, the binding of the previous initial state is still
            // there (the partial state is TLC's work state).
            ctx.bind("y", Value::Int(x + 1))?;
            Ok(Some(TRUE))
        }))
        .evaluation(Evaluation::new("Twice", "InitB", |ctx| {
            assert_eq!(ctx.arg_count(), 1);
            let a = int(&ctx.eval_arg(0)?);
            // Explicit evalPure for a = 1, declining otherwise.
            if a == 1 {
                return Ok(Some(Value::Int(int(&ctx.eval_definition()?) + 100)));
            }
            Ok(None)
        }));
    let t = setup("InitB", &d, UserOverrides::new().set(set)).run();
    t.assert_exit(ec::exit_status::SUCCESS);
    // Initial states (1, 2) and (2, 3); successors (102, 2), (4, 3).
    assert!(
        t.recorder
            .recorded_with_string_values(ec::TLC_STATS, &["4", "4", "0"]),
        "{}",
        t.summary()
    );
}

#[test]
fn evaluation_priorities_and_builtin_chain() {
    const S: &str = r#"---- MODULE Prio ----
EXTENDS Naturals, TLC
VARIABLE x
V == 0
Init == x = V
Next == x' = x /\ TLCGet("level") < 5
Inv == TLCGet("stats").distinct >= 0
====
"#;
    let d = spec_dir(
        "prio",
        &[
            ("Prio.tla", S),
            ("Prio.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        ],
    );
    let order = Arc::new(std::sync::Mutex::new(vec![]));
    let (o1, o2, o3) = (order.clone(), order.clone(), order.clone());
    let set = OverrideSet::new("my.Prio")
        .evaluation(
            Evaluation::new("V", "Prio", move |_| {
                o1.lock().unwrap().push("p50");
                Ok(None)
            })
            .priority(50),
        )
        .evaluation(
            Evaluation::new("V", "Prio", move |_| {
                o2.lock().unwrap().push("p10");
                Ok(None)
            })
            .priority(10),
        )
        .evaluation(Evaluation::new("V", "Prio", move |_| {
            o3.lock().unwrap().push("p100");
            Ok(Some(Value::Int(7)))
        }))
        // Combined with TLC's TLCGet (@Evaluation, minLevel 1): "level"
        // is answered by the user's evaluation first.
        .evaluation(
            Evaluation::new("TLCGet", "TLC", |ctx| match ctx.eval_arg(0)? {
                Value::Str(s) if s.as_str() == "level" => Ok(Some(Value::Int(0))),
                _ => Ok(None),
            })
            .min_level(1)
            .priority(1)
            .silent(true),
        );
    let t = setup("Prio", &d, UserOverrides::new().set(set)).run();
    t.assert_exit(ec::exit_status::SUCCESS);
    assert_eq!(order.lock().unwrap()[..3], ["p10", "p50", "p100"]);
    assert!(t
        .recorder
        .recorded_with_string_values(ec::TLC_STATS, &["2", "1", "0"]));
    // minLevel of an evaluation added to a PriorityEvaluatingValue must
    // match (Java: Assert.fail(EC.GENERAL)).
    let bad = OverrideSet::new("my.Bad")
        .evaluation(Evaluation::new("V", "Prio", |_| Ok(None)))
        .evaluation(Evaluation::new("V", "Prio", |_| Ok(None)).min_level(1));
    let t = setup("Prio", &d, UserOverrides::new().set(bad)).run();
    assert!(t.recorder.recorded(ec::GENERAL), "{}", t.summary());
    assert!(!t.recorder.recorded(ec::TLC_FINISHED) || t.exit_status != 0);
}

#[test]
fn min_level_disables_constant_caching() {
    const S: &str = r#"---- MODULE Lvl ----
EXTENDS Naturals
VARIABLE x
Tick == 0
C == Tick + 0
Init == x = C
Next == x' = C /\ x < 0
====
"#;
    let d = spec_dir("lvl", &[("Lvl.tla", S), ("Lvl.cfg", COUNTER_CFG)]);
    for (level, min_calls) in [(0u8, 1usize), (1, 2)] {
        let calls = Arc::new(AtomicUsize::new(0));
        let c = calls.clone();
        let set = OverrideSet::new("my.Lvl").operator(
            TlaPlusOperator::new("Tick", "Lvl", 0, move |_| {
                c.fetch_add(1, Ordering::Relaxed);
                Ok(Value::Int(0))
            })
            .min_level(level),
        );
        let t = setup("Lvl", &d, UserOverrides::new().set(set)).run();
        t.assert_exit(ec::exit_status::SUCCESS);
        let n = calls.load(Ordering::Relaxed);
        if level == 0 {
            // C is a constant definition: evaluated once.
            assert_eq!(n, 1);
        } else {
            assert!(n >= min_calls, "level {}: {} calls", level, n);
        }
    }
}

#[test]
fn errors_inside_overrides() {
    const S: &str = r#"---- MODULE Err ----
EXTENDS Naturals
VARIABLE x
F(a) == a
Init == x = F(1)
Next == UNCHANGED x
====
"#;
    let d = spec_dir("err", &[("Err.tla", S), ("Err.cfg", COUNTER_CFG)]);
    let sig = "public static Value my.Err.f(Value)";
    let wrapped = |t: &ModelCheckerTestCase, msg: &str| {
        t.recorder
            .recorded_with_string_values(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE, &[sig, msg])
    };
    // A runtime error (Java: an exception other than EvalException) is wrapped.
    let o = UserOverrides::new().set(OverrideSet::new("my.Err").operator(
        TlaPlusOperator::new("F", "Err", 1, |_| Err(runtime_error("boom"))).signature(sig),
    ));
    let t = setup("Err", &d, o).run();
    assert!(wrapped(&t, "boom"), "{}", t.summary());
    assert_ne!(t.exit_status, 0);
    // A panic too.
    let o = UserOverrides::new().set(
        OverrideSet::new("my.Err")
            .operator(TlaPlusOperator::new("F", "Err", 1, |_| panic!("kaput")).signature(sig)),
    );
    let t = setup("Err", &d, o).run();
    assert!(wrapped(&t, "kaput"), "{}", t.summary());
    // An EvalException passes through MethodValue.
    let o = UserOverrides::new().set(OverrideSet::new("my.Err").operator(
        TlaPlusOperator::new("F", "Err", 1, |_| Err(eval_exception("bad value"))).signature(sig),
    ));
    let t = setup("Err", &d, o).run();
    assert!(!t
        .recorder
        .recorded(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE));
    assert!(t.output.contains("bad value"), "{}", t.summary());
    // An error of a TLC value operation inside the override is TLC's.
    let o = UserOverrides::new().set(
        OverrideSet::new("my.Err").operator(
            TlaPlusOperator::new("F", "Err", 1, |a| {
                a[0].equals(&Value::str("s"))?;
                Ok(TRUE)
            })
            .signature(sig),
        ),
    );
    let t = setup("Err", &d, o).run();
    assert!(
        t.output.contains("Attempted to check equality of"),
        "{}",
        t.summary()
    );
    // @Evaluation wraps every error, also EvalExceptions.
    let esig = "public static Value my.Err.ev(Tool,...)";
    let o = UserOverrides::new().set(OverrideSet::new("my.Err").evaluation(
        Evaluation::new("F", "Err", |_| Err(eval_exception("eval boom"))).signature(esig),
    ));
    let t = setup("Err", &d, o).run();
    assert!(
        t.recorder.recorded_with_string_values(
            ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE,
            &[esig, "eval boom"],
        ),
        "{}",
        t.summary()
    );
    // Binding where TLC does not compute a state.
    const S2: &str = r#"---- MODULE Err2 ----
EXTENDS Naturals
VARIABLE x
B == TRUE
Init == x = 0
Next == x' = 1 - x
Inv == B
====
"#;
    let d2 = spec_dir(
        "err2",
        &[
            ("Err2.tla", S2),
            ("Err2.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        ],
    );
    let o = UserOverrides::new().set(
        OverrideSet::new("my.Err2").evaluation(
            Evaluation::new("B", "Err2", |ctx| {
                ctx.bind("x", Value::Int(3))?;
                Ok(Some(TRUE))
            })
            .signature("b"),
        ),
    );
    let t = setup("Err2", &d2, o).run();
    let recs = t
        .recorder
        .get_records(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE);
    assert!(
        recs.iter()
            .any(|r| r[0] == "b" && r[1].contains("Cannot bind x")),
        "{}",
        t.summary()
    );
}

#[test]
fn evaluation_non_boolean_in_next_state_relation() {
    const S: &str = r#"---- MODULE NB ----
VARIABLE x
A == TRUE
Init == x = 0
Next == A /\ x' = x
====
"#;
    let d = spec_dir("nb", &[("NB.tla", S), ("NB.cfg", COUNTER_CFG)]);
    let o = UserOverrides::new().set(OverrideSet::new("my.NB").evaluation(Evaluation::new(
        "A",
        "NB",
        |_| Ok(Some(Value::Int(1))),
    )));
    let t = setup("NB", &d, o).run();
    assert!(
        t.output.contains(
            "In computing next states, TLC expected a boolean expression,\nbut instead found 1."
        ),
        "{}",
        t.summary()
    );
}

#[test]
fn evaluation_under_enabled() {
    // ENABLED A is computed with a TLCStateFun, whose bind fails.
    const S: &str = r#"---- MODULE En ----
VARIABLE x
A == x' = 7
Init == x = 0
Next == A
Inv == ENABLED A
====
"#;
    let d = spec_dir(
        "en",
        &[
            ("En.tla", S),
            ("En.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        ],
    );
    let mk = |skip_bind: bool, calls: Arc<AtomicUsize>| {
        UserOverrides::new().set(
            OverrideSet::new("my.En").evaluation(
                Evaluation::new("A", "En", move |ctx| {
                    let x = int(&ctx.s0_value("x").unwrap());
                    if ctx.control() & eval_control::ENABLED != 0 {
                        calls.fetch_add(1, Ordering::Relaxed);
                        if skip_bind {
                            return Ok(Some(TRUE));
                        }
                    }
                    ctx.bind("x", Value::Int(1 - x))?;
                    Ok(Some(TRUE))
                })
                .min_level(2)
                .signature("a"),
            ),
        )
    };
    let calls = Arc::new(AtomicUsize::new(0));
    let t = setup("En", &d, mk(true, calls.clone())).run();
    t.assert_exit(ec::exit_status::SUCCESS);
    assert!(t
        .recorder
        .recorded_with_string_values(ec::TLC_STATS, &["3", "2", "0"]));
    assert_eq!(calls.load(Ordering::Relaxed), 2);
    let t = setup("En", &d, mk(false, Arc::new(AtomicUsize::new(0)))).run();
    assert!(
        t.recorder.recorded_with_string_values(
            ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE,
            &["a", "TLCStateFun.bind: This is a TLC bug."]
        ),
        "{}",
        t.summary()
    );
}

#[test]
fn callable_returns_true_and_runs_in_simulation() {
    const S: &str = r#"---- MODULE Cl ----
EXTENDS Naturals
VARIABLE x
Log(a) == TRUE
Init == x = 0
Next == x' = (x + 1) % 3
AC == Log(x')
====
"#;
    let d = spec_dir(
        "cl",
        &[
            ("Cl.tla", S),
            ("Cl.cfg", "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\n"),
        ],
    );
    let made = Arc::new(AtomicUsize::new(0));
    let ran = Arc::new(AtomicUsize::new(0));
    let mk = |made: Arc<AtomicUsize>, ran: Arc<AtomicUsize>| {
        UserOverrides::new().set(OverrideSet::new("my.Cl").callable(TlaPlusCallable::new(
            "Log",
            "Cl",
            move |args| {
                assert_eq!(args.len(), 1);
                made.fetch_add(1, Ordering::Relaxed);
                let ran = ran.clone();
                Ok(Box::new(move || {
                    ran.fetch_add(1, Ordering::Relaxed);
                    Ok(())
                }))
            },
        )))
    };
    // Model checking: the callable is made but never run.
    let t = setup("Cl", &d, mk(made.clone(), ran.clone())).run();
    t.assert_exit(ec::exit_status::SUCCESS);
    assert!(t.recorder.recorded_with_string_values(
        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED,
        &["Cl!Log", "my.Cl", "<Java Method: my.Cl::Log(Value...)>"]
    ));
    assert_eq!(made.load(Ordering::Relaxed), 3);
    assert_eq!(ran.load(Ordering::Relaxed), 0);
    // Simulation runs the callable of each selected successor.
    let (made, ran) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
    let t = setup("Cl", &d, mk(made.clone(), ran.clone()))
        .args(&["-simulate", "num=2", "-depth", "5"])
        .run();
    t.assert_exit(ec::exit_status::SUCCESS);
    // One callable per selected successor (each successor is checked
    // against the action constraint, which makes a callable).
    let (m, r) = (made.load(Ordering::Relaxed), ran.load(Ordering::Relaxed));
    assert!(r > 0 && r <= m, "made {} ran {}: {}", m, r, t.summary());
}

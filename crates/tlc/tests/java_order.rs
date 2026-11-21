//! Side effects and values that depend on *when* TLC evaluates something,
//! and evaluation error texts, against the output of Java TLC recorded in
//! `tests/expected/print_order` and `tests/expected/wrong_kind`
//! (`<case>.out`: the normalized console output, `<case>.exit`: the exit
//! status; all runs with `-fp 1 -seed 7` unless noted, Java with
//! `-XX:+UseParallelGC`):
//!
//! * error traces: TLC regenerates the prefix of a trace before it prints
//!   "The behavior up to this point is:", the last states while printing,
//!   and `Worker.doPostCondition` the whole trace once more (`Print` output
//!   and seeded `RandomElement` draws, also with ALIAS, POSTCONDITION,
//!   `-continue`, several workers, DFID, simulation and liveness);
//! * `SpecProcessor.processConstantDefns`: the constant definitions of all
//!   modules are evaluated (and cached) at startup;
//! * `DOMAIN` of functions with an explicit domain vs. an interval;
//! * the messages of evaluation errors on values of the wrong kind.
//!
//! (Not generated: these are not ports of Java tests.)

use std::path::{Path, PathBuf};
use std::process::Command;

fn expected(sub: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join(sub)
}

/// Replace `yyyy-mm-dd hh:mm:ss` timestamps by `<TIME>`.
fn mask_times(line: &str) -> String {
    let b = line.as_bytes();
    let pat = b"dddd-dd-dd dd:dd:dd";
    let mut out = String::new();
    let mut i = 0;
    while i < b.len() {
        if i + pat.len() <= b.len()
            && pat.iter().zip(&b[i..i + pat.len()]).all(|(p, c)| {
                if *p == b'd' {
                    c.is_ascii_digit()
                } else {
                    p == c
                }
            })
        {
            out.push_str("<TIME>");
            i += pat.len();
        } else {
            let ch = line[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Replace the identity hash of a Java object's `Object.toString()`
/// (`tlc2.value.impl.UnionValue$Enumerator@<hex>`, random per run) by `<ID>`.
fn mask_identity(line: &str) -> String {
    let Some(i) = line.find("tlc2.") else {
        return line.to_string();
    };
    let Some(at) = line[i..].find('@').map(|k| i + k) else {
        return line.to_string();
    };
    let rest = &line[at + 1..];
    let n = rest
        .find(|c: char| !c.is_ascii_hexdigit() || c.is_ascii_uppercase())
        .unwrap_or(rest.len());
    if n == 0 || line[i..at].contains(' ') {
        return line.to_string();
    }
    format!("{}<ID>{}", &line[..at + 1], &rest[n..])
}

fn normalize(out: &str) -> String {
    const DROP: &[&str] = &[
        "TLC2 Version",
        "Running ",
        "Parsing file",
        "Semantic processing",
        "Linting of module",
        "Starting...",
        "Finished in ",
        "Starting SANY",
        "SANY finished",
        "Debugger is listening",
    ];
    out.lines()
        .filter(|l| !l.trim().is_empty() && !DROP.iter().any(|d| l.starts_with(d)))
        .map(|l| mask_identity(&mask_times(l)))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Run the port on `spec` (in `dir`) and compare with `<expected>/<case>`.
fn run(
    expected_dir: &Path,
    case: &str,
    dir: &Path,
    spec: &str,
    cfg: &str,
    seed: &str,
    extra: &[&str],
) {
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("java_order")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let meta = tmp.join("meta").to_string_lossy().to_string();
    let cfg = format!("{}.cfg", cfg);
    let mut args: Vec<String> = [
        "-noGenerateSpecTE",
        "-metadir",
        &meta,
        "-fp",
        "1",
        "-seed",
        seed,
        "-config",
        &cfg,
    ]
    .iter()
    .map(|s| s.to_string())
    .chain(extra.iter().map(|s| s.to_string()))
    .collect();
    args.push(format!("{}.tla", spec));
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(&args)
        .current_dir(dir)
        .output()
        .expect("run tlc");
    let text =
        String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    let expected_out = std::fs::read_to_string(expected_dir.join(format!("{}.out", case))).unwrap();
    assert_eq!(
        expected_out.trim_end(),
        normalize(&text),
        "console output of case {}",
        case
    );
    let expected_exit =
        std::fs::read_to_string(expected_dir.join(format!("{}.exit", case))).unwrap();
    assert_eq!(
        expected_exit.trim(),
        format!("exit {}", out.status.code().unwrap_or(-1)),
        "exit status of case {}",
        case
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

fn check(case: &str, spec: &str, cfg: &str, extra: &[&str]) {
    check_seed(case, spec, cfg, "7", extra);
}

fn check_seed(case: &str, spec: &str, cfg: &str, seed: &str, extra: &[&str]) {
    let d = expected("print_order");
    run(&d, case, &d, spec, cfg, seed, extra);
}

// ------------------------------------------------------------ error traces

/// An invariant violation: the prefix is regenerated before the trace's
/// header, s1 from its predecessor between printing them, s2's action from
/// s1 (the explored state object: its random generator is not re-seeded),
/// then `doPostCondition` regenerates the trace once more (the initial
/// states with the generator seeded from the state `setErrState` left as
/// the current one).
#[test]
fn trace_invariant() {
    check("trace_invariant", "A", "inv", &[]);
}

/// The same with several workers (the trace is regenerated by the worker
/// that found the violation).
#[test]
fn trace_invariant_workers() {
    check("trace_invariant_workers", "A", "inv", &["-workers", "3"]);
}

/// `-continue`: no `setErrState` (the current state stays the explored
/// one) and no `doPostCondition`; exploration goes on with the generator
/// the trace left behind.
#[test]
fn trace_invariant_continue() {
    check("trace_invariant_continue", "A", "inv", &["-continue"]);
}

/// A deadlock: `doPostCondition(curState, null)` regenerates the state
/// from a new object of its predecessor (re-seeded).
#[test]
fn trace_deadlock() {
    check("trace_deadlock", "A", "dead", &[]);
}

/// An initial state violating the invariant whose successor TLC cannot
/// find again (its random draws differ): Java does not check that it
/// found it and reports a NullPointerException (seed 3).
#[test]
fn trace_initial_successor_lost() {
    check_seed("trace_initial_successor_lost", "XY", "XY", "3", &[]);
}

/// The same with several workers.
#[test]
fn trace_deadlock_workers() {
    check("trace_deadlock_workers", "A", "dead", &["-workers", "3"]);
}

/// An action property violation.
#[test]
fn trace_action_property() {
    check("trace_action_property", "A", "act", &[]);
}

/// An invariant whose evaluation fails: the trace, then ModelChecker's
/// call-stack replay on the main thread, with the main thread's generator
/// (which drew the initial states' values).
#[test]
fn trace_invariant_eval_error() {
    check("trace_invariant_eval_error", "A", "bad", &[]);
}

/// The same with DFID (each level runs in a new thread; the replay runs on
/// the main thread).
#[test]
fn trace_invariant_eval_error_dfid() {
    check(
        "trace_invariant_eval_error_dfid",
        "A",
        "bad",
        &["-dfid", "10"],
    );
}

/// A failure in the next-state relation before any successor: the worker
/// then finds a deadlock, whose `doPostCondition` (nothing printed) still
/// regenerates the trace, before the main thread's replay.
#[test]
fn trace_next_eval_error() {
    check("trace_next_eval_error", "B", "B", &[]);
}

/// An incompletely specified successor: `Tool.getState(s2, s1)` generates
/// s1's successors to find its action.
#[test]
fn trace_partial_successor() {
    check("trace_partial_successor", "C", "C", &[]);
}

/// A liveness counterexample (prefix and cycle are regenerated before the
/// error is printed).
#[test]
fn trace_liveness() {
    check("trace_liveness", "L", "Llive", &[]);
}

/// With an ALIAS whose evaluation draws random values: `evalAlias` makes
/// each printed state the current one (re-seeding the generator), so TLC
/// fails to regenerate s1 (`TLC_BUG` 4, `System.exit(1)`).
#[test]
fn trace_alias() {
    check("trace_alias", "L", "Lalias", &[]);
}

/// The same in simulation (the main thread prints the behavior with its
/// own generator).
#[test]
fn trace_alias_simulate() {
    check(
        "trace_alias_simulate",
        "L",
        "Lalias",
        &["-simulate", "num=1"],
    );
}

/// A POSTCONDITION with `TLCExt!CounterExample`: `doPostCondition` cannot
/// regenerate the last state (a different random draw), so the
/// postcondition is not checked (a NullPointerException in Java).
#[test]
fn trace_postcondition_counterexample() {
    check("trace_postcondition_counterexample", "L", "Lpost", &[]);
}

/// The same after an action property violation on a known state.
#[test]
fn trace_postcondition_action_property() {
    check("trace_postcondition_action_property", "L", "Lbackpost", &[]);
}

/// DFID: a failing invariant of an initial state (the replay regenerates
/// the initial states on the main thread).
#[test]
fn trace_init_eval_error_dfid() {
    check("trace_init_eval_error_dfid", "E", "E", &["-dfid", "5"]);
}

// ------------------------------------------------- constant definitions

/// `processConstantDefns` across modules: extended modules, LOCAL INSTANCE
/// (its definitions are copies, evaluated again), named instances with
/// substitutions, inner modules, failures (swallowed and evaluated again
/// in each module listing the definition), TLC-level definitions
/// (`TLCGet`), function definitions, random draws before the initial
/// states.
#[test]
fn const_defns_modules() {
    check("const_defns_modules", "R", "R", &[]);
}

/// Function definitions and function constructors are evaluated (and
/// fixed) at startup: `Rr[1]` is the same value at every application.
#[test]
fn const_defns_functions() {
    check("const_defns_functions", "F", "F", &[]);
}

/// `CONSTANT C <- D` evaluates D's body for each module listing C, and a
/// definition referring to C evaluates it once more.
#[test]
fn const_defns_substitution() {
    check("const_defns_substitution", "R2", "R2", &[]);
}

/// A POSTCONDITION naming a constant definition: evaluated at startup
/// (its `Print`), then `Spec.getPostConditionSpecs` fails ("cannot be a
/// constant"), reported as an unexpected exception at the end.
#[test]
fn const_postcondition() {
    check("const_postcondition", "QPost", "QPost2", &[]);
}

/// The same in simulation.
#[test]
fn const_postcondition_simulate() {
    check(
        "const_postcondition_simulate",
        "QPost",
        "QPost2",
        &["-simulate", "num=2", "-depth", "3"],
    );
}

/// The same after a violation (the worker's `doPostCondition` swallows
/// the failure).
#[test]
fn const_postcondition_violation() {
    check("const_postcondition_violation", "QPost", "QPost", &[]);
}

/// `TLCGet("level")` is 0 in a POSTCONDITION (EvalControl.Const), here a
/// TLC-level definition checked after the search.
#[test]
fn postcondition_level() {
    check("postcondition_level", "A", "Apost", &[]);
}

// ------------------------------------------------------------- DOMAIN

/// `DOMAIN` of functions built with `:>`/`@@`, over a set, EXCEPT, Append,
/// tuples, records and intervals.
#[test]
fn domain_explicit_vs_interval() {
    check("domain_explicit_vs_interval", "D", "D", &[]);
}

/// Functions with an explicit domain and an interval domain are equal,
/// fingerprint alike and can be used as sequences.
#[test]
fn domain_equality() {
    check("domain_equality", "E2", "E2", &[]);
}

// ------------------------------------------- values of the wrong kind

/// `ASSUME expr` for each case (the expression on its own line).
const WRONG_KIND: &[(&str, &str)] = &[
    ("land_left", r"1 /\ TRUE"),
    ("land_right", r"TRUE /\ 2"),
    ("land_paren", r"(1) /\ TRUE"),
    ("conj_list", "/\\ TRUE\n        /\\ 3"),
    ("lor_left", r"1 \/ TRUE"),
    ("lor_right", r"FALSE \/ 2"),
    ("disj_list", "\\/ FALSE\n        \\/ 3"),
    ("lnot", "~ 3"),
    ("implies_left", "1 => TRUE"),
    ("implies_right", "TRUE => 2"),
    ("equiv", "1 <=> TRUE"),
    ("equiv_right", "TRUE <=> {}"),
    ("forall_body", r"\A x \in {1} : x"),
    ("exists_body", r"\E x \in {1} : x"),
    ("choose_body", r"(CHOOSE x \in {1} : x) = 1"),
    (
        "choose_tuple_body",
        r"(CHOOSE <<x, y>> \in {<<1,2>>} : x) = 1",
    ),
    ("filter_pred", r"{x \in {1,2} : x} = {}"),
    ("filter_tuple_pred", r"{<<x, y>> \in {<<1,2>>} : x} = {}"),
    ("filter_member_pred", r"2 \in {x \in Nat : x}"),
    (
        "filter_lazy_pred",
        r"Cardinality({x \in SUBSET {1} : 1}) = 1",
    ),
    ("forall_non_set", r"\A x \in 3 : TRUE"),
    ("exists_non_set", r"\E x \in 3 : TRUE"),
    ("forall_multi_non_set", r"\A x \in {1}, y \in 3 : TRUE"),
    ("forall_string", r"\A x \in STRING : TRUE"),
    ("choose_non_set", r"(CHOOSE x \in 3 : TRUE) = 1"),
    ("choose_nat", r"(CHOOSE x \in Nat : TRUE) = 1"),
    ("choose_function", r"(CHOOSE x \in [a |-> 1] : TRUE) = 1"),
    ("forall_tuple_non_tuple", r"\A <<x, y>> \in {1} : TRUE"),
    ("set_map_tuple_non_tuple", r"{a : <<a, b>> \in {1}} = {}"),
    ("filter_non_set", r"{x \in 3 : TRUE} = {}"),
    ("set_map_non_set", r"{x + 1 : x \in 3} = {}"),
    ("fcn_non_set", r"[x \in 3 |-> x] = 1"),
    ("fcn_tuple_param", r"[<<a, b>> \in {1} |-> a][1] = 1"),
    ("union_non_set", r"UNION 3 = {}"),
    ("except_non_fcn", r"[3 EXCEPT ![1] = 2] = 1"),
    (
        "except_field_non_fcn",
        r"LET r == 3 IN [r EXCEPT !.a = 2] = 1",
    ),
    ("domain_non_fcn", r"DOMAIN 3 = {}"),
    ("domain_set", r"DOMAIN {1} = {}"),
    ("select_non_record", r"3.a = 1"),
    ("unbounded_exists", r"\E x : x"),
    ("unbounded_forall", r"\A x : x"),
    ("lambda_equality", r"[x \in 1..2 |-> x] = 1"),
    ("except_unknown_field", r"[<<1>> EXCEPT ![3] = 9] = <<1>>"),
    (
        "except_unknown_field_record",
        r"[[a |-> 1] EXCEPT !.c = 9, !.a = 2].a = 2",
    ),
];

fn wrong_kind(case: &str) {
    let expr = WRONG_KIND
        .iter()
        .find(|(n, _)| *n == case)
        .map(|(_, e)| *e)
        .unwrap();
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("java_order_spec")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    std::fs::write(
        tmp.join(format!("{}.tla", case)),
        format!(
            "---- MODULE {} ----\nEXTENDS Naturals, TLC, FiniteSets, Sequences\nASSUME\n        {}\n====\n",
            case, expr
        ),
    )
    .unwrap();
    std::fs::write(tmp.join(format!("{}.cfg", case)), "\n").unwrap();
    run(&expected("wrong_kind"), case, &tmp, case, case, "7", &[]);
    let _ = std::fs::remove_dir_all(&tmp);
}

macro_rules! wrong_kind_tests {
    ($($name:ident),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                wrong_kind(stringify!($name));
            }
        )*
    };
}

mod wrong_kind {
    use super::wrong_kind;
    wrong_kind_tests!(
        land_left,
        land_right,
        land_paren,
        conj_list,
        lor_left,
        lor_right,
        disj_list,
        lnot,
        implies_left,
        implies_right,
        equiv,
        equiv_right,
        forall_body,
        exists_body,
        choose_body,
        choose_tuple_body,
        filter_pred,
        filter_tuple_pred,
        filter_member_pred,
        filter_lazy_pred,
        forall_non_set,
        exists_non_set,
        forall_multi_non_set,
        forall_string,
        choose_non_set,
        choose_nat,
        choose_function,
        forall_tuple_non_tuple,
        set_map_tuple_non_tuple,
        filter_non_set,
        set_map_non_set,
        fcn_non_set,
        fcn_tuple_param,
        union_non_set,
        except_non_fcn,
        except_field_non_fcn,
        domain_non_fcn,
        domain_set,
        select_non_record,
        unbounded_exists,
        unbounded_forall,
        lambda_equality,
        except_unknown_field,
        except_unknown_field_record,
    );
}

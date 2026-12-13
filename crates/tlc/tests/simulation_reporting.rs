//! Simulation-mode reporting (`Simulator` / `SimulationWorker` error paths)
//! against the output of Java TLC recorded in `tests/expected/simulation`
//! (`<case>.out`: the normalized console output, `<case>.exit`: the exit
//! status; all runs on specs of `tests/test-model` with `-fp 0 -workers 1
//! -deadlock -simulate num=100 -depth 50 -seed 1`, Java with
//! `-Dtlc2.tool.impl.Tool.cdot=true`).
//!
//! After a violation, Java's worker keeps generating behaviors while the main
//! thread prints the error and the behavior (the port: for at most 50ms).
//! Where that window lets Java's worker finish all `num` behaviors (cheap
//! behaviors, e.g. `diehard`), or where the violating behavior is the last
//! one (`num=<n>` cases), Java's counts are deterministic and compared
//! exactly; otherwise (e.g. `action_composition_b`, where Java's liveness
//! checking per behavior is slow) they are racy and masked.
//! (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;

fn model_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("test-model")
}

fn expected_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join("simulation")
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
        "Warning: Please run the Java VM",
    ];
    out.lines()
        .filter(|l| !l.trim().is_empty() && !DROP.iter().any(|d| l.starts_with(d)))
        .map(mask_times)
        .collect::<Vec<_>>()
        .join("\n")
}

/// Mask the numbers of the (racy in Java) statistics lines.
fn mask_counts(out: &str) -> String {
    out.lines()
        .map(|l| {
            if l.starts_with("The number of states generated:") || l.starts_with("Progress: ") {
                let mut m = String::new();
                for c in l.chars() {
                    if !c.is_ascii_digit() {
                        m.push(c);
                    } else if !m.ends_with('N') {
                        m.push('N');
                    }
                }
                m
            } else {
                l.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// Run the case and compare its output with Java's (count lines masked);
/// returns the port's normalized output.
fn check(case: &str, sub: &str, spec: &str, cfg: &str, extra: &[&str]) -> String {
    run_case(case, sub, spec, cfg, 100, true, extra)
}

/// Run the case with `num=<num>` and compare its output with Java's.
fn run_case(
    case: &str,
    sub: &str,
    spec: &str,
    cfg: &str,
    num: u32,
    masked: bool,
    extra: &[&str],
) -> String {
    let num = format!("num={}", num);
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("simulation_reporting")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let meta = tmp.join("meta").to_string_lossy().to_string();
    let mut args: Vec<String> = [
        "-noGenerateSpecTE",
        "-metadir",
        &meta,
        "-fp",
        "0",
        "-workers",
        "1",
        "-deadlock",
        "-simulate",
        &num,
        "-depth",
        "50",
        "-seed",
        "1",
    ]
    .iter()
    .map(|s| s.to_string())
    .chain(extra.iter().map(|s| s.to_string()))
    .collect();
    args.push("-config".into());
    args.push(format!("{}.cfg", cfg));
    args.push(format!("{}.tla", spec));
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(&args)
        .current_dir(model_dir().join(sub))
        .output()
        .expect("run tlc");
    let text = normalize(
        &(String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr)),
    );
    let d = expected_dir();
    let expected_out = std::fs::read_to_string(d.join(format!("{}.out", case))).unwrap();
    let mask = |t: &str| {
        if masked {
            mask_counts(t)
        } else {
            t.to_string()
        }
    };
    assert_eq!(
        mask(expected_out.trim_end()),
        mask(&text),
        "console output of case {}",
        case
    );
    let expected_exit = std::fs::read_to_string(d.join(format!("{}.exit", case))).unwrap();
    assert_eq!(
        expected_exit.trim(),
        format!("exit {}", out.status.code().unwrap_or(-1)),
        "exit status of case {}",
        case
    );
    let _ = std::fs::remove_dir_all(&tmp);
    text
}

/// An invariant violation with liveness checking (racy counts in Java).
#[test]
fn action_composition_b() {
    check(
        "action_composition_b",
        "cdot",
        "ActionComposition",
        "ActionCompositionB",
        &[],
    );
    // Java's worker generates ~12-16 more behaviors (65-82 states, 15-19
    // traces in all) while the error is printed; the port's typically all 100
    // (449 states) within its 50ms: see PORTING.md. The counts of the work up
    // to the violation are compared exactly in `action_composition_b_num3`.
}

/// The same with `num=3` (the violating behavior is the last one): Java's
/// worker has no behavior left to generate while the error is printed, so
/// its output, counts included (those of the work done up to the violation:
/// 14 states, 3 traces), is deterministic.
#[test]
fn action_composition_b_num3() {
    run_case(
        "action_composition_b_num3",
        "cdot",
        "ActionComposition",
        "ActionCompositionB",
        3,
        false,
        &[],
    );
}

/// Cheap behaviors: Java's worker generates the remaining behaviors of
/// `num=100` while the error is printed (4982 states, 100 traces in every
/// run); so does the port's.
#[test]
fn diehard() {
    run_case("diehard", "", "DieHard", "DieHard", 100, false, &[]);
}

/// An invariant evaluation fails, then `getTrace(t)` throws comparing the
/// successor with its predecessor (FALSE vs 1): the exception ends the
/// behavior ("TLC threw an unexpected exception", the trace up to the
/// current state, no summary).
#[test]
fn evaluating_value() {
    check(
        "evaluating_value",
        "",
        "EvaluatingValueTest",
        "EvaluatingValueTest",
        &[],
    );
}

/// The same with an integer compared to a set.
#[test]
fn fingerprint_exception() {
    check(
        "fingerprint_exception",
        "",
        "FingerprintExceptionHang",
        "FingerprintExceptionHang",
        &[],
    );
}

/// An invariant fails on an initial state and printing that state throws
/// (normalizing a set of differently-typed model values): the exception
/// escapes the simulator (EC.GENERAL, no summary).
#[test]
fn github696b() {
    check("github696b", "", "Github696b", "Github696b", &[]);
}

/// An action property that is a conjunct of a property is named by its
/// location (`processConfigProps(conj.toString(), ..)`).
#[test]
fn gh1134_mcd() {
    check("gh1134_mcd", "gh1134", "MC", "MCd", &[]);
}

/// An action property violated in the first behavior: with `num=1` Java's
/// output is deterministic (2 states, 1 trace, one EXCEPT warning). (With
/// `num=100` Java's worker goes on while the error is printed, 16-39 traces
/// and further EXCEPT warnings, racy; the port's: 100 traces.)
#[test]
fn gh1134_mca() {
    run_case("gh1134_mca", "gh1134", "MC", "MCa", 1, false, &[]);
}

/// The initial predicate inside a parameterized INSTANCE is located at the
/// INSTANCE (Java's SubstInNode).
#[test]
fn github687spec_prime() {
    check(
        "github687spec_prime",
        "",
        "Github687spec",
        "Github687specPrime",
        &[],
    );
}

/// Printing the behavior throws (ALIAS with a bad `_format`): the exception
/// escapes the simulator, no summary, exit status of EC.GENERAL.
#[test]
fn print_trace_exception() {
    check(
        "print_trace_exception",
        "",
        "PrintTraceException",
        "PrintTraceException",
        &[],
    );
}

/// The same with -continue.
#[test]
fn print_trace_exception_continue() {
    check(
        "print_trace_exception_continue",
        "",
        "PrintTraceException",
        "PrintTraceException",
        &["-continue"],
    );
}

/// Port-only specs of `tests/expected/simulation/specs` (relative to the
/// test-model directory, the cases' working directory).
const SPECS: &str = "../expected/simulation/specs";

/// A CONSTRAINT that is not a boolean on an initial state:
/// `Tool.isInModel`'s EC.TLC_EXPECTED_VALUE with the definition's location.
#[test]
fn do_init_functor_eval_exception() {
    run_case(
        "do_init_functor_eval_exception",
        "DoInitFunctor",
        "DoInitFunctorEvalException",
        "DoInitFunctorEvalException",
        100,
        false,
        &[],
    );
}

/// An ACTION_CONSTRAINT that is not a boolean (`Tool.isInActions`).
#[test]
fn nonbool_action_constraint() {
    run_case(
        "nonbool_action_constraint",
        SPECS,
        "NonBool",
        "NonBoolActionConstraint",
        1,
        false,
        &[],
    );
}

/// An INVARIANT that is not a boolean on an initial state (`Tool.isValid`).
#[test]
fn nonbool_init_invariant() {
    run_case(
        "nonbool_init_invariant",
        SPECS,
        "NonBool",
        "NonBoolInitInvariant",
        100,
        false,
        &[],
    );
}

/// An INVARIANT that is not a boolean on a later state of a behavior.
#[test]
fn nonbool_invariant() {
    run_case(
        "nonbool_invariant",
        SPECS,
        "NonBool",
        "NonBoolInvariant",
        1,
        false,
        &[],
    );
}

/// An action property `[A]_e` whose A is not a boolean (Tool OPCODE_sa).
#[test]
fn nonbool_action_property() {
    run_case(
        "nonbool_action_property",
        SPECS,
        "NonBool",
        "NonBoolActionProperty",
        1,
        false,
        &[],
    );
}

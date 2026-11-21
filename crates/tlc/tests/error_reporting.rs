//! Error reporting: the outdegree after a failed invariant, the class of
//! evaluation errors (TLCRuntimeException vs EvalException) in model checking,
//! simulation and DFID, DFID's call-stack replays and its FastTool identity, against the output of Java TLC recorded in
//! `tests/expected/errors` (`<case>.out`: the normalized console output,
//! `<case>.exit`: the exit status; all runs with `-fp 0 -seed 1 -workers 1`).
//! (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join("errors")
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

/// Replace the identity hash of `...FastTool@<hex>` (Java's
/// `Object.toString()`, random per run) by `<ID>`; it must be a non-zero
/// lowercase hex number.
fn mask_identity(line: &str) -> String {
    const K: &str = "FastTool@";
    match line.find(K) {
        Some(i) => {
            let rest = &line[i + K.len()..];
            let n = rest
                .find(|c: char| !c.is_ascii_hexdigit() || c.is_ascii_uppercase())
                .unwrap_or(rest.len());
            let hex = &rest[..n];
            assert!(
                !hex.is_empty() && u64::from_str_radix(hex, 16).unwrap() != 0,
                "identity hash in {line}"
            );
            format!("{}<ID>{}", &line[..i + K.len()], &rest[n..])
        }
        None => line.to_string(),
    }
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

fn check(case: &str, spec: &str, cfg: &str, extra: &[&str]) {
    let d = dir();
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("errors")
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
        "0",
        "-seed",
        "1",
        "-workers",
        "1",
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
        .current_dir(&d)
        .output()
        .expect("run tlc");
    let text =
        String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    let expected_out = std::fs::read_to_string(d.join(format!("{}.out", case))).unwrap();
    assert_eq!(
        expected_out.trim_end(),
        normalize(&text),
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
}

/// An invariant whose evaluation fails on the first state explored: the worker still records that state's outdegree sample, and the call-stack replay (which skips the invariants of known states) does not fail, so the summary includes the outdegree.
#[test]
fn inv_eval_failed_first_state() {
    check("inv_eval_failed_first_state", "InvChoose", "InvChoose", &[]);
}

/// The same with a `-maxSetSize` failure (util.WrongInvocationException).
#[test]
fn inv_eval_failed_max_set_size() {
    check(
        "inv_eval_failed_max_set_size",
        "InvSetSize",
        "InvSetSize",
        &["-maxSetSize", "20"],
    );
}

/// The same deeper in the state graph (several outdegree samples).
#[test]
fn inv_eval_failed_outdegree() {
    check("inv_eval_failed_outdegree", "InvMiddle", "InvMiddle", &[]);
}

/// An implied action whose evaluation fails: the replay fails again (TLC_NESTED_EXPRESSION, the TLCDetailedRuntimeException's TLC_NESTED_EXPRESSION exit status) and no outdegree is printed.
#[test]
fn implied_eval_failed() {
    check("implied_eval_failed", "InvMiddle", "InvMiddleImpl", &[]);
}

/// A failed CHOOSE in the next-state relation is a TLCRuntimeException: "TLC threw an unexpected exception" (java.lang.RuntimeException), exit status 75.
#[test]
fn choose_next() {
    check("choose_next", "NextChoose", "NextChoose", &[]);
}

/// The same in simulation (MP.printTLCRuntimeException of an exception without parameters; no summary).
#[test]
fn choose_next_simulate() {
    check(
        "choose_next_simulate",
        "NextChoose",
        "NextChoose",
        &["-simulate", "num=2", "-depth", "5"],
    );
}

/// The same with DFID.
#[test]
fn choose_next_dfid() {
    check(
        "choose_next_dfid",
        "NextChoose",
        "NextChoose",
        &["-dfid", "5"],
    );
}

/// A function applied outside its domain in simulation.
#[test]
fn fcn_domain_simulate() {
    check(
        "fcn_domain_simulate",
        "NextDomain",
        "NextDomain",
        &["-simulate", "num=2", "-depth", "5"],
    );
}

/// A failed CHOOSE while astToLive evaluates a constant subformula at startup (TLC.process: printTLCRuntimeException).
#[test]
fn choose_liveness_startup() {
    check("choose_liveness_startup", "LiveChoose", "LiveChoose", &[]);
}

/// An Assert (EvalException) there: MP.printError(EC.GENERAL, e) names tlc2.tool.EvalException, exit 255.
#[test]
fn assert_liveness_startup() {
    check("assert_liveness_startup", "LiveAssert", "LiveAssert", &[]);
}

/// A failed CHOOSE inside a Java override's operator argument: MethodValue wraps the TLCRuntimeException.
#[test]
fn override_wraps_choose() {
    check(
        "override_wraps_choose",
        "OverrideChoose",
        "OverrideChoose",
        &[],
    );
}

/// CASE without a true guard: the message ends with the CASE's location.
#[test]
fn case_no_arm() {
    check("case_no_arm", "CaseNoArm", "CaseNoArm", &[]);
}

/// Unbounded CHOOSE: the message ends with its location.
#[test]
fn unbounded_choose() {
    check(
        "unbounded_choose",
        "UnboundedChoose",
        "UnboundedChoose",
        &[],
    );
}

/// A non-boolean IF condition (Tool OPCODE_ite).
#[test]
fn if_non_boolean() {
    check("if_non_boolean", "IfNonBool", "IfNonBool", &[]);
}

/// A failed Assert prints its message like `Values.ppr(v.toString())`: a string as a literal,
/// with `"` and `\` escaped, and never broken over lines however long.
#[test]
fn assert_string_message() {
    check("assert_string", "AssertString", "AssertString", &[]);
}

/// A non-boolean CASE guard (Tool OPCODE_case; a NumeralNode prints its image).
#[test]
fn case_guard_non_boolean() {
    check("case_guard_non_boolean", "CaseGuard", "CaseGuard", &[]);
}

/// DFID: the replay of a failed implied action re-enters setErrState (done is reset after each level) and printTrace throws, so the call stack is printed.
#[test]
fn dfid_implied_replay() {
    check(
        "dfid_implied_replay",
        "ImplChoose",
        "ImplChoose",
        &["-dfid", "5"],
    );
}

/// The same for a non-boolean CASE guard.
#[test]
fn dfid_implied_replay_case_guard() {
    check(
        "dfid_implied_replay_case_guard",
        "ImplCaseGuard",
        "ImplCaseGuard",
        &["-dfid", "5"],
    );
}

/// DFID: a failed state constraint; its call stack starts at the definition's body (Tool.isInModel).
#[test]
fn dfid_constraint_replay() {
    check(
        "dfid_constraint_replay",
        "ConsChoose",
        "ConsChoose",
        &["-dfid", "5"],
    );
}

/// DFID: a failed initial predicate prints the FastTool's Object.toString() (random identity hash).
#[test]
fn dfid_init_fasttool() {
    check(
        "dfid_init_fasttool",
        "InitChoose",
        "InitChoose",
        &["-dfid", "3"],
    );
}

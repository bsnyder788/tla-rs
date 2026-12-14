//! Small TLC behaviours checked against the output of Java TLC recorded in
//! `tests/expected/parity_a` (`<case>.out`: the normalized console output,
//! `<case>.exit`: the exit status; all runs with `-fp 0 -seed 1 -workers 1`):
//! operators whose body is a numeral or a string passed as arguments,
//! operator values' `toString`, EXCEPT on missing keys, `TLCEvalDefinition`'s
//! signature, Json and errors of string-keyed functions built with `:>`/`@@`
//! (Java `FcnRcdValue`s), unpaired UTF-16 surrogates in JSON, and
//! `FingerprintException`s of lazy sets in `CallStackTool` replays. Also the
//! POSTCONDITIONs checked for the violations found after the first one with
//! several workers. (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join("parity_a")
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
        "Debugger is listening",
    ];
    out.lines()
        .filter(|l| !l.trim().is_empty() && !DROP.iter().any(|d| l.starts_with(d)))
        .map(mask_times)
        .collect::<Vec<_>>()
        .join("\n")
}

fn run(case: &str, spec: &str, cfg: &str, workers: &str) -> (String, i32) {
    let d = dir();
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("parity_a")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let meta = tmp.join("meta").to_string_lossy().to_string();
    let cfg = format!("{}.cfg", cfg);
    let spec = format!("{}.tla", spec);
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args([
            "-noGenerateSpecTE",
            "-metadir",
            &meta,
            "-fp",
            "0",
            "-seed",
            "1",
            "-workers",
            workers,
            "-config",
            &cfg,
            &spec,
        ])
        .current_dir(&d)
        .output()
        .expect("run tlc");
    let _ = std::fs::remove_dir_all(&tmp);
    let text =
        String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    (text, out.status.code().unwrap_or(-1))
}

fn check(case: &str, spec: &str, cfg: &str) {
    let d = dir();
    let (text, code) = run(case, spec, cfg, "1");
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
        format!("exit {}", code),
        "exit status of case {}",
        case
    );
}

/// `SelectSeq(s, LAMBDA y : 1)`: the LAMBDA is the numeral itself
/// (Java's `lookup` returns the body's tool object).
#[test]
fn lambda_numeral() {
    check("lambda_numeral", "LambdaNumeral", "LambdaNumeral");
}

/// Operators (named, LAMBDA, LET, instance) whose body is a numeral passed
/// to operator parameters: applying such a parameter yields the value
/// without evaluating the arguments.
#[test]
fn literal_ops() {
    check("literal_ops", "LiteralOps", "LiteralOps");
}

/// A LET operator whose body is a string passed to a builtin.
#[test]
fn literal_ops_let() {
    check("literal_ops_let", "LiteralOpsLet", "LiteralOpsLet");
}

/// An operator value prints as `<Operator F>` (OpLambdaValue.toString).
#[test]
fn op_value_string() {
    check("op_value_string", "OpValueString", "OpValueString");
}

/// A configuration substitution `F <- G` stays an operator even if G's body
/// is a numeral (the tool object is G's OpDefNode).
#[test]
fn op_value_subst() {
    check("op_value_subst", "OpValueString", "OpValueSubst");
}

/// EXCEPT on missing keys of records, functions, tuples and `:>` functions:
/// TLC_EXCEPT_APPLIED_TO_UNKNOWN_FIELD warnings.
#[test]
fn except_missing() {
    check("except_missing", "ExceptMissing", "ExceptMissing");
}

/// `TLCEvalDefinition` of an operator with parameters: `OpDefNode.getSignature`.
#[test]
fn eval_def_sig() {
    check("eval_def_sig", "EvalDefSig", "EvalDefSig");
}

/// The same for an infix operator definition.
#[test]
fn eval_def_infix() {
    check("eval_def_infix", "EvalDefInfix", "EvalDefInfix");
}

/// Json of string-keyed functions built with `:>`/`@@` (FcnRcdValue:
/// `ToJsonArray` gives an object) and unpaired UTF-16 surrogates read by
/// `JsonDeserialize` (printed as `?`; an escaped pair is one character).
#[test]
fn json_fcn_rcd() {
    check("json_fcn_rcd", "JsonFcnRcd", "JsonFcnRcd");
}

/// `ToJsonArray` of a record literal (RecordValue) fails.
#[test]
fn json_record_array() {
    check("json_record_array", "JsonRecordArray", "JsonRecordArray");
}

/// FcnRcdValue errors of a string-keyed `@@` function: a non-string argument.
#[test]
fn fcn_rcd_apply() {
    check("fcn_rcd_apply", "FcnRcdApply", "FcnRcdApply");
}

/// ... a missing field.
#[test]
fn fcn_rcd_field() {
    check("fcn_rcd_field", "FcnRcdField", "FcnRcdField");
}

/// ... equality with a non-function.
#[test]
fn fcn_rcd_eq() {
    check("fcn_rcd_eq", "FcnRcdEq", "FcnRcdEq");
}

/// ... EXCEPT with a non-string key (`select` fails).
#[test]
fn fcn_rcd_except() {
    check("fcn_rcd_except", "FcnRcdExcept", "FcnRcdExcept");
}

/// ... the Java class in a ClassCastException.
#[test]
fn fcn_rcd_plus() {
    check("fcn_rcd_plus", "FcnRcdPlus", "FcnRcdPlus");
}

/// `x' \in SUBSET 3`: the replay's FingerprintException ("TLC was unable to
/// fingerprint").
#[test]
fn subset_next() {
    check("subset_next", "SubsetNext", "SubsetNext");
}

/// The same in the initial predicate (ModelChecker's init replay).
#[test]
fn subset_init() {
    check("subset_init", "SubsetInit", "SubsetInit");
}

/// The same as a quantifier bound.
#[test]
fn subset_exists() {
    check("subset_exists", "SubsetExists", "SubsetExists");
}

/// Nested sources: SUBSET of a set whose normalization fails.
#[test]
fn subset_nested() {
    check("subset_nested", "SubsetNested", "SubsetNested");
}

/// Inside a Java override (Cardinality): MethodValue wraps the
/// FingerprintException, which is lost (nested expressions).
#[test]
fn subset_cardinality() {
    check(
        "subset_cardinality",
        "SubsetCardinality",
        "SubsetCardinality",
    );
}

/// With several workers, a worker that finds a violation after another one
/// reported the first still checks the POSTCONDITIONs (Worker.doPostCondition
/// with `isConsole` false: `CounterExample.console` is FALSE); the reporting
/// worker's counterexample has no `console` field. How many workers find a
/// violation depends on timing, so the run is repeated until one does.
#[test]
fn post_condition_workers() {
    let mut seen_late = false;
    for i in 0..40 {
        let (text, code) = run(
            &format!("post_condition_workers_{}", i),
            "PostWorkers",
            "PostWorkers",
            "4",
        );
        assert_eq!(code, 12, "exit status: {}", text);
        let posts: Vec<&str> = text
            .lines()
            .filter(|l| l.starts_with("<<\"post\""))
            .collect();
        assert!(!posts.is_empty(), "no postcondition: {}", text);
        assert_eq!(posts[0], "<<\"post\", \"none\">>", "{}", text);
        for p in &posts[1..] {
            assert_eq!(*p, "<<\"post\", FALSE>>", "{}", text);
        }
        assert!(posts.len() <= 4, "{}", text);
        if posts.len() > 1 {
            seen_late = true;
            break;
        }
    }
    assert!(seen_late, "no worker found a violation after the first one");
}

/// An INSTANCE substitution `Op <- F` (or a LAMBDA) with a numeral or
/// string body: `Op(42)` is the value, and `Op` passed on is no operator.
#[test]
fn inst_subst() {
    check("inst_subst", "InstSubst", "InstSubst");
}

/// A lazily represented function is converted once (`FcnLambdaValue.toFcnRcd`
/// caches the `FcnRcdValue`): the `Print` in its body runs once per element,
/// however often the function is compared, printed or applied after that.
#[test]
fn lambda_cache() {
    check("lambda_cache", "LambdaCache", "LambdaCache");
}

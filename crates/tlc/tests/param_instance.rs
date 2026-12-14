//! Behavior specs, invariants and properties taken from a parameterized
//! INSTANCE (`IM(x) == INSTANCE M`, `SPECIFICATION IM(y)!Spec`, as in
//! `suite/test61`) or from a parameterized operator of the root module
//! (`Spec == PSpec(y)`), checked against the output of Java TLC recorded in
//! `tests/expected/param_instance` (`<case>.out`: the normalized console
//! output, `<case>.exit`: the exit status; the specs and configurations are
//! there too).
//!
//! TLC binds the arguments of operators inlined while the specification and
//! the properties are processed to uncachable LazyValues
//! (`getOpContext(.., cachable=false)`): the port used to cache the value of
//! such an argument (`x` standing for the state variable `y`) in the first
//! state it was evaluated in, so the next-state relation always stepped from
//! that state (test61: 2 distinct states instead of 5) and `WF_v` saw every
//! step as stuttering. Also checked: the next-state relation found inside an
//! INSTANCE is a single unnamed action located at the INSTANCE (Java's
//! SubstInNode), and parameterized operators are not inlined inside a
//! substitution (`subs.isEmpty()`: nested parameterized instances).
//!
//! (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;

fn tests_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests")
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
        "(Use the -nowarning option",
    ];
    out.lines()
        .filter(|l| !l.trim().is_empty() && !DROP.iter().any(|d| l.starts_with(d)))
        .map(mask_times)
        .collect::<Vec<_>>()
        .join("\n")
}

/// Run `spec` with `cfg` (a `.cfg` name without extension, or a `.tla` with
/// an embedded CONFIG) in `tests/<sub>` and compare with Java's output.
fn check(case: &str, sub: &str, spec: &str, cfg: &str, args: &[&str]) {
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("param_instance")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let meta = tmp.join("meta").to_string_lossy().to_string();
    let cfg = if cfg.ends_with(".tla") {
        cfg.to_string()
    } else {
        format!("{}.cfg", cfg)
    };
    let spec = format!("{}.tla", spec);
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(["-noGenerateSpecTE", "-metadir", &meta])
        .args(args)
        .args(["-config", &cfg, &spec])
        .current_dir(tests_dir().join(sub))
        .output()
        .expect("run tlc");
    let _ = std::fs::remove_dir_all(&tmp);
    let text = normalize(
        &(String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr)),
    );
    let d = tests_dir().join("expected").join("param_instance");
    let expected_out = std::fs::read_to_string(d.join(format!("{}.out", case))).unwrap();
    assert_eq!(
        expected_out.trim_end(),
        text,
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
}

const ARGS: &[&str] = &["-fp", "0", "-workers", "1"];

/// `suite/test61` with `SPECIFICATION ISpec` (`IM(y)!Spec`).
#[test]
fn test61() {
    check("test61", "test-model/suite", "test61", "test61", ARGS);
}

#[test]
fn spec() {
    check("spec", "expected/param_instance", "PInst", "spec", ARGS);
}

#[test]
fn init_next() {
    check(
        "init_next",
        "expected/param_instance",
        "PInst",
        "init_next",
        ARGS,
    );
}

#[test]
fn inv_violated() {
    check(
        "inv_violated",
        "expected/param_instance",
        "PInst",
        "inv_violated",
        ARGS,
    );
}

#[test]
fn props() {
    check("props", "expected/param_instance", "PInst", "props", ARGS);
}

#[test]
fn prop_violated() {
    check(
        "prop_violated",
        "expected/param_instance",
        "PInst",
        "prop_violated",
        ARGS,
    );
}

#[test]
fn root_op() {
    check(
        "root_op",
        "expected/param_instance",
        "PInst",
        "root_op",
        ARGS,
    );
}

#[test]
fn root_op_fair() {
    check(
        "root_op_fair",
        "expected/param_instance",
        "PInst",
        "root_op_fair",
        ARGS,
    );
}

#[test]
fn disjunction() {
    check(
        "disjunction",
        "expected/param_instance",
        "PInst",
        "disjunction",
        ARGS,
    );
}

#[test]
fn with_disjunction() {
    check(
        "with_disjunction",
        "expected/param_instance",
        "PInst",
        "with_disjunction",
        ARGS,
    );
}

#[test]
fn inner_param_op() {
    check(
        "inner_param_op",
        "expected/param_instance",
        "PInst",
        "inner_param_op",
        ARGS,
    );
}

#[test]
fn nested() {
    check("nested", "expected/param_instance", "PInst", "nested", ARGS);
}

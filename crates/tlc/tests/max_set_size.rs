//! `-maxSetSize` (`TLCGlobals.setBound`) and `-terse` printing of lazily
//! represented functions, against the output of Java TLC recorded in
//! `tests/expected/setsize` (`<case>.out`: the normalized console output,
//! `<case>.exit`: the exit status; all runs with `-fp 0 -seed 1 -workers 1`).
//! (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join("setsize")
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

fn check(case: &str, spec: &str, extra: &[&str]) {
    let d = dir();
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("max_set_size")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let meta = tmp.join("meta").to_string_lossy().to_string();
    let cfg = format!("{}.cfg", spec);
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

/// `{x \in S : P}` over an interval (a `new ValueVec()`, capacity 10) in the next-state relation: `util.WrongInvocationException`, empty call stack.
#[test]
fn next_filter() {
    check("next_filter", "Nx", &["-maxSetSize", "20"]);
}

/// The same under the debugger.
#[test]
fn next_filter_debugger() {
    check(
        "next_filter_debugger",
        "Nx",
        &["-maxSetSize", "20", "-debugger", "nosuspend,nohalt,port=0"],
    );
}

/// The same in the initial predicate.
#[test]
fn init_filter() {
    check("init_filter", "In", &["-maxSetSize", "20"]);
}

/// In an ASSUME.
#[test]
fn assume() {
    check("assume", "As", &["-maxSetSize", "20"]);
}

/// `CONSTANT C <- D`: evalConstantDefn lets the exception escape (exit 255).
#[test]
fn constant_substitution() {
    check("constant_substitution", "Cd", &["-maxSetSize", "20"]);
}

/// A configuration set literal (ModelConfig, parsed before SANY).
#[test]
fn config_set() {
    check("config_set", "S_cfgset", &["-maxSetSize", "20"]);
}

/// `{e : x \in S}`.
#[test]
fn set_of_all() {
    check("set_of_all", "T_soa", &["-maxSetSize", "20"]);
}

/// `UNION` of enumerated sets (`UnionValue.union`).
#[test]
fn union() {
    check("union", "T_union", &["-maxSetSize", "20"]);
}

/// `SetEnumValue.cup`: in the call-stack replay the set literal has a source, so the failure is a FingerprintException.
#[test]
fn enum_cup_fingerprint() {
    check("enum_cup_fingerprint", "T_scup", &["-maxSetSize", "20"]);
}

/// `SetEnumValue.diff` (FingerprintException in the replay).
#[test]
fn enum_diff_fingerprint() {
    check("enum_diff_fingerprint", "T_sdiff", &["-maxSetSize", "20"]);
}

/// `IntervalValue.cup` (no source, empty call stack).
#[test]
fn interval_cup() {
    check("interval_cup", "T_icup", &["-maxSetSize", "20"]);
}

/// `SelectSeq` (a `new ValueVec()` for a sequence).
#[test]
fn select_seq() {
    check("select_seq", "T_selseq", &["-maxSetSize", "20"]);
}

/// `@@` (`TLC.combineFcn`).
#[test]
fn combine_fcn() {
    check("combine_fcn", "T_atat", &["-maxSetSize", "20"]);
}

/// A quantifier over `[S -> T]` (`toSetEnum` for the normalized order).
#[test]
fn quantifier_over_fcn_set() {
    check(
        "quantifier_over_fcn_set",
        "T_fcnall",
        &["-maxSetSize", "20"],
    );
}

/// `Cardinality` of a `SetPredValue`.
#[test]
fn set_pred_cardinality() {
    check("set_pred_cardinality", "T_pred", &["-maxSetSize", "20"]);
}

/// Equality of `\X` sets.
#[test]
fn tuple_set_equality() {
    check("tuple_set_equality", "T_tupeq", &["-maxSetSize", "20"]);
}

/// `PrintT` (`toStringUnchecked`) of a too large `[S -> T]`.
#[test]
fn print_unchecked() {
    check("print_unchecked", "T_print", &["-maxSetSize", "20"]);
}

/// `DOMAIN f` replaces the source of the domain value (setSource).
#[test]
fn domain_source() {
    check("domain_source", "T_fcnstore", &["-maxSetSize", "20"]);
}

/// A set literal is presized: no error.
#[test]
fn set_literal_presized() {
    check("set_literal_presized", "T_lit", &["-maxSetSize", "20"]);
}

/// `-maxSetSize 5`: a `new ValueVec()` still holds 10 elements.
#[test]
fn default_capacity_ok() {
    check("default_capacity_ok", "S_small8", &["-maxSetSize", "5"]);
}

/// ... but not 11.
#[test]
fn default_capacity_exceeded() {
    check(
        "default_capacity_exceeded",
        "S_small11",
        &["-maxSetSize", "5"],
    );
}

/// A too large `[S -> T]` stored in an initial state (fingerprint, `TLC_INITIAL_STATE`, fingerprint stack trace).
#[test]
fn store_init() {
    check("store_init", "S_storeinit", &["-maxSetSize", "20"]);
}

/// A `SetPredValue` in a successor (no source in the replay: CallStackTool copies it).
#[test]
fn store_set_pred() {
    check("store_set_pred", "S_storepred", &["-maxSetSize", "20"]);
}

/// A `SetOfFcnsValue` in a successor.
#[test]
fn store_fcn_set() {
    check("store_fcn_set", "S_store", &["-maxSetSize", "20"]);
}

/// In a state constraint.
#[test]
fn constraint() {
    check("constraint", "S_cons", &["-maxSetSize", "20"]);
}

/// In an implied action.
#[test]
fn implied_action() {
    check("implied_action", "S_impl", &["-maxSetSize", "20"]);
}

/// Liveness: astToLive enumerates the bounds of quantifiers of constant level at startup.
#[test]
fn liveness_tableau() {
    check("liveness_tableau", "S_live", &["-maxSetSize", "20"]);
}

/// The same nested in a `[]<>`.
#[test]
fn liveness_tableau2() {
    check("liveness_tableau2", "S_live2", &["-maxSetSize", "20"]);
}

/// processConfigProps unrolls `\A x \in S` in `elements()` order (no enumeration) and names the conjuncts by location.
#[test]
fn property_unrolled() {
    check("property_unrolled", "L5", &["-maxSetSize", "20"]);
}

/// `A \cdot B`: `StateVec.grow` fails with TLC_TOO_MNY_POSSIBLE_STATES.
#[test]
fn cdot_states() {
    check("cdot_states", "S_cdot", &["-maxSetSize", "20"]);
}

/// Simulation: the initial states (`StateVec`).
#[test]
fn simulate_init_states() {
    check(
        "simulate_init_states",
        "SV1",
        &["-maxSetSize", "20", "-simulate", "num=3", "-depth", "3"],
    );
}

/// Simulation: the successors of one action (`StateVec`).
#[test]
fn simulate_next_states() {
    check(
        "simulate_next_states",
        "SV2",
        &["-maxSetSize", "20", "-simulate", "num=3", "-depth", "3"],
    );
}

/// DFID: the successors of one action (`StateVec`).
#[test]
fn dfid_next_states() {
    check(
        "dfid_next_states",
        "SV2",
        &["-maxSetSize", "20", "-dfid", "3"],
    );
}

/// `-terse`: a recursive function and a function over `SUBSET S` stored in states print as `FcnLambdaValue`s.
#[test]
fn terse_lambda() {
    check("terse_lambda", "R1", &["-terse"]);
}

/// ... with `-difftrace`.
#[test]
fn terse_lambda_difftrace() {
    check("terse_lambda_difftrace", "R1", &["-terse", "-difftrace"]);
}

/// ... nested in records, with several and tuple parameters.
#[test]
fn terse_lambda_nested() {
    check("terse_lambda_nested", "R2", &["-terse"]);
}

/// Without `-terse`, a function over an infinite domain prints symbolically.
#[test]
fn lambda_infinite_domain() {
    check("lambda_infinite_domain", "R2", &[]);
}

/// Simulation does not fingerprint: an EXCEPT on a stored lambda stays a lambda.
#[test]
fn terse_lambda_simulate() {
    check(
        "terse_lambda_simulate",
        "R2",
        &["-terse", "-simulate", "num=1", "-depth", "5"],
    );
}

/// `-terse` in a liveness counterexample.
#[test]
fn terse_lambda_liveness() {
    check("terse_lambda_liveness", "R3", &["-terse"]);
}

/// `-terse`: only recursive function definitions (`OPCODE_rfs`, also in a
/// LET) stay `FcnLambdaValue`s; a non-recursive one over `1..3` is a
/// `FcnRcdValue`.
#[test]
fn terse_recursive_vs_plain() {
    check("terse_recursive_vs_plain", "R4", &["-terse"]);
}

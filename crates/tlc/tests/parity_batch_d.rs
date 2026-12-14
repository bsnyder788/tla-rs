//! TLC behaviours checked against the output of Java TLC recorded in
//! `tests/expected/parity_d` (`<case>.out`: the normalized console output,
//! `<case>.exit`: the exit status; Java run with
//! `-Dtlc2.tool.impl.Tool.cdot=true`):
//!
//! * liveness counterexamples under SYMMETRY: `SetOfStates` keeps every
//!   successor state that is not equal (`TLCStateMut.equals`) to one already
//!   in it, so symmetric successors sharing a (canonical) fingerprint all
//!   enter the behavior graph (also `tests/lazy_state_values.rs`
//!   `symmetry_and_liveness`);
//! * `-terse`: `FcnLambdaValue.toString` prints symbolically without trying
//!   `toFcnRcd` (errors of function applications), and the lazy sets whose
//!   `equals`/`compareTo` convert themselves (`SetCupValue`, `SubsetValue`,
//!   ...) do so (and fail) regardless of `-terse`;
//! * a trace that cannot be regenerated (`Github866` without `-deadlock`:
//!   per-worker nondeterminism): `TLC_FAILED_TO_RECOVER_INIT`,
//!   `TLC_BUG "2 <fp>"`, exit status 1;
//! * specs with an embedded CONFIG that `scripts/diff_vs_java.py` now runs:
//!   `getLevelBound`'s by-name variable check (`Github362`; also for bound
//!   identifiers, parameters and instance constants: `LevelBound*.tla`) and the call
//!   stack of a failed initial predicate (`EWD840/Error02`).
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

const SYM: &[&str] = &["-fp", "0", "-workers", "1", "-deadlock"];

/// Run `spec` with `cfg` (a `.cfg` name without extension, or a `.tla` with
/// an embedded CONFIG) in `tests/<sub>` and compare with Java's output.
fn check(case: &str, sub: &str, spec: &str, cfg: &str, args: &[&str]) {
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("parity_d")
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
    let d = tests_dir().join("expected").join("parity_d");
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

#[test]
fn sym_tableau() {
    check(
        "sym_tableau",
        "test-model/symmetry",
        "TableauSymmetryMC",
        "TableauSymmetryMC",
        SYM,
    );
}

#[test]
fn sym_choose_tableau() {
    check(
        "sym_choose_tableau",
        "test-model/symmetry",
        "ChooseTableauSymmetryMC",
        "ChooseTableauSymmetryMC",
        SYM,
    );
}

#[test]
fn sym_liveness_tableau() {
    check(
        "sym_liveness_tableau",
        "test-model/symmetry",
        "SymmetryLivenessTableauMC",
        "SymmetryLivenessTableauMC",
        SYM,
    );
}

#[test]
fn sym_nq_mc() {
    check("sym_nq_mc", "test-model/symmetry/NQ", "MC", "MC", SYM);
}

#[test]
fn sym_nq_mca() {
    check("sym_nq_mca", "test-model/symmetry/NQ", "MCa", "MCa", SYM);
}

/// A violation the port did not find before (the stuttering self-loop of a
/// symmetric successor).
#[test]
fn sym_april22() {
    check(
        "sym_april22",
        "test-model/symmetry",
        "April22MC",
        "April22MC",
        SYM,
    );
}

#[test]
fn sym_april29d() {
    check(
        "sym_april29d",
        "test-model/symmetry",
        "April29dMC",
        "April29dMC",
        SYM,
    );
}

const TERSE: &[&str] = &["-fp", "0", "-workers", "1", "-deadlock", "-terse"];

#[test]
fn terse_github696() {
    check(
        "terse_github696",
        "test-model",
        "Github696",
        "Github696",
        TERSE,
    );
}

#[test]
fn terse_value_semantics_assume() {
    check(
        "terse_value_semantics_assume",
        "test-model",
        "ValueSemanticsAssume",
        "ValueSemanticsAssume",
        TERSE,
    );
}

#[test]
fn terse_modulesw_value_semantics_assume() {
    check(
        "terse_modulesw_value_semantics_assume",
        "test-model",
        "ModulesW_ValueSemanticsAssume",
        "ModulesW_ValueSemanticsAssume",
        TERSE,
    );
}

#[test]
fn terse_fcn_apply() {
    check(
        "terse_fcn_apply",
        "expected/parity_d",
        "TerseFcnApply",
        "TerseFcnApply",
        TERSE,
    );
}

#[test]
fn terse_cup_eq() {
    check(
        "terse_cup_eq",
        "expected/parity_d",
        "TerseCupEq",
        "TerseCupEq",
        TERSE,
    );
}

#[test]
fn terse_subset_eq() {
    check(
        "terse_subset_eq",
        "expected/parity_d",
        "TerseSubsetEq",
        "TerseSubsetEq",
        TERSE,
    );
}

/// Without `-deadlock`, the deadlock trace of Github866 cannot be
/// regenerated (each worker evaluates `X` differently).
#[test]
fn github866_deadlock() {
    check(
        "github866_deadlock",
        "test-model",
        "Github866",
        "Github866.tla",
        &["-fp", "0", "-workers", "2", "-seed", "1"],
    );
}

/// A definition of an instantiated module named like a variable of the root
/// module is state-level for `getLevelBound` (`getVarLoc` by name): the
/// instance's `Init` is neither evaluated at startup nor cached.
#[test]
fn github362() {
    check("github362", "test-model", "Github362", "Github362.tla", SYM);
}

/// The call stack of a failed initial predicate starts at the body of the
/// definition a specification conjunct names (Java's init `Action`s).
#[test]
fn ewd840_error02() {
    check(
        "ewd840_error02",
        "test-model/EWD840",
        "Error02",
        "Error02.tla",
        SYM,
    );
}

#[test]
fn init_ref_stack() {
    check(
        "init_ref_stack",
        "expected/parity_d",
        "InitRefStack",
        "InitRefStack",
        SYM,
    );
}

/// `getLevelBound`'s by-name variable check also covers bound identifiers,
/// operator parameters, LET definitions and instance constants named like a
/// root variable: the definitions using them are not evaluated at startup.
#[test]
fn level_bound_ext() {
    check(
        "level_bound_ext",
        "expected/parity_d",
        "LevelBoundExt",
        "LevelBoundExt",
        SYM,
    );
}

#[test]
fn level_bound_root() {
    check(
        "level_bound_root",
        "expected/parity_d",
        "LevelBoundRoot",
        "LevelBoundRoot",
        SYM,
    );
}

#[test]
fn level_bound_inst() {
    check(
        "level_bound_inst",
        "expected/parity_d",
        "LevelBoundInst",
        "LevelBoundInst",
        SYM,
    );
}

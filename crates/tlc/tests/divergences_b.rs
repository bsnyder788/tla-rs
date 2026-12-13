//! Model-checking divergences from Java TLC found by the parity re-baseline
//! (batch B), against the output of Java TLC recorded in
//! `tests/expected/batchb` (`<case>.out`: the normalized console output,
//! `<case>.exit`: the exit status; all runs of specs in `tests/test-model`
//! with `-fp 0 -seed 1 -workers 1 -deadlock`).
//! (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;

fn root() -> PathBuf {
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

fn normalize(out: &str, collapse: bool) -> String {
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
        // Periodic (timing-dependent) progress reports.
        "Progress(",
    ];
    let mut lines: Vec<String> = out
        .lines()
        .filter(|l| !l.trim().is_empty() && !DROP.iter().any(|d| l.starts_with(d)))
        .map(mask_times)
        .collect();
    if collapse {
        lines.dedup();
    }
    lines.join("\n")
}

fn check(case: &str, dir: &str, spec: &str, cfg: &str, collapse: bool) {
    let d = root().join("test-model").join(dir);
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("batchb")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let meta = tmp.join("meta").to_string_lossy().to_string();
    let cfg = format!("{}.cfg", cfg);
    let args: Vec<String> = [
        "-noGenerateSpecTE",
        "-metadir",
        &meta,
        "-fp",
        "0",
        "-seed",
        "1",
        "-workers",
        "1",
        "-deadlock",
        "-config",
        &cfg,
        &format!("{}.tla", spec),
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(&args)
        .current_dir(&d)
        .output()
        .expect("run tlc");
    let text =
        String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    let exp = root().join("expected").join("batchb");
    let expected_out = std::fs::read_to_string(exp.join(format!("{}.out", case))).unwrap();
    assert_eq!(
        normalize(&expected_out, collapse),
        normalize(&text, collapse),
        "console output of case {}",
        case
    );
    let expected_exit = std::fs::read_to_string(exp.join(format!("{}.exit", case))).unwrap();
    assert_eq!(
        expected_exit.trim(),
        format!("exit {}", out.status.code().unwrap_or(-1)),
        "exit status of case {}",
        case
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

/// Worker out-degrees are bucketed by a FixedSizedBucketStatistics(32): the reported maximum is at most 31.
#[test]
fn github1445b() {
    check("github1445b", "", "Github1445", "Github1445b", false);
}

/// processConfigProps names each conjunct of a split property after its location (`conj.toString()`).
#[test]
fn action_level_prop_b() {
    check(
        "action_level_prop_b",
        "",
        "ActionLevelProp",
        "ActionLevelPropB",
        false,
    );
}

/// A property applied through an operator parameter is named after the parameter (`def_arg`).
#[test]
fn let_def2_boxed_b() {
    check(
        "let_def2_boxed_b",
        "",
        "LetDef2Boxed",
        "LetDef2Boxedb",
        false,
    );
}

/// A liveness formula that simplifies to FALSE (`<>[]TRUE => TRUE`) returns before the TLC_LIVE_IMPLIED message.
#[test]
fn empty_order_of_solutions() {
    check(
        "empty_order_of_solutions",
        "",
        "EmptyOrderOfSolutions",
        "EmptyOrderOfSolutions",
        false,
    );
}

/// The SubscriptCollector ignores a constant definition (its value, from processConstantDefns) substituted for a variable.
#[test]
fn github702() {
    check("github702", "", "Github702", "Github702", false);
}

/// A failure of liveCheck.addInitState is the initial state's failure (TLC_INITIAL_STATE, statistics); an undefined primed variable is located without the prime.
#[test]
fn initial_liveness_evaluation_error() {
    check(
        "initial_liveness_evaluation_error",
        "",
        "InitialLivenessEvaluationError",
        "InitialLivenessEvaluationError",
        false,
    );
}

/// The CallStackTool replay of the initial states keeps the frames of the initial predicate when the functor (constraint) fails.
#[test]
fn do_init_functor_eval_exception() {
    check(
        "do_init_functor_eval_exception",
        "DoInitFunctor",
        "DoInitFunctorEvalException",
        "DoInitFunctorEvalException",
        false,
    );
}

/// `P(3)!Spec` of a parameterized INSTANCE inlines the zero-arity definitions of the instance; the SubstInNodes are call-stack frames.
#[test]
fn gh1134_mcd() {
    check("gh1134_mcd", "gh1134", "MC", "MCd", false);
}

/// The same under `\A n \in {3}`.
#[test]
fn gh1134_mcf() {
    check("gh1134_mcf", "gh1134", "MC", "MCf", false);
}

/// IntervalValue.equals converts itself to a SetEnumValue, which reports the failed comparison.
#[test]
fn print_trace_race() {
    check("print_trace_race", "PrintTraceRace", "MC", "MC", false);
}

/// A missing record field in `r.a` is Tool OPCODE_rs's error (with the location).
#[test]
fn tespec_runtime_error() {
    check(
        "tespec_runtime_error",
        "TESpecTest",
        "TESpecRuntimeErrorTest",
        "TESpecRuntimeErrorTest",
        false,
    );
}

/// The level of a recursive function definition is that of its body: an invariant using it is not evaluated at startup.
#[test]
fn test45() {
    check("test45", "suite", "test45", "test45", false);
}

/// getLevelBound (processConstantDefns) counts the arguments of an operator application even when the body ignores them.
#[test]
fn module_overwrites() {
    check(
        "module_overwrites",
        "ModuleOverwrites",
        "ModuleOverwrites",
        "ModuleOverwrites",
        false,
    );
}

/// An undefined ALIAS is looked up when evaluated: every state gets an _ALIASEvalError.
#[test]
fn difftrace_failing_alias() {
    check(
        "difftrace_failing_alias",
        "",
        "DiffTrace",
        "DiffTraceFailingAlias",
        false,
    );
}

/// The same for another ALIAS.
#[test]
fn difftrace_mixed_alias() {
    check(
        "difftrace_mixed_alias",
        "",
        "DiffTrace",
        "DiffTraceMixedAlias",
        false,
    );
}

/// An undefined SPECIFICATION is reported (the undefined ALIAS is not looked up at startup).
#[test]
fn difftrace_mixed_alias_lasso() {
    check(
        "difftrace_mixed_alias_lasso",
        "",
        "DiffTrace",
        "DiffTraceMixedAliasLasso",
        false,
    );
}

/// Without allowCyclicRedefinitions, a cyclic redefinition ends in a StackOverflowError (initial predicate).
#[test]
fn cyclic_redefine_init() {
    check(
        "cyclic_redefine_init",
        "",
        "CyclicRedefine",
        "CyclicRedefineInit",
        false,
    );
}

/// The same in the next-state relation (no CallStackTool replay).
#[test]
fn cyclic_redefine_next() {
    check(
        "cyclic_redefine_next",
        "",
        "CyclicRedefine",
        "CyclicRedefineNext",
        false,
    );
}

/// The same for an operator passed as an argument.
#[test]
fn cyclic_redefine_op() {
    check(
        "cyclic_redefine_op",
        "",
        "CyclicRedefine",
        "CyclicRedefineOp",
        false,
    );
}

/// The same for a sub-action. Java prints the `Print` once per recursion level until the stack overflows (a number that varies between runs); the port prints it once, so repeated lines are collapsed.
#[test]
fn cyclic_redefine_sub_action() {
    check(
        "cyclic_redefine_sub_action",
        "",
        "CyclicRedefine",
        "CyclicRedefineSubAction",
        true,
    );
}

/// The same in the subscript of the behavior spec (at startup).
#[test]
fn cyclic_redefine_vars() {
    check(
        "cyclic_redefine_vars",
        "",
        "CyclicRedefineVars",
        "CyclicRedefineVars",
        false,
    );
}

/// A property applied through a LET-defined operator and its parameter is
/// named after the parameter (`x2`).
#[test]
fn let_def2_boxed_prop() {
    check(
        "let_def2_boxed_prop",
        "../expected/batchb",
        "LetDef2Boxed",
        "LetDef2BoxedProp",
        false,
    );
}

/// A state-level invariant using a recursive function is not evaluated at
/// startup; the failed comparison of an interval prints it enumerated.
#[test]
fn rec_fcn_inv() {
    check(
        "rec_fcn_inv",
        "../expected/batchb",
        "RecFcnInv",
        "RecFcnInv",
        false,
    );
}

/// A cyclic redefinition whose recursion leaves through a guard (also
/// through an operator argument, and in the enumerated initial predicate and
/// next-state action) terminates as in Java: the reference is a
/// recursive call of the replacement, not an unconditional overflow.
#[test]
fn cyclic_redefine_terminating() {
    check(
        "cyclic_redefine_terminating",
        "../expected/batchb",
        "CyclicRedefineTerminating",
        "CyclicRedefineTerminating",
        false,
    );
}

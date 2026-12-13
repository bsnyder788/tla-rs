//! Runaway recursion: Java's evaluator overflows the JVM stack and the
//! `java.lang.StackOverflowError` is reported by whichever handler catches
//! it (EC.SYSTEM_STACK_OVERFLOW, TLC_INITIAL_STATE, an `ECGeneralMsg` with
//! the JVM's stack trace, the JVM's uncaught-exception report in simulation workers and the REPL). The port's
//! stack guard (`tlc::stack`) raises the same error before the native stack
//! is exhausted. Compared against the output of Java TLC recorded in
//! `tests/expected/stackoverflow` (`<case>.out`: the normalized console
//! output, without the JVM's `\tat ...` stack frames; `<case>.exit`: the
//! exit status). Java with `-XX:+UseParallelGC`; `w1`/`w4`: `-workers 1`/`4`,
//! `sim`: `-simulate num=100 -depth 50 -seed 1`, `dfid`: `-dfid 10` (`-dfid
//! 5` for SO2). The recursion depth at which Java overflows depends on the
//! JVM and differs from the port's, so the specs have no side effects in
//! the recursion.
//!
//! (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;

/// Each overflowing run touches its evaluation thread's whole stack: run
/// one at a time.
static SERIAL: Mutex<()> = Mutex::new(());

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join("stackoverflow")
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

/// Replace the identity hash of `tlc2.tool.impl.FastTool@<hex>` by `<ID>`.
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
    ];
    out.lines()
        .filter(|l| !l.trim().is_empty() && !DROP.iter().any(|d| l.starts_with(d)))
        .map(|l| mask_identity(&mask_times(l)))
        .collect::<Vec<_>>()
        .join("\n")
}

fn args(spec: &str, cfg: &str, mode: &str) -> Vec<String> {
    let extra: &[&str] = match mode {
        "w1" => &["-workers", "1"],
        "w4" => &["-workers", "4"],
        "sim" => &["-simulate", "num=100", "-depth", "50", "-seed", "1"],
        "dfid" if spec == "SO2" => &["-dfid", "5"],
        "dfid" => &["-dfid", "10"],
        _ => unreachable!(),
    };
    let mut a: Vec<String> = ["-noGenerateSpecTE", "-config"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    a.push(format!("{}.cfg", cfg));
    a.extend(extra.iter().map(|s| s.to_string()));
    a.push(format!("{}.tla", spec));
    a
}

/// A scratch copy of the spec and its config (no files in the repo).
fn scratch(case: &str, spec: &str, cfg: &str) -> PathBuf {
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("stack_overflow")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    for f in [format!("{}.tla", spec), format!("{}.cfg", cfg)] {
        std::fs::copy(dir().join(&f), tmp.join(&f)).unwrap();
    }
    tmp
}

fn expected(case: &str, ext: &str) -> String {
    std::fs::read_to_string(dir().join(format!("{}.{}", case, ext)))
        .unwrap()
        .trim_end()
        .to_string()
}

/// Run the port on `cfg` of `spec` in `mode` and compare with `case`.
fn check(case: &str, spec: &str, cfg: &str, mode: &str) {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = scratch(case, spec, cfg);
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(args(spec, cfg, mode))
        .current_dir(&tmp)
        .output()
        .expect("run tlc");
    let text =
        String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        expected(case, "out"),
        normalize(&text),
        "console output of case {}",
        case
    );
    assert_eq!(
        expected(case, "exit"),
        format!("exit {}", out.status.code().unwrap_or(-1)),
        "exit status of case {}",
        case
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

macro_rules! cases {
    ($($name:ident: $spec:literal $cfg:literal $mode:literal;)*) => {
        $(
            #[test]
            fn $name() {
                check(stringify!($name), $spec, $cfg, $mode);
            }
        )*
    };
}

// SO.tla: a RECURSIVE operator R (and a recursive function f) that never
// terminates, evaluated where `Mode` says.
cases! {
    // In the initial predicate: EC.SYSTEM_STACK_OVERFLOW, then ModelChecker's
    // call-stack replay (no stack); DFID: ECGeneralMsg with the JVM stack
    // trace and the nested expressions (`FastTool@..`); simulation:
    // TLC.process (no statistics).
    init_w1: "SO" "SO_init" "w1";
    init_w4: "SO" "SO_init" "w4";
    init_sim: "SO" "SO_init" "sim";
    init_dfid: "SO" "SO_init" "dfid";
    // The same through a recursive function definition.
    fcn_w1: "SO" "SO_fcn" "w1";
    fcn_w4: "SO" "SO_fcn" "w4";
    fcn_sim: "SO" "SO_fcn" "sim";
    fcn_dfid: "SO" "SO_fcn" "dfid";
    // A constant definition: processConstantDefns swallows the error at
    // startup; it recurs in the initial predicate.
    const_w1: "SO" "SO_const" "w1";
    const_w4: "SO" "SO_const" "w4";
    const_sim: "SO" "SO_const" "sim";
    const_dfid: "SO" "SO_const" "dfid";
    // An ASSUME: checkAssumptions catches Exception only, TLC.process
    // reports it; DFID's handler around checkAssumptions and doInit prints
    // ECGeneralMsg, its replay of doInit succeeds and the result is
    // NO_ERROR.
    assume_w1: "SO" "SO_assume" "w1";
    assume_w4: "SO" "SO_assume" "w4";
    assume_sim: "SO" "SO_assume" "sim";
    assume_dfid: "SO" "SO_assume" "dfid";
    // `sim` cases of next/inv/live (in a simulation worker): Java's
    // SimulationWorker catches Exception only, so the JVM prints `Exception
    // in thread "Thread-0" java.lang.StackOverflowError` (and its frames)
    // and Java then waits forever for the worker's result, printing
    // progress lines. The expected output is Java's up to that line; the
    // port then terminates with exit 255 (decision 3: hangs are not
    // replicated).
    // In the next-state relation: doNextFailed keeps the error (no
    // call-stack replay), the trace to the current state.
    next_w1: "SO" "SO_next" "w1";
    next_w4: "SO" "SO_next" "w4";
    next_sim: "SO" "SO_next" "sim";
    next_dfid: "SO" "SO_next" "dfid";
    // In an invariant of a successor: not caught by doNextCheckInvariants'
    // `catch (Exception e)`, so doNextFailed(curState, null, e) (the trace
    // ends at the current state; DFID's includes the successor).
    inv_w1: "SO" "SO_inv" "w1";
    inv_w4: "SO" "SO_inv" "w4";
    inv_sim: "SO" "SO_inv" "sim";
    inv_dfid: "SO" "SO_inv" "dfid";
    // In an invariant of the initial state: TLC_INITIAL_STATE; DFID passes
    // the null message, at which MP.replaceString stops.
    inv0_w1: "SO" "SO_inv0" "w1";
    inv0_w4: "SO" "SO_inv0" "w4";
    inv0_sim: "SO" "SO_inv0" "sim";
    inv0_dfid: "SO" "SO_inv0" "dfid";
    // In a liveness property, when the initial state is added to the
    // behavior graph (DoInitFunctor's catch (Throwable)).
    live_w1: "SO" "SO_live" "w1";
    live_w4: "SO" "SO_live" "w4";
    live_sim: "SO" "SO_live" "sim";
    // `R(x)` in a liveness property, R's parameter used only in the
    // recursive call: constant-level for SANY's getLevel but not for TLC's
    // getLevelBound, which astToLive's leaf check uses, so it is an
    // LNStateAST that overflows when the initial state is checked (DFID:
    // liveness is not supported).
    liver_w1: "SO" "SO_liver" "w1";
    liver_w4: "SO" "SO_liver" "w4";
    liver_dfid: "SO" "SO_liver" "dfid";
    liver_sim: "SO" "SO_liver" "sim";
    live_dfid: "SO" "SO_live" "dfid";
}

// SO2.tla: other forms of runaway recursion.
cases! {
    // A LET RECURSIVE operator.
    so2_let_w1: "SO2" "SO2_let" "w1";
    so2_let_dfid: "SO2" "SO2_let" "dfid";
    // A recursive function defined in a LET.
    so2_letf_w1: "SO2" "SO2_letf" "w1";
    so2_letf_dfid: "SO2" "SO2_letf" "dfid";
    // A RECURSIVE operator passed to a higher-order operator.
    so2_ho_w1: "SO2" "SO2_ho" "w1";
    so2_ho_dfid: "SO2" "SO2_ho" "dfid";
    // A recursive action (expanded by the successor enumeration).
    so2_act_w1: "SO2" "SO2_act" "w1";
    so2_act_dfid: "SO2" "SO2_act" "dfid";
}

// SO3.tla: recursion the guard sees only through the definitions on the
// cycle (`OpInfo::recursive`, `LetDef::recursive`).
cases! {
    // Mutually RECURSIVE operators.
    so3_mutual_w1: "SO3" "SO3_mutual" "w1";
    // Mutually recursive LET RECURSIVE operators.
    so3_letmutual_w1: "SO3" "SO3_letmutual" "w1";
    // A zero-arity LET RECURSIVE definition.
    so3_let0_w1: "SO3" "SO3_let0" "w1";
    // A zero-arity RECURSIVE operator.
    so3_zero_w1: "SO3" "SO3_zero" "w1";
    // A recursive function defined in a LET whose guard never holds.
    so3_letfn_w1: "SO3" "SO3_letfn" "w1";
}

// SO4.tla: a runaway recursive action in the next-state relation itself,
// which Tool.getActionsAppl expands at startup: the StackOverflowError is
// swallowed there (`catch (Throwable e) { /*SKIP*/ }`), the deepest call
// becomes a plain action, and evaluating it reports the overflow.
cases! {
    so4_split_w1: "SO4" "SO4_split" "w1";
    so4_split_w4: "SO4" "SO4_split" "w4";
    so4_split_dfid: "SO4" "SO4_split" "dfid";
    so4_split_sim: "SO4" "SO4_split" "sim";
}

/// tlc2.REPL catches `Exception` only (`processInput`, `main`), so a
/// StackOverflowError escapes `main`: the JVM prints `Exception in thread
/// "main" java.lang.StackOverflowError` and its stack trace (JVM-dependent,
/// not reproduced) to stderr and exits with 1, in the one-shot and in the
/// interactive mode (after the REPL saved its history).
fn check_repl(expr: &str) {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(["REPL", expr])
        .output()
        .expect("run tlc");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "Exception in thread \"main\" java.lang.StackOverflowError\n"
    );
    assert_eq!(out.status.code(), Some(1));

    let home = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("stack_overflow")
        .join(format!("repl_home_{}", expr.len()));
    let _ = std::fs::remove_dir_all(&home);
    std::fs::create_dir_all(&home).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .arg("REPL")
        .env("HOME", &home)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("run tlc");
    {
        use std::io::Write;
        let mut stdin = child.stdin.take().unwrap();
        write!(stdin, "1+1\n{}\n2+2\n", expr).unwrap();
    }
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stdout: Vec<&str> = stdout
        .lines()
        .filter(|l| !l.starts_with("TLC2 Version"))
        .collect();
    assert_eq!(
        stdout,
        [
            "Welcome to the TLA+ REPL!",
            "Enter a constant-level TLA+ expression.",
            "(tla+) 2",
            "(tla+) ",
        ]
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        stderr.lines().last(),
        Some("Exception in thread \"main\" java.lang.StackOverflowError"),
        "{}",
        stderr
    );
    assert_eq!(out.status.code(), Some(1));
    let history = std::fs::read_to_string(home.join(".tlaplus").join("history.repl")).unwrap();
    assert_eq!(history.lines().count(), 2, "{}", history);
    let _ = std::fs::remove_dir_all(&home);
}

#[test]
fn repl_recursive_function() {
    check_repl("LET f[n \\in Nat] == f[n+1] + 1 IN f[0]");
}

#[test]
fn repl_recursive_operator() {
    check_repl("LET RECURSIVE R(_) R(n) == R(n+1) + 1 IN R(0)");
}

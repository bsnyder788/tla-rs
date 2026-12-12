//! Runaway recursion: Java's evaluator overflows the JVM stack and the
//! `java.lang.StackOverflowError` is reported by whichever handler catches
//! it (EC.SYSTEM_STACK_OVERFLOW, TLC_INITIAL_STATE, an `ECGeneralMsg` with
//! the JVM's stack trace, or not at all in simulation workers). The port's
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

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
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

fn normalize(out: &str, hang: bool) -> String {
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
        .filter(|l| {
            !l.trim().is_empty()
                && !DROP.iter().any(|d| l.starts_with(d))
                && !(hang && l.starts_with("Progress"))
        })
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
        normalize(&text, false),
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

/// A StackOverflowError in a simulation worker ends the worker thread
/// (the JVM prints `Exception in thread ...` and the stack trace to
/// stderr) and Java waits for its result forever, printing a progress line
/// every minute: check the output up to that line and that the process is
/// still running.
fn check_hang(case: &str, spec: &str, cfg: &str) {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = scratch(case, spec, cfg);
    let log = tmp.join("out.log");
    let f = std::fs::File::create(&log).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(args(spec, cfg, "sim"))
        .current_dir(&tmp)
        .stdout(Stdio::from(f.try_clone().unwrap()))
        .stderr(Stdio::from(f))
        .spawn()
        .expect("run tlc");
    let marker = "java.lang.StackOverflowError";
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(120);
    let read = |p: &Path| std::fs::read_to_string(p).unwrap_or_default();
    while !read(&log).contains(marker) {
        if let Ok(Some(st)) = child.try_wait() {
            panic!("case {}: tlc exited ({}):\n{}", case, st, read(&log));
        }
        assert!(
            std::time::Instant::now() < deadline,
            "case {}: no overflow:\n{}",
            case,
            read(&log)
        );
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    std::thread::sleep(std::time::Duration::from_millis(1500));
    let alive = child.try_wait().unwrap().is_none();
    let _ = child.kill();
    let _ = child.wait();
    let text = read(&log);
    assert!(alive, "case {}: tlc should keep waiting:\n{}", case, text);
    assert_eq!(
        expected(case, "out"),
        normalize(&text, true),
        "console output of case {}",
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
    // In the next-state relation: doNextFailed keeps the error (no
    // call-stack replay), the trace to the current state.
    next_w1: "SO" "SO_next" "w1";
    next_w4: "SO" "SO_next" "w4";
    next_dfid: "SO" "SO_next" "dfid";
    // In an invariant of a successor: not caught by doNextCheckInvariants'
    // `catch (Exception e)`, so doNextFailed(curState, null, e) (the trace
    // ends at the current state; DFID's includes the successor).
    inv_w1: "SO" "SO_inv" "w1";
    inv_w4: "SO" "SO_inv" "w4";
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
}

#[test]
fn so4_split_sim_hang() {
    check_hang("so4_split_sim_hang", "SO4", "SO4_split");
}

#[test]
fn next_sim_hang() {
    check_hang("next_sim_hang", "SO", "SO_next");
}

#[test]
fn inv_sim_hang() {
    check_hang("inv_sim_hang", "SO", "SO_inv");
}

#[test]
fn live_sim_hang() {
    check_hang("live_sim_hang", "SO", "SO_live");
}

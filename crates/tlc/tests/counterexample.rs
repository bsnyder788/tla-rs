//! `TLCExt!CounterExample`, `TLCExt!ToTrace` and `-dumpTrace json`: TLC's
//! output and the dumped JSON file must equal those of Java TLC, which were
//! recorded in `tests/expected/ce` (`<case>.out`: the normalized console
//! output, `<case>.json`: the trace written by `-dumpTrace json`,
//! `<case>.exit`: the exit status). The specs print `CounterExample` and
//! `ToTrace(CounterExample)` in their POSTCONDITIONs.
//! (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join("ce")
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

/// The lines that both TLCs print alike (no versions, banners, SANY
/// chatter, durations or timestamps).
fn normalize(out: &str, dump: &str) -> String {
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
    out.replace(dump, "<DUMP>")
        .lines()
        .filter(|l| !l.trim().is_empty() && !DROP.iter().any(|d| l.starts_with(d)))
        .map(mask_times)
        .collect::<Vec<_>>()
        .join("\n")
}

fn check(case: &str, spec: &str, cfg: &str, extra: &[&str]) {
    let d = dir();
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("counterexample")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let dump = tmp.join("out.json").to_string_lossy().to_string();
    let meta = tmp.join("meta").to_string_lossy().to_string();
    let mut args: Vec<&str> = vec![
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
        cfg,
    ];
    args.extend_from_slice(extra);
    args.extend_from_slice(&["-dumpTrace", "json", &dump, spec]);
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
        normalize(&text, &dump),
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
    let expected_json = std::fs::read(d.join(format!("{}.json", case))).ok();
    let actual_json = std::fs::read(&dump).ok();
    assert_eq!(
        expected_json.as_deref().map(String::from_utf8_lossy),
        actual_json.as_deref().map(String::from_utf8_lossy),
        "dumped trace of case {}",
        case
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

/// An action with a parameter (`context`/`parameters` in the action record).
#[test]
fn parameterized_action() {
    check("s1", "S1.tla", "S1.cfg", &[]);
}

/// Invariant violation by a successor state.
#[test]
fn invariant() {
    check("inv", "C1.tla", "inv.cfg", &["-deadlock"]);
}

/// Invariant violation by an initial state: no actions.
#[test]
fn initial_state() {
    check("invinit", "C1.tla", "invinit.cfg", &["-deadlock"]);
}

/// The counterexample holds the states' ALIAS.
#[test]
fn alias() {
    check("invalias", "C1.tla", "invalias.cfg", &["-deadlock"]);
}

/// Liveness: the lasso's closing edge (states as reconstructed, no ALIAS).
#[test]
fn liveness() {
    check("live", "C1.tla", "live.cfg", &["-deadlock"]);
}

#[test]
fn liveness_alias() {
    check("livealias", "C1.tla", "livealias.cfg", &["-deadlock"]);
}

/// No violation: CounterExample is empty and nothing is dumped.
#[test]
fn no_violation() {
    check("ok", "C1.tla", "ok.cfg", &["-deadlock"]);
}

#[test]
fn post_condition_false() {
    check("post2", "C1.tla", "post2.cfg", &["-deadlock"]);
}

/// DOMAIN and equality of the empty CounterExample.
#[test]
fn no_counterexample() {
    check("nocex", "C1.tla", "nocex.cfg", &["-deadlock"]);
}

/// ToTrace of a record that is not TLC's CounterExample.
#[test]
fn to_trace_error() {
    check("totrace", "C1.tla", "totrace.cfg", &["-deadlock"]);
}

/// -continue: the postcondition sees no counterexample.
#[test]
fn continue_after_violation() {
    check("continue", "C1.tla", "inv.cfg", &["-deadlock", "-continue"]);
}

#[test]
fn simulation_invariant() {
    check(
        "siminv",
        "C1.tla",
        "inv.cfg",
        &["-deadlock", "-simulate", "num=3"],
    );
}

#[test]
fn simulation_initial_state() {
    check(
        "siminvinit",
        "C1.tla",
        "invinit.cfg",
        &["-deadlock", "-simulate", "num=3"],
    );
}

#[test]
fn simulation_liveness() {
    check(
        "simlive",
        "C1.tla",
        "live.cfg",
        &["-deadlock", "-simulate", "num=5", "-depth", "6"],
    );
}

#[test]
fn deadlock() {
    check("dead", "D1.tla", "dead.cfg", &[]);
}

#[test]
fn action_property() {
    check("act", "D1.tla", "act.cfg", &["-deadlock"]);
}

/// Java: `tlc2.tool.Github1476MissingCommunityModulesTest#testSpec`
/// (Java hides CBOR.tla from the resolver; here the library path lacks the
/// CommunityModules.)
#[test]
fn github1476_missing_community_modules_test() {
    let d = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("test-model");
    let empty = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("no-community-modules");
    std::fs::create_dir_all(&empty).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args([
            "-tool",
            "-noGenerateSpecTE",
            "-config",
            "Github1476.tla",
            "-dumpTrace",
            "cbor",
            &empty
                .join("Github1476MissingCommunityModules.cbor")
                .to_string_lossy(),
            "Github1476.tla",
        ])
        .env("TLA_LIBRARY", &empty)
        .current_dir(&d)
        .output()
        .expect("run tlc");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("@!@!@STARTMSG 2171:1 @!@!@\nParsing or semantic analysis failed.\n-dumpTrace cbor requires the CommunityModules (https://github.com/tlaplus/CommunityModules) on the classpath, but TLC cannot find its module CBOR."), "{}", text);
    // assertFalse(recorder.recorded(EC.TLC_STARTING))
    assert!(!text.contains("@!@!@STARTMSG 2185:"), "{}", text);
    assert_eq!(
        Some(tlc::ec::exit_status::ERROR_SPEC_PARSE),
        out.status.code()
    );
}

/// The text formats of `-dumpTrace` that need the CommunityModules (IOUtils,
/// SequencesExt, FiniteSetsExt): the written module equals Java's
/// (`s1.<format>.expected`, the dump directory replaced by `<DIR>`).
#[test]
fn dump_trace_text_formats() {
    let d = dir();
    let lib = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("community-modules");
    for format in ["tla", "tlcplain", "tlcTESpec", "tlcaction"] {
        let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
            .join("counterexample-formats")
            .join(format);
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let file = tmp.join("S1Trace.tla");
        let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
            .args([
                "-noGenerateSpecTE",
                "-metadir",
                &tmp.join("meta").to_string_lossy(),
                "-fp",
                "0",
                "-seed",
                "1",
                "-workers",
                "1",
                "-config",
                "S1.cfg",
                "-dumpTrace",
                format,
                &file.to_string_lossy(),
                "S1.tla",
            ])
            .env("TLA_LIBRARY", &lib)
            .current_dir(&d)
            .output()
            .expect("run tlc");
        assert_eq!(Some(12), out.status.code(), "{}", format);
        let expected = std::fs::read_to_string(d.join(format!("s1.{}.expected", format))).unwrap();
        let actual = std::fs::read_to_string(&file)
            .unwrap_or_default()
            .replace(&tmp.to_string_lossy().to_string(), "<DIR>");
        assert_eq!(expected, actual, "-dumpTrace {}", format);
    }
}

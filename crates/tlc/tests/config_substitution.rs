//! `CONSTANT C <- D` (and `Foo <- Bar`): every reference re-evaluates the
//! body of D, against the output of Java TLC recorded in
//! `tests/expected/subst` (`<case>.out`: the normalized console output,
//! `<case>.exit`: the exit status; all runs with `-fp 0 -seed 1 -workers 1`).
//! (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join("subst")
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
        .join("subst")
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

/// Print in D runs at startup and at every reference to C.
#[test]
fn print_each_reference() {
    check(
        "print_each_reference",
        "SubstPrint",
        "SubstPrint",
        &["-deadlock"],
    );
}

/// Coverage counts D's (Bar's) body under the references to C (Foo).
#[test]
fn coverage() {
    check(
        "coverage",
        "SubstCoverage",
        "SubstCoverage",
        &["-coverage", "1"],
    );
}

/// TLCGet("level") in D: 1 at startup, the current level at each reference.
#[test]
fn tlcget_level() {
    check("tlcget_level", "SubstLevel", "SubstLevel", &["-deadlock"]);
}

/// RandomElement in D: a new choice at each reference to C.
#[test]
fn random_each_reference() {
    check(
        "random_each_reference",
        "SubstRandom",
        "SubstRandom",
        &["-deadlock"],
    );
}

/// D fails at startup (swallowed) and at the reference to C (call stack into D's body).
#[test]
fn error_in_body() {
    check("error_in_body", "SubstError", "SubstError", &[]);
}

/// Each reference to C yields a fresh record (ToString keeps D's field order).
#[test]
fn fresh_record() {
    check("fresh_record", "SubstRecord", "SubstRecord", &["-deadlock"]);
}

/// Each reference to C yields a fresh lazy set, enumerated in its own order.
#[test]
fn lazy_order() {
    check("lazy_order", "SubstLazyOrder", "SubstLazyOrder", &[]);
}

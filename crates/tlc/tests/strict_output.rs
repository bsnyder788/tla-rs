//! TLC's console output compared line for line (blank lines included)
//! with Java TLC's, with and without `-tool`: SANY's progress lines
//! ("Parsing file" in Java's path forms, "Semantic processing of module",
//! "Linting of module"), "Starting SANY..."/"SANY finished." only in -tool
//! mode (also when SANY fails), configuration errors before SANY, the
//! 32768 model value limit, the final progress line of -tool mode, the
//! message classes and nested message wrappers of -tool mode, and SANY's
//! output swallowed when TLC_SANY_START (2220) is suppressed.
//!
//! The cases are the directories in `tests/strict_output` (run with the
//! options in their `ARGS` file); the expected outputs in
//! `tests/expected/strict` were recorded from tla2tools.jar by
//! `scripts/record_strict_output.py`, which masks only run-dependent content
//! (see [`normalize`]: the same rules).
//! (Not generated: these are not ports of Java tests.)

use std::path::{Path, PathBuf};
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

/// Replace the digits right after each occurrence of `prefix` followed by
/// `/` by `<N>`.
fn mask_digits_after(line: &str, prefix: &str) -> String {
    let mut out = String::new();
    let mut rest = line;
    while let Some(i) = rest.find(prefix) {
        let (head, tail) = rest.split_at(i + prefix.len());
        out.push_str(head);
        let n = tail.bytes().take_while(|c| c.is_ascii_digit()).count();
        if n > 0 && tail[n..].starts_with('/') {
            out.push_str("<N>");
            rest = &tail[n..];
        } else {
            rest = tail;
        }
    }
    out.push_str(rest);
    out
}

/// Replace the token (up to the next space, or the end) after `prefix` at
/// the start of `line` by `with`.
fn mask_token_after(line: &str, prefix: &str, with: &str) -> String {
    match line.strip_prefix(prefix) {
        Some(rest) => {
            let end = rest.find(' ').unwrap_or(rest.len());
            format!("{}{}{}", prefix, with, &rest[end..])
        }
        None => line.to_string(),
    }
}

/// Replace `(1,234 s/min)` and `(1,234 ds/min)` by `(<N> s/min)`/`(<N> ds/min)`.
fn mask_rates(line: &str) -> String {
    let mut s = line.to_string();
    for unit in [" s/min)", " ds/min)"] {
        let mut from = 0;
        while let Some(i) = s[from..].find(unit).map(|i| i + from) {
            match s[..i].rfind('(') {
                Some(open)
                    if open + 1 < i
                        && s[open + 1..i]
                            .bytes()
                            .all(|c| c.is_ascii_digit() || c == b',') =>
                {
                    s.replace_range(open + 1..i, "<N>");
                    from = open + 1 + "<N>".len() + unit.len();
                }
                _ => from = i + unit.len(),
            }
        }
    }
    s
}

/// The masking of `scripts/record_strict_output.py`.
fn normalize(text: &str, run_dir: &Path) -> String {
    let dir = std::fs::canonicalize(run_dir).unwrap();
    let tmp = std::fs::canonicalize(std::env::temp_dir()).unwrap();
    let text = text.replace(&dir.display().to_string(), "<DIR>");
    let mut out = vec![];
    for line in text.split('\n') {
        let mut line = if line.starts_with("TLC2 Version ") {
            "TLC2 Version <V>".to_string()
        } else if line.starts_with("Running ") {
            "Running <BANNER>".to_string()
        } else if line.starts_with("Parsing file ") {
            let l = line.replace(&tmp.display().to_string(), "<TMP>");
            let l = mask_digits_after(&mask_digits_after(&l, "<TMP>/tlc-"), "<TMP>/");
            match (l.find("(jar:file:"), l.find("!/")) {
                (Some(a), Some(b)) if a < b => {
                    format!("{}(jar:file:<JAR>{}", &l[..a], &l[b..])
                }
                _ => l,
            }
        } else {
            line.to_string()
        };
        line = mask_times(&line);
        line = mask_token_after(&line, "Finished in ", "<DUR>");
        line = mask_token_after(&line, "Finished checking temporal properties in ", "<DUR>");
        line = mask_rates(&line);
        if let Some(i) = line.find("val = ") {
            let rest = &line[i + 6..];
            let end = rest.find(char::is_whitespace).unwrap_or(rest.len());
            line = format!("{}val = <P>{}", &line[..i], &rest[end..]);
        }
        out.push(line);
    }
    out.join("\n")
}

fn copy_case(case: &str, dst: &Path) {
    let _ = std::fs::remove_dir_all(dst);
    std::fs::create_dir_all(dst).unwrap();
    for e in std::fs::read_dir(root().join("strict_output").join(case)).unwrap() {
        let p = e.unwrap().path();
        std::fs::copy(&p, dst.join(p.file_name().unwrap())).unwrap();
    }
    if case == "mv_cfg" {
        // One model value more than TLC supports (32768).
        let mvs: Vec<String> = (0..32769).map(|i| format!("m{}", i)).collect();
        std::fs::write(
            dst.join("MV.cfg"),
            format!(
                "CONSTANT S = {{{}}}\nINIT Init\nNEXT Next\n",
                mvs.join(", ")
            ),
        )
        .unwrap();
    }
}

fn check(case: &str, tool: bool) {
    let name = format!("{}{}", case, if tool { "_tool" } else { "" });
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("strict_output")
        .join(&name)
        .join(case);
    copy_case(case, &d);
    let case_args = std::fs::read_to_string(d.join("ARGS")).unwrap();
    let mut args: Vec<&str> = vec![
        "-noGenerateSpecTE",
        "-fp",
        "0",
        "-seed",
        "1",
        "-workers",
        "1",
        "-deadlock",
    ];
    if tool {
        args.push("-tool");
    }
    args.extend(case_args.split_whitespace());
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(&args)
        .current_dir(&d)
        .output()
        .expect("run tlc");
    let text =
        String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    let exp = root().join("expected").join("strict");
    let expected = std::fs::read_to_string(exp.join(format!("{}.out", name))).unwrap();
    assert_eq!(
        expected,
        normalize(&text, &d),
        "console output of case {}",
        name
    );
    let expected_exit = std::fs::read_to_string(exp.join(format!("{}.exit", name))).unwrap();
    assert_eq!(
        expected_exit.trim(),
        out.status.code().unwrap_or(-1).to_string(),
        "exit status of case {}",
        name
    );
}

macro_rules! cases {
    ($($case:ident),* $(,)?) => {
        mod plain {
            $(#[test] fn $case() { super::check(stringify!($case), false); })*
        }
        mod tool {
            $(#[test] fn $case() { super::check(stringify!($case), true); })*
        }
    };
}

cases!(
    ok,
    monolith,
    semantic_error,
    parse_error,
    cfg_error,
    mv_cfg,
    mv_runtime,
    liveness,
    init_error,
    alias_undefined,
    suppressed_sany,
    const_inv_printt,
    subseteq_fp,
    subseteq_fp_nested,
);

#[test]
fn normalize_masks_only_run_dependent_content() {
    let tmp = std::fs::canonicalize(std::env::temp_dir()).unwrap();
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let dir = std::fs::canonicalize(&d).unwrap();
    let text = format!(
        "Parsing file {t}/tlc-123/Naturals.tla (jar:file:/x/tla2tools.jar!/tla2sany/StandardModules/Naturals.tla)\n\
         Parsing file {t}/456/Inner.tla ({d}/Mono.tla)\n\
         Progress(4) at 2026-12-14 00:35:28: 4 states generated (1,170 s/min), 4 distinct states found (7 ds/min), 0 states left on queue.\n\
         Finished in 206ms at (2026-12-14 00:35:28)\n\
           calculated (optimistic):  val = 1.1E-19\n\
         \n\
         Starting... (2026-12-14 00:35:28)",
        t = tmp.display(),
        d = dir.display()
    );
    assert_eq!(
        normalize(&text, &d),
        "Parsing file <TMP>/tlc-<N>/Naturals.tla (jar:file:<JAR>!/tla2sany/StandardModules/Naturals.tla)\n\
         Parsing file <TMP>/<N>/Inner.tla (<DIR>/Mono.tla)\n\
         Progress(4) at <TIME>: 4 states generated (<N> s/min), 4 distinct states found (<N> ds/min), 0 states left on queue.\n\
         Finished in <DUR> at (<TIME>)\n\
           calculated (optimistic):  val = <P>\n\
         \n\
         Starting... (<TIME>)"
    );
}

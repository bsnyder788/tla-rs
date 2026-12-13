//! Byte-for-byte comparison of the TLATeX port against outputs of
//! `java -cp tla2tools.jar tla2tex.TLA|TeX`, checked in under
//! `tests/fixtures/<case>/` (regenerate with
//! `python3 scripts/compare_tla2tex.py --write-fixtures`).
//!
//! Each case holds `cmd` (main class, then one argument per line; `@FAKE@`
//! stands for `scripts/tla2tex_fake_latex.sh`, a stand-in for latex, so no
//! TeX installation is needed), `input/` (files copied into the working
//! directory), optionally `dirs` (subdirectories created first, one per
//! line), `expected/` (every file Java created or changed, subdirectories
//! included), and
//! Java's `stdout.txt` (minus the timing line), `stderr.txt` (first line
//! only) and `exit` status.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

fn manifest() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn snapshot(dir: &Path, out: &mut BTreeMap<String, Vec<u8>>) {
    snapshot_rec(dir, "", out);
}

fn snapshot_rec(dir: &Path, prefix: &str, out: &mut BTreeMap<String, Vec<u8>>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        let name = format!("{}{}", prefix, e.file_name().to_string_lossy());
        if p.is_file() {
            out.insert(name, std::fs::read(&p).unwrap());
        } else if p.is_dir() {
            snapshot_rec(&p, &format!("{}/", name), out);
        }
    }
}

fn run_fixture(binary: &Path, name: &str) {
    let fdir = manifest().join("tests/fixtures").join(name);
    let fake = manifest().join("../../scripts/tla2tex_fake_latex.sh");
    let fake = fake.canonicalize().expect("scripts/tla2tex_fake_latex.sh");
    let cmd = std::fs::read_to_string(fdir.join("cmd")).unwrap();
    let mut lines = cmd.lines();
    let class = lines.next().unwrap().to_string();
    let args: Vec<String> = lines
        .map(|a| {
            if a == "@FAKE@" {
                fake.to_string_lossy().into_owned()
            } else {
                a.to_string()
            }
        })
        .collect();

    let tmp = std::env::temp_dir().join(format!("tla2tex-fixture-{}-{}", name, std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let mut expected = BTreeMap::new();
    snapshot(&fdir.join("input"), &mut expected);
    for (f, data) in &expected {
        std::fs::write(tmp.join(f), data).unwrap();
    }
    if let Ok(dirs) = std::fs::read_to_string(fdir.join("dirs")) {
        for d in dirs.lines() {
            std::fs::create_dir_all(tmp.join(d)).unwrap();
        }
    }
    snapshot(&fdir.join("expected"), &mut expected);

    let out = Command::new(binary)
        .arg(&class)
        .args(&args)
        .current_dir(&tmp)
        .output()
        .expect("run tla2tex");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stdout: Vec<&str> = stdout
        .lines()
        .filter(|l| !(l.starts_with("Total execution time: ") && l.ends_with(" seconds")))
        .collect();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stderr: Vec<&str> = stderr
        .lines()
        .filter(|l| !l.starts_with('\t'))
        .take(1)
        .collect();

    let mut actual = BTreeMap::new();
    snapshot(&tmp, &mut actual);
    let _ = std::fs::remove_dir_all(&tmp);

    let want_out = std::fs::read_to_string(fdir.join("stdout.txt")).unwrap();
    assert_eq!(stdout.join("\n") + "\n", want_out, "{}: stdout", name);
    let want_err = std::fs::read_to_string(fdir.join("stderr.txt")).unwrap();
    assert_eq!(stderr.join("\n") + "\n", want_err, "{}: stderr", name);
    let want_exit: i32 = std::fs::read_to_string(fdir.join("exit"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    assert_eq!(out.status.code(), Some(want_exit), "{}: exit status", name);

    let names: Vec<&String> = actual.keys().collect();
    let want_names: Vec<&String> = expected.keys().collect();
    assert_eq!(
        names, want_names,
        "{}: files in the working directory",
        name
    );
    for (f, data) in &expected {
        let got = &actual[f];
        if got != data {
            let g = String::from_utf8_lossy(got);
            let w = String::from_utf8_lossy(data);
            let (gl, wl): (Vec<&str>, Vec<&str>) = (g.lines().collect(), w.lines().collect());
            let i = (0..gl.len().min(wl.len()))
                .find(|&i| gl[i] != wl[i])
                .unwrap_or(gl.len().min(wl.len()));
            panic!(
                "{}: {} differs from Java's at line {}:\n  java: {:?}\n  rust: {:?}",
                name,
                f,
                i + 1,
                wl.get(i),
                gl.get(i)
            );
        }
    }
}

macro_rules! fixtures {
    ($($name:ident),* $(,)?) => {
        $(
            #[test]
            #[allow(non_snake_case)]
            fn $name() {
                run_fixture(Path::new(env!("CARGO_BIN_EXE_tla2tex")), stringify!($name));
            }
        )*
    };
}

fixtures!(
    default_pcal_psyntax,
    shade_number_pcal,
    noPcalShade,
    showcase_default,
    showcase_tlaOut_alignOut,
    showcase_shade_ps,
    showcase_style_opts,
    dekker_number,
    tex_envs,
    error_lexeme,
    error_cli,
    help,
    metadir_copy_error,
    metadir_tex,
);

/// Every fixture directory is exercised by a test above.
#[test]
fn all_fixtures_listed() {
    let src = std::fs::read_to_string(manifest().join("tests/java_fixtures.rs")).unwrap();
    for e in std::fs::read_dir(manifest().join("tests/fixtures"))
        .unwrap()
        .flatten()
    {
        let n = e.file_name().to_string_lossy().into_owned();
        assert!(
            src.contains(&format!("    {},\n", n)),
            "fixture {} has no test",
            n
        );
    }
}

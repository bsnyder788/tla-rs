//! Parse every `.tla` file of the Java test models (the copy in
//! `crates/tlc/tests/test-model`) and the SANY semantic corpora: all must be
//! accepted by the parser except the files SANY's parser rejects.

use std::path::{Path, PathBuf};

/// test-model files that SANY rejects at parse time (none of them is used by
/// a Java test):
/// * `pcal/bug-05-12-10.tla`: module name `bug-05-12-10` is not an identifier.
/// * `suite/test30-true.tla`: `MCSeq(a) = {a}` (`=` instead of `==`).
/// * `suite/test49b.tla`, `suite/test49c.tla`: `\mod` is not an operator
///   (lexed as `\` followed by `mod`).
pub const SANY_REJECTS: &[&str] = &[
    "pcal/bug-05-12-10.tla",
    "suite/test30-true.tla",
    "suite/test49b.tla",
    "suite/test49c.tla",
];

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap().flatten() {
        let p = e.path();
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().map(|x| x == "tla").unwrap_or(false) {
            out.push(p);
        }
    }
}

fn check_dir(dir: &Path, rejects: &[&str]) -> usize {
    let mut files = vec![];
    walk(dir, &mut files);
    files.sort();
    let mut bad = vec![];
    for f in &files {
        let rel = f
            .strip_prefix(dir)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let src = match std::fs::read(f) {
            Ok(b) => String::from_utf8_lossy(&b).into_owned(),
            Err(_) => continue,
        };
        let r = tla_front::parse_source(&src, &f.display().to_string());
        let expect_ok = !rejects.contains(&rel.as_str());
        if r.is_ok() != expect_ok {
            bad.push(format!(
                "{}: {}",
                rel,
                r.err()
                    .map(|e| e.to_string())
                    .unwrap_or_else(|| "accepted".into())
            ));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    files.len()
}

#[test]
fn test_model_parses() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tlc/tests/test-model");
    if !dir.exists() {
        eprintln!("skipping: {} not found", dir.display());
        return;
    }
    let n = check_dir(&dir, SANY_REJECTS);
    assert!(n > 600, "only {} files", n);
}

#[test]
fn semantic_corpora_parse() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/semantic");
    let n = check_dir(&dir, &[]);
    assert!(n > 100);
}

#[test]
fn standard_modules_parse() {
    for (n, src) in tla_front::STANDARD_MODULES {
        tla_front::parse_source(src, n).unwrap_or_else(|e| panic!("{}: {}", n, e));
    }
}

//! Port of `test/tla2sany/parser/TlaPlusSyntaxCorpusTests.java`.
//!
//! The corpus (`tests/corpus/**/*.txt`, copied from
//! `test/tla2sany/corpus`) comes from tree-sitter-tlaplus. SANY's test
//! translates SANY's syntax tree to the tree-sitter format and compares the
//! full tree; here we check acceptance/rejection (tests tagged `:error` must be
//! rejected, all others accepted), including SANY's list of known
//! deviations which are expected to behave the opposite way.

use std::path::{Path, PathBuf};

struct CorpusTest {
    #[allow(dead_code)]
    file: PathBuf,
    name: String,
    attrs: Vec<String>,
    input: String,
}

fn is_header(l: &str) -> bool {
    let t = l.trim_end_matches('\r');
    t.len() > 6
        && t.ends_with("|||")
        && t[..t.len() - 3].chars().all(|c| c == '=')
        && t.len() - 3 >= 3
}
fn is_sep(l: &str) -> bool {
    let t = l.trim_end_matches('\r');
    t.len() > 6
        && t.ends_with("|||")
        && t[..t.len() - 3].chars().all(|c| c == '-')
        && t.len() - 3 >= 3
}

fn parse_corpus(path: &Path) -> Vec<CorpusTest> {
    let text = std::fs::read_to_string(path).unwrap();
    let lines: Vec<&str> = text.split('\n').collect();
    let mut out = vec![];
    let mut i = 0;
    while i < lines.len() {
        if !is_header(lines[i]) {
            i += 1;
            continue;
        }
        i += 1;
        let mut header = vec![];
        while i < lines.len() && !is_header(lines[i]) {
            header.push(lines[i].trim_end_matches('\r'));
            i += 1;
        }
        i += 1;
        let mut input = String::new();
        while i < lines.len() && !is_sep(lines[i]) {
            input.push_str(lines[i]);
            input.push('\n');
            i += 1;
        }
        let name = header
            .iter()
            .take_while(|l| !l.starts_with(':'))
            .cloned()
            .collect::<Vec<_>>()
            .join("\n");
        let attrs = header
            .iter()
            .filter(|l| l.starts_with(':'))
            .map(|l| l[1..].trim().to_lowercase())
            .collect();
        out.push(CorpusTest {
            file: path.to_path_buf(),
            name: name.trim().to_string(),
            attrs,
            input,
        });
    }
    out
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap().flatten() {
        let p = e.path();
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().map(|x| x == "txt").unwrap_or(false) {
            out.push(p);
        }
    }
}

/// `SyntaxCorpusRunner.expectFailures(...)` in TlaPlusSyntaxCorpusTests.
const EXPECTED_FAILURES: &[&str] = &[
    "Cartesian Product as Parameter",
    "Invalid Use of LOCAL in LET/IN",
    "Invalid Use of LOCAL in Proof",
    "Step Expression Requiring Lookahead",
    "String with comment start",
    "Nonfix Minus (GH tlaplus/tlaplus #GH884)",
    "Nonfix Submodule Excl (GH tlaplus/tlaplus #GH884)",
    "Nonfix Double Exclamation Operator (GH TSTLA #GH97, GH tlaplus/tlaplus #884)",
    "Label with Subexpression Prefix (GH tlaplus/tlaplus #885)",
    "Empty Tuple Quantification (GH tlaplus/tlaplus #888)",
    "Negative Prefix Op on RHS of Infix (GH tlaplus/tlaplus #893)",
    "Mistaken Set Filter Tuples Test",
];

#[test]
fn syntax_corpus() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let mut files = vec![];
    walk(&dir, &mut files);
    files.sort();
    let mut n = 0;
    let mut bad = vec![];
    for f in &files {
        for t in parse_corpus(f) {
            if t.attrs.iter().any(|a| a == "skip") {
                continue;
            }
            n += 1;
            let is_error = t.attrs.iter().any(|a| a == "error");
            let expect_fail = EXPECTED_FAILURES
                .iter()
                .any(|x| x.eq_ignore_ascii_case(&t.name));
            let accepted = tla_front::parse_source(&t.input, "Test.tla");
            // SANY's behaviour: error tests are rejected, others accepted;
            // known deviations behave the other way.
            let sany_accepts = is_error == expect_fail;
            if accepted.is_ok() != sany_accepts {
                bad.push(format!(
                    "{} / {}: SANY {} but we {}{}",
                    f.file_name().unwrap().to_string_lossy(),
                    t.name,
                    if sany_accepts { "accepts" } else { "rejects" },
                    if accepted.is_ok() { "accept" } else { "reject" },
                    match &accepted {
                        Err(e) => format!(" ({})", e.msg.replace('\n', " ")),
                        Ok(_) => String::new(),
                    }
                ));
            }
        }
    }
    assert!(n > 150, "found only {} corpus tests", n);
    assert!(
        bad.is_empty(),
        "{} of {} corpus tests mismatch:\n{}",
        bad.len(),
        n,
        bad.join("\n")
    );
}

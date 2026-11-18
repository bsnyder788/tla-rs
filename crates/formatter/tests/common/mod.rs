//! Port of `test/formatter/Utils.java` (and `LexiconTest`): assertions on
//! formatted specs.
#![allow(dead_code)]

use formatter::compare::compare_trees;
use formatter::config::{FormatConfig, DEFAULT_INDENT_SIZE};
use formatter::st::Tree;
use formatter::TlaPlusFormatter;
use std::path::{Path, PathBuf};

fn n(s: &str) -> String {
    s.replace("\r\n", "\n")
}

/// `new TLAPlusFormatter(spec, config)` (verification on).
pub fn fmt(spec: &str, cfg: &FormatConfig) -> TlaPlusFormatter {
    TlaPlusFormatter::from_string(spec, cfg, true).unwrap_or_else(|e| panic!("{}", e))
}

/// `new TLAPlusFormatter(spec)`.
pub fn fmt_default(spec: &str) -> TlaPlusFormatter {
    fmt(spec, &FormatConfig::default())
}

/// `Utils.assertAstEquals`.
pub fn assert_ast_equals(a: &Tree, b: &Tree) {
    let r = compare_trees(a, b);
    assert!(r.is_match(), "{}", r.format_diagnostic());
}

/// `Utils.idempotency`.
pub fn idempotency(spec: &str) {
    let f1 = fmt_default(spec);
    let out1 = f1.output().to_string();
    let f2 = fmt_default(&out1);
    assert_eq!(n(&out1), n(f2.output()), "Formatter should be idempotent");
    assert_ast_equals(&f1.root, &f2.root);
}

/// `Utils.assertUnchanged`.
pub fn assert_unchanged(spec: &str) {
    let f = fmt_default(spec);
    assert_eq!(n(spec), n(f.output()));
    idempotency(spec);
}

/// `Utils.assertSpecEquals(expected, input, config)`.
pub fn assert_spec_equals_cfg(expected: &str, input: &str, cfg: &FormatConfig) {
    let f = fmt(input, cfg);
    assert_eq!(
        n(expected),
        n(f.output()),
        "Formatted output does not match expected output"
    );
    idempotency(input);
}

/// `Utils.assertSpecEquals(expected, input)`.
pub fn assert_spec_equals(expected: &str, input: &str) {
    assert_spec_equals_cfg(expected, input, &FormatConfig::default());
}

/// `Utils.assertSpecEquals(expected, input, lineWidth)`.
pub fn assert_spec_equals_width(expected: &str, input: &str, line_width: i32) {
    let cfg = FormatConfig::new(line_width, DEFAULT_INDENT_SIZE).unwrap();
    assert_spec_equals_cfg(expected, input, &cfg);
}

/// `Utils.assertSpecUnchanged`.
pub fn assert_spec_unchanged(input: &str) {
    assert_spec_equals(input, input);
}

/// The test resources (`test-resources/formatter`).
pub fn resources() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("resources")
}

/// `LexiconTest.testSpecFiles`: format `inputs/<name>.tla` and compare with
/// `outputs/<name>.tla`; the expected output must parse to the same tree and
/// format to itself.
pub fn test_spec_files(name: &str) {
    let input = resources().join("inputs").join(format!("{}.tla", name));
    assert!(input.exists(), "Resource file not found");
    let cfg = FormatConfig::new(80, 2).unwrap();
    let f = TlaPlusFormatter::from_file(&input, &cfg, true).unwrap_or_else(|e| panic!("{}", e));
    let actual = f.output().to_string();
    let output = resources().join("outputs").join(format!("{}.tla", name));
    assert!(output.exists(), "Resource file not found");
    let expected = std::fs::read_to_string(&output).unwrap();
    assert_eq!(
        n(&expected),
        n(&actual),
        "Formatted output does not match expected output({}).",
        output.display()
    );
    let f2 = TlaPlusFormatter::from_file(&output, &FormatConfig::default(), true)
        .unwrap_or_else(|e| panic!("{}: {}", actual, e));
    assert_ast_equals(&f.root, &f2.root);
    assert_eq!(
        n(&expected),
        n(f2.output()),
        "Second formatted output does not match expected output"
    );
}

/// The directory with `TLAPS.tla` (test-model/VoteProof), used as the
/// library path (`-DTLA-Library`) by the tests that EXTEND TLAPS.
pub fn tlaps_library() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("tlc")
        .join("tests")
        .join("test-model")
        .join("VoteProof")
}

/// Java's `System.getProperty("TLA-Library", getenv("TLA_LIBRARY"))` is
/// non-empty (the `assumeTlapsAvailable` guard).
pub fn tla_library_set() -> bool {
    std::env::var("TLA_LIBRARY").map_or(false, |v| !v.is_empty())
}

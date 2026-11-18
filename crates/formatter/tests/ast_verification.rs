//! Hand port of `test/formatter/AstVerificationTest.java`.
mod common;
use formatter::cli::main_wrapper_io;
use formatter::compare::{compare_trees, AstResult};
use formatter::{FormatConfig, FormatError, TlaPlusFormatter};
use std::path::PathBuf;

const SIMPLE_SPEC: &str = "---- MODULE Spec ----\nVARIABLE x\nInit == x = 0\n====\n";

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("fmt-astverify-{}-{}", tag, std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Java: `formatter.AstVerificationTest#testVerificationEnabledByDefault`
#[test]
fn test_verification_enabled_by_default() {
    // Default constructor enables verification — should succeed on valid spec
    let f = TlaPlusFormatter::from_str_default(SIMPLE_SPEC).unwrap();
    assert!(!f.output().is_empty());
}

/// Java: `formatter.AstVerificationTest#testVerificationCanBeExplicitlyEnabled`
#[test]
fn test_verification_can_be_explicitly_enabled() {
    let f = TlaPlusFormatter::from_string(SIMPLE_SPEC, &FormatConfig::default(), true).unwrap();
    assert!(!f.output().is_empty());
}

/// Java: `formatter.AstVerificationTest#testVerificationCanBeSkipped`
#[test]
fn test_verification_can_be_skipped() {
    let f = TlaPlusFormatter::from_string(SIMPLE_SPEC, &FormatConfig::default(), false).unwrap();
    assert!(!f.output().is_empty());
}

/// Java: `formatter.AstVerificationTest#testAstComparatorMatchingTrees`
#[test]
fn test_ast_comparator_matching_trees() {
    let f1 = TlaPlusFormatter::from_string(SIMPLE_SPEC, &FormatConfig::default(), false).unwrap();
    let f2 = TlaPlusFormatter::from_string(f1.output(), &FormatConfig::default(), false).unwrap();
    let result = compare_trees(&f1.root, &f2.root);
    assert!(result.is_match());
    assert_eq!("ASTs match.", result.format_diagnostic());
}

/// Java: `formatter.AstVerificationTest#testAstComparatorResultContainsNodePath`
#[test]
fn test_ast_comparator_result_contains_node_path() {
    // Two different specs produce different ASTs
    let spec1 = "---- MODULE Spec ----\nVARIABLE x\n====\n";
    let spec2 = "---- MODULE Spec ----\nVARIABLES x, y\n====\n";
    let f1 = TlaPlusFormatter::from_string(spec1, &FormatConfig::default(), false).unwrap();
    let f2 = TlaPlusFormatter::from_string(spec2, &FormatConfig::default(), false).unwrap();
    let result = compare_trees(&f1.root, &f2.root);
    assert!(!result.is_match());
    assert!(result.description().is_some());
    assert!(
        !result.node_path().is_empty(),
        "Node path should not be empty on mismatch"
    );
    let diagnostic = result.format_diagnostic();
    assert!(diagnostic.contains("AST verification failed"));
    assert!(diagnostic.contains("Node path:"));
}

/// Java: `formatter.AstVerificationTest#testAstVerificationExceptionContainsResult`
#[test]
fn test_ast_verification_exception_contains_result() {
    let fail_result = AstResult::failure("test failure");
    let ex = FormatError::AstVerification(fail_result.clone());
    match &ex {
        FormatError::AstVerification(r) => assert_eq!(&fail_result, r),
        _ => unreachable!(),
    }
    assert!(ex.message().contains("test failure"));
}

fn run_cli(args: &[String]) -> (i32, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code =
        main_wrapper_io(args, &mut out, &mut err).unwrap_or_else(|u| panic!("{}", u.report()));
    (code, String::from_utf8_lossy(&out).into_owned())
}

/// Java: `formatter.AstVerificationTest#testSkipAstVerificationFlag`
#[test]
fn test_skip_ast_verification_flag() {
    let dir = temp_dir("skip");
    let input = dir.join("TestModule.tla");
    std::fs::write(
        &input,
        "---- MODULE TestModule ----\nVARIABLE x\n====================",
    )
    .unwrap();
    let (code, stdout) = run_cli(&[
        "--skip-ast-verification".into(),
        input.display().to_string(),
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        0, code,
        "Exit code should be 0 with --skip-ast-verification"
    );
    assert!(
        stdout.contains("MODULE TestModule"),
        "Should produce formatted output"
    );
}

/// Java: `formatter.AstVerificationTest#testDefaultVerificationSucceedsViaCli`
#[test]
fn test_default_verification_succeeds_via_cli() {
    let dir = temp_dir("default");
    let input = dir.join("TestModule.tla");
    std::fs::write(
        &input,
        "---- MODULE TestModule ----\nVARIABLE x\n====================",
    )
    .unwrap();
    // No --skip-ast-verification flag -- verification is enabled by default
    let (code, stdout) = run_cli(&[input.display().to_string()]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(0, code, "Exit code should be 0 when verification passes");
    assert!(
        stdout.contains("MODULE TestModule"),
        "Should produce formatted output"
    );
}

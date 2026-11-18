//! Hand port of `test/formatter/MainTest.java` (`formatter.Main.mainWrapper`).
use formatter::cli::main_wrapper_io;
use std::path::PathBuf;

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("fmt-main-{}-{}", tag, std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn run(args: &[String]) -> i32 {
    let mut out = Vec::new();
    let mut err = Vec::new();
    main_wrapper_io(args, &mut out, &mut err).unwrap_or_else(|u| panic!("{}", u.report()))
}

/// Java: `formatter.MainTest#testMainWithValidInput`
#[test]
fn test_main_with_valid_input() {
    let dir = temp_dir("valid");
    let input = dir.join("TestModule.tla");
    std::fs::write(
        &input,
        "---- MODULE TestModule ----\nVARIABLE x\n====================",
    )
    .unwrap();
    let output = dir.join("output.tla");
    let code = run(&[input.display().to_string(), output.display().to_string()]);
    assert!(output.exists(), "Output file should be created");
    let content = std::fs::read_to_string(&output).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let expected = "---- MODULE TestModule ----\nVARIABLE x\n====================";
    assert_eq!(
        expected.replace("\r\n", "\n"),
        content.replace("\r\n", "\n"),
        "Output content should match expected formatted content"
    );
    assert_eq!(0, code, "Exit code should be 0 for successful execution");
}

/// Java: `formatter.MainTest#testMainWithInvalidArguments`
#[test]
fn test_main_with_invalid_arguments() {
    assert_eq!(1, run(&[]), "Exit code should be 1 for invalid arguments");
}

/// Java: `formatter.MainTest#testMainWithNonExistentInputFile`
#[test]
fn test_main_with_non_existent_input_file() {
    let code = run(&["nonexistent.tla".into(), "output.tla".into()]);
    assert_eq!(1, code, "Exit code should be 1 for non-existent input file");
}

/// Java: `formatter.MainTest#testMainWithVerbosityOption`
#[test]
fn test_main_with_verbosity_option() {
    let dir = temp_dir("verbosity");
    let input = dir.join("TestModule.tla");
    std::fs::write(
        &input,
        "---- MODULE TestModule ----\nVARIABLE x\n====================",
    )
    .unwrap();
    let output = dir.join("output.tla");
    let code = run(&[
        "-v".into(),
        "DEBUG".into(),
        input.display().to_string(),
        output.display().to_string(),
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(0, code, "Exit code should be 0 for valid arguments");
}

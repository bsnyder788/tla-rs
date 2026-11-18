//! Ports of the SANY driver and output tests:
//! `test/tla2sany/drivers/WarningControlTest.java`,
//! `test/tla2sany/drivers/Bug156TEStackOverflowTest.java` and
//! `test/tla2sany/output/TestSanyOutputFormatting.java`.
//!
//! `SANY.parse` / `SANY.SANYmain0` are `tla_front::sany::{parse, sany_main0}`;
//! `ToolIO.out`/`ToolIO.err` (a `TestPrintStream` in the Java tests) are the
//! two writers `sany_main0` gets, and `SANYExitException` is its error.

use std::collections::HashSet;
use std::path::PathBuf;
use tla_front::sany::{
    self, LogLevel, RecordedSanyOutput, SanyExitCode, SanyExitException, SanyOutput, SanySettings,
    SimpleSanyOutput, SpecObj, LINE_SEPARATOR,
};

fn dir(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel)
}

// ------------------------------------------------------- WarningControlTest

/// The fixture spec `W4802_Pre_Test.tla` triggers warning 4802
/// (RECORD_CONSTRUCTOR_FIELD_NAME_CLASH): it defines `Foo == TRUE` and then
/// constructs `[Foo |-> 42]`.
fn test_spec_dir() -> PathBuf {
    dir("tests/semantic/error_corpus")
}

fn test_spec_path() -> String {
    test_spec_dir()
        .join("W4802_Pre_Test.tla")
        .display()
        .to_string()
}

const CODE_4802: u32 = 4802;

fn spec() -> SpecObj {
    SpecObj::new(&test_spec_path(), Some(vec![test_spec_dir()]))
}

fn codes(c: &[u32]) -> HashSet<u32> {
    c.iter().copied().collect()
}

/// `SANY.SANYmain0(args)` with `ToolIO.out` and `ToolIO.err` both captured
/// (the Java tests set both to the same `TestPrintStream`).
fn sany_main0(args: &[&str]) -> (Result<(), SanyExitException>, String) {
    let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    let mut out: Vec<u8> = vec![];
    let mut err: Vec<u8> = vec![];
    let r = sany::sany_main0(&args, &mut out, &mut err);
    out.extend(err);
    (r, String::from_utf8(out).unwrap())
}

/// Baseline: with default settings the warning fires and SANY succeeds.
/// Java: `tla2sany.drivers.WarningControlTest#testWarningAppearsWithDefaultSettings`
#[test]
fn test_warning_appears_with_default_settings() {
    let mut out = RecordedSanyOutput::new(LogLevel::Warning);
    let mut spec = spec();
    let result = sany::parse(&mut spec, &mut out, &SanySettings::default_settings());
    assert_eq!(SanyExitCode::Ok, result);
    assert!(
        out.messages()
            .iter()
            .any(|m| m.level == LogLevel::Warning && m.text.contains("Foo")),
        "Expected field-name-clash warning in output"
    );
}

/// Suppressing code 4802 via `SanySettings.suppressedCodes` silences the
/// warning and SANY still succeeds.
/// Java: `tla2sany.drivers.WarningControlTest#testSuppressMessagesViaSettings`
#[test]
fn test_suppress_messages_via_settings() {
    let mut out = RecordedSanyOutput::new(LogLevel::Warning);
    let mut spec = spec();
    let settings = SanySettings::new(true, true, true, true, codes(&[CODE_4802]), codes(&[]));
    let result = sany::parse(&mut spec, &mut out, &settings);
    assert_eq!(SanyExitCode::Ok, result);
    assert!(
        !out.messages().iter().any(|m| m.level == LogLevel::Warning),
        "Expected no warnings in output when code is suppressed"
    );
}

/// Elevating code 4802 via `SanySettings.messagesAsErrorCodes` causes
/// SEMANTIC_ANALYSIS_OR_LEVEL_CHECKING_FAILURE and emits a "Warning treated
/// as error" message at ERROR level.
/// Java: `tla2sany.drivers.WarningControlTest#testMessagesAsErrorsViaSettings`
#[test]
fn test_messages_as_errors_via_settings() {
    let mut out = RecordedSanyOutput::new(LogLevel::Warning);
    let mut spec = spec();
    let settings = SanySettings::with_strict_error_codes(
        true, // doStrictErrorCodes
        true,
        true,
        true,
        true,
        codes(&[]),
        codes(&[CODE_4802]),
    );
    let result = sany::parse(&mut spec, &mut out, &settings);
    assert_eq!(SanyExitCode::SemanticAnalysisOrLevelCheckingFailure, result);
    assert!(
        out.messages()
            .iter()
            .any(|m| m.level == LogLevel::Error && m.text.contains("Warning treated as error")),
        "Expected 'Warning treated as error' message at ERROR level"
    );
}

/// `-suppressMessages 4802` silences the warning; SANY exits cleanly even
/// with `-error-codes`.
/// Java: `tla2sany.drivers.WarningControlTest#testCLISuppressMessagesSilencesWarning`
#[test]
fn test_cli_suppress_messages_silences_warning() {
    let path = test_spec_path();
    let (r, out) = sany_main0(&["-suppressMessages", "4802", "-error-codes", &path]);
    assert_eq!(Ok(()), r, "{}", out);
    assert!(!out.contains("field name"), "{}", out);
}

/// `-messagesAsErrors 4802` causes a SANYExitException with code
/// SEMANTIC_ANALYSIS_OR_LEVEL_CHECKING_FAILURE and prints "Warning treated
/// as error".
/// Java: `tla2sany.drivers.WarningControlTest#testCLIMessagesAsErrorsCausesFailure`
#[test]
fn test_cli_messages_as_errors_causes_failure() {
    let path = test_spec_path();
    let (r, out) = sany_main0(&["-messagesAsErrors", "4802", "-error-codes", &path]);
    let e = r.expect_err("Expected SANYExitException for elevated warning");
    assert_eq!(
        SanyExitCode::SemanticAnalysisOrLevelCheckingFailure,
        e.exit_code
    );
    assert!(out.contains("Warning treated as error"), "{}", out);
}

/// A comma-separated list of codes works; both codes must be valid SANY
/// codes (4800 and 4802).
/// Java: `tla2sany.drivers.WarningControlTest#testCLIMultipleCodesSuppressed`
#[test]
fn test_cli_multiple_codes_suppressed() {
    let path = test_spec_path();
    let (r, out) = sany_main0(&["-suppressMessages", "4800,4802", "-error-codes", &path]);
    assert_eq!(Ok(()), r, "{}", out);
    assert!(!out.contains("field name"), "{}", out);
}

/// An unknown code in `-suppressMessages` causes an error exit and reports
/// "unknown message code".
/// Java: `tla2sany.drivers.WarningControlTest#testCLIUnknownCodeInSuppressMessages`
#[test]
fn test_cli_unknown_code_in_suppress_messages() {
    let path = test_spec_path();
    let (r, out) = sany_main0(&["-suppressMessages", "9999", &path]);
    let e = r.expect_err("Expected SANYExitException for unknown code");
    assert_eq!(SanyExitCode::Error, e.exit_code);
    assert!(out.contains("unknown message code"), "{}", out);
}

/// An unknown code in `-messagesAsErrors` causes an error exit and reports
/// "unknown message code".
/// Java: `tla2sany.drivers.WarningControlTest#testCLIUnknownCodeInMessagesAsErrors`
#[test]
fn test_cli_unknown_code_in_messages_as_errors() {
    let path = test_spec_path();
    let (r, out) = sany_main0(&["-messagesAsErrors", "9999", &path]);
    let e = r.expect_err("Expected SANYExitException for unknown code");
    assert_eq!(SanyExitCode::Error, e.exit_code);
    assert!(out.contains("unknown message code"), "{}", out);
}

/// `-suppressMessages` with no following argument reports an error.
/// Java: `tla2sany.drivers.WarningControlTest#testCLISuppressMessagesMissingArgument`
#[test]
fn test_cli_suppress_messages_missing_argument() {
    let (r, _) = sany_main0(&["-suppressMessages"]);
    let e = r.expect_err("Expected SANYExitException when argument is missing");
    assert_eq!(SanyExitCode::Error, e.exit_code);
}

/// `-messagesAsErrors` with no following argument reports an error.
/// Java: `tla2sany.drivers.WarningControlTest#testCLIMessagesAsErrorsMissingArgument`
#[test]
fn test_cli_messages_as_errors_missing_argument() {
    let (r, _) = sany_main0(&["-messagesAsErrors"]);
    let e = r.expect_err("Expected SANYExitException when argument is missing");
    assert_eq!(SanyExitCode::Error, e.exit_code);
}

/// Passing the same code to both -suppressMessages and -messagesAsErrors
/// causes an error exit and reports "overlap for codes".
/// Java: `tla2sany.drivers.WarningControlTest#testCLIOverlapBetweenSuppressMessagesAndMessagesAsErrors`
#[test]
fn test_cli_overlap_between_suppress_messages_and_messages_as_errors() {
    let path = test_spec_path();
    let (r, out) = sany_main0(&[
        "-suppressMessages",
        "4800",
        "-messagesAsErrors",
        "4800",
        &path,
    ]);
    let e = r.expect_err("Expected SANYExitException for overlap");
    assert_eq!(SanyExitCode::Error, e.exit_code);
    assert!(
        out.contains("codes were set to both -suppressMessages and -messagesAsErrors"),
        "{}",
        out
    );
}

/// Passing an error-level code (4200 = SYMBOL_UNDEFINED) to
/// `-suppressMessages` is rejected with an error and a message indicating
/// the code is not suppressable.
/// Java: `tla2sany.drivers.WarningControlTest#testCLIErrorLevelCodeInSuppressMessages`
#[test]
fn test_cli_error_level_code_in_suppress_messages() {
    let path = test_spec_path();
    let (r, out) = sany_main0(&["-suppressMessages", "4200", &path]);
    let e = r.expect_err("Expected SANYExitException for non-suppressable code");
    assert_eq!(SanyExitCode::Error, e.exit_code);
    assert!(out.contains("cannot be suppressed"), "{}", out);
}

// ------------------------------------------------ Bug156TEStackOverflowTest

/// Java's setUp creates the `SpecObj` for `test-model/Bug156/TE.tla` and
/// calls `SANY.frontEndInitialize()`; the test body is commented out
/// ("uncomment if bug 156 has been fixed": it would parse the spec and fail
/// on a `StackOverflowError`), so the test asserts nothing. The parse could
/// not succeed anyway: `TE.tla` extends `FindOpWithoutPrint`, which is not
/// in `test-model/Bug156` (Java and Rust both report "Cannot find source
/// file for module FindOpWithoutPrint imported in module TE.").
/// Java: `tla2sany.drivers.Bug156TEStackOverflowTest#testFrontEndParse`
#[test]
fn test_front_end_parse() {
    // setUp
    let tm = dir("../tlc/tests/test-model/Bug156");
    let spec = SpecObj::new(&tm.join("TE.tla").display().to_string(), None);
    // testFrontEndParse: the body is commented out in Java.
    assert_eq!(0, spec.error_level);
}

// ------------------------------------------------- TestSanyOutputFormatting

/// Logs one message with no arguments and returns what was written.
fn log(message: &str) -> String {
    let mut log = SimpleSanyOutput::new(Vec::<u8>::new(), LogLevel::Info);
    log.log(LogLevel::Error, message);
    String::from_utf8(log.into_inner()).unwrap()
}

/// A percent sign in a message logged without arguments is not the start
/// of a format specifier, whether or not it happens to form a valid one.
/// Java: `tla2sany.output.TestSanyOutputFormatting#testPercentSignInMessageWithoutArguments`
#[test]
fn test_percent_sign_in_message_without_arguments() {
    assert_eq!(
        format!(
            "Couldn't resolve infix operator symbol `%'.{}",
            LINE_SEPARATOR
        ),
        log("Couldn't resolve infix operator symbol `%'.")
    );
    assert_eq!(
        format!(
            "Couldn't resolve infix operator symbol `%%'.{}",
            LINE_SEPARATOR
        ),
        log("Couldn't resolve infix operator symbol `%%'.")
    );
}

/// Callers that do supply arguments still get them interpolated.
/// Java: `tla2sany.output.TestSanyOutputFormatting#testArgumentsAreStillInterpolated`
#[test]
fn test_arguments_are_still_interpolated() {
    let mut log = SimpleSanyOutput::new(Vec::<u8>::new(), LogLevel::Info);
    log.log_args(
        LogLevel::Error,
        "Parsing module %s in file %s",
        &[&"Test", &"Test.tla"],
    );
    assert_eq!(
        format!("Parsing module Test in file Test.tla{}", LINE_SEPARATOR),
        String::from_utf8(log.into_inner()).unwrap()
    );
}

/// The parser reports its errors by passing them to `SanyOutput.log` as the
/// message, so a spec whose parse error has to mention the % operator must
/// still get its error reported.
/// Java: `tla2sany.output.TestSanyOutputFormatting#testParseErrorMentioningPercentOperator`
#[test]
fn test_parse_error_mentioning_percent_operator() {
    let module = "---- MODULE Test ----\nop == % 1\n====\n";
    let mut log = SimpleSanyOutput::new(Vec::<u8>::new(), LogLevel::Info);
    // new TLAplusParser(log, bytes).parse()
    assert!(sany::parse_module_text(&mut log, module, "Test.tla").is_none());
    let actual = String::from_utf8(log.into_inner()).unwrap();
    assert!(actual.contains("token \"%\""), "{}", actual);
}

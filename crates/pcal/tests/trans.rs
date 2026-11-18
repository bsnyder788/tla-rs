//! Ports of the PlusCal translator unit tests (`test/pcal/*.java`) that run
//! `trans.runMe` / `trans.parseAndProcessArguments` and check the status and
//! the messages (`ToolIO.getAllMessages()` in `ToolIO.TOOL` mode, which
//! `pcal::run_tool` returns): AssignmentToUndeclaredVariableTest,
//! CallGotoUnlabeledTest, Github358, MissingBodyInWhileTest,
//! MissingBodyInWithTest, PcalParamsTest and UnhandledInvalidSyntaxTest.
//! (DivergenceTest and OptionalSemicolonTest also run SANY; they are in
//! `crates/tla-front/tests/pcal_sany.rs`.)

use pcal::{params, trans, STATUS_EXIT_WITH_ERRORS, STATUS_OK};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

/// A fresh temporary directory for one test.
fn temp_dir(prefix: &str) -> PathBuf {
    static N: AtomicU32 = AtomicU32::new(0);
    let d = std::env::temp_dir().join(format!(
        "pcal-test-{}-{}-{}",
        prefix,
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// `PCalTest.writeTempFile`: writes `content` to a new `<prefix>*.tla` in
/// a temporary directory and returns its absolute path (the directory is
/// removed by [`Cleanup`]).
fn write_temp_file(prefix: &str, content: &str) -> (String, Cleanup) {
    let d = temp_dir(prefix);
    let p = d.join(format!("{}.tla", prefix));
    std::fs::write(&p, content).unwrap();
    (p.display().to_string(), Cleanup(d))
}

/// Removes a test's temporary directory.
struct Cleanup(PathBuf);

impl Drop for Cleanup {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `trans.runMe(args)` in tool mode: (status, `ToolIO.getAllMessages()`).
fn run_me(args: &[&str]) -> (i32, Vec<String>) {
    let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    let r = pcal::run_tool(&args);
    (r.status, r.messages)
}

/// A copy of `test-model/<file>` in a temporary directory (the translator
/// rewrites the file it translates).
fn test_model_copy(file: &str) -> (String, Cleanup) {
    let src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tlc/tests/test-model")
        .join(file);
    let d = temp_dir(file.trim_end_matches(".tla"));
    let p = d.join(file);
    std::fs::copy(&src, &p).unwrap();
    (p.display().to_string(), Cleanup(d))
}

// ------------------------------------------ AssignmentToUndeclaredVariableTest

fn assert_undeclared(module: &str, expected: &str) {
    let (path, _c) = write_temp_file("AssignmentToUndeclaredVariableTest", module);
    let (status, messages) = run_me(&["-nocfg", &path]);
    assert_eq!(STATUS_EXIT_WITH_ERRORS, status, "{:?}", messages);
    assert!(messages.iter().any(|m| m == expected), "{:?}", messages);
}

/// Java: `pcal.AssignmentToUndeclaredVariableTest#procedure`
#[test]
fn procedure() {
    assert_undeclared(
        "---- MODULE algo ----\n\
         CONSTANT c\n\
         (*\n\
         --algorithm algo {\n  \
         variables v, w;\n    \
         procedure Proc1() \n      \
         {p1 : v := 23;\n            \
         c := 42 }\n \
         {\n  \
         i: call Proc1();\n \
         }\n\
         }*)\n\
         ====",
        "\nUnrecoverable error:\n -- Assignment to undeclared variable c\n    at line 8, column 13.\n",
    );
}

/// Java: `pcal.AssignmentToUndeclaredVariableTest#process`
#[test]
fn process() {
    assert_undeclared(
        "---- MODULE algo ----\n\
         CONSTANT c\n\
         (*\n\
         --algorithm algo {\n  \
         variables v, w;\n  \
         process (proc \\in {1,2})\n    \
         variable loc\n \
         {\n   \
         lbl1: loc := 42;\n   \
         lbl2: v := 23;\n   \
         lbl3: w := 174;\n   \
         lbl4: c := \"fail\";\n \
         }\n\
         }*)\n\
         ====",
        "\nUnrecoverable error:\n -- Assignment to undeclared variable c\n    at line 12, column 10.\n",
    );
}

/// Java: `pcal.AssignmentToUndeclaredVariableTest#multiAssignment`
#[test]
fn multi_assignment() {
    assert_undeclared(
        "---- MODULE algo ----\n\
         CONSTANT c\n\
         (*\n\
         --algorithm algo {\n  \
         variables v, w;\n \
         {\n  \
         v := 42 || w := 23;\n  \
         v := 42 || c := 23;\n \
         }\n\
         }*)\n\
         ====",
        "\nUnrecoverable error:\n -- Assignment to undeclared variable c\n    at line 8, column 11.\n",
    );
}

/// Java: `pcal.AssignmentToUndeclaredVariableTest#macro`
#[test]
fn macro_() {
    assert_undeclared(
        "---- MODULE algo ----\n\
         CONSTANT c\n\
         (*\n\
         --algorithm algo {\n  \
         variables v;\n  \
         macro Mac() { v := \"pmac\";\n c := 42; }\n \
         {\n  \
         Mac();\n \
         }\n\
         }*)\n\
         ====",
        "\nUnrecoverable error:\n -- Assignment to undeclared variable c\n    at line 7, column 2 of macro called at line 9, column 3.\n",
    );
}

/// Java: `pcal.AssignmentToUndeclaredVariableTest#macroParam`
#[test]
fn macro_param() {
    assert_undeclared(
        "---- MODULE algo ----\n\
         CONSTANT c\n\
         (*\n\
         --algorithm algo {\n  \
         variables v;\n  \
         macro Mac2(p) { p := \"pmac\"}\n \
         {\n  \
         lbl1: Mac2(v);\n  \
         lbl2: Mac2(c);\n \
         }\n\
         }*)\n\
         ====",
        "\nUnrecoverable error:\n -- Assignment to undeclared variable c\n    at line 6, column 19 of macro called at line 9, column 9.\n",
    );
}

/// Java: `pcal.AssignmentToUndeclaredVariableTest#boundIdentifier`
#[test]
fn bound_identifier() {
    assert_undeclared(
        "---- MODULE algo ----\n\
         CONSTANT c\n\
         (*\n\
         --algorithm algo\n  \
         variables v;\n\
         begin\n   \
         with n \\in {1,2,3} do\n      \
         v := n;\n      \
         n := 42;\n   \
         end with;\
         end algorithm\n \
         *)\n\
         ====",
        "\nUnrecoverable error:\n -- Assignment to undeclared variable n\n    at line 9, column 7.\n",
    );
}

/// Java: `pcal.AssignmentToUndeclaredVariableTest#constant`
#[test]
fn constant() {
    assert_undeclared(
        "---- MODULE algo ----\n\
         CONSTANT c\n\
         (*\n\
         --algorithm algo\n  \
         variables v;\n\
         begin\n   \
         v := 23;\n   \
         c := 42;\n\
         end algorithm\n \
         *)\n\
         ====",
        "\nUnrecoverable error:\n -- Assignment to undeclared variable c\n    at line 8, column 4.\n",
    );
}

// ---------------------------------------------------- CallGotoUnlabeledTest

/// Java: `pcal.CallGotoUnlabeledTest#test`
#[test]
fn call_goto_unlabeled_test() {
    let (path, _c) = test_model_copy("CallGotoUnlabeledTest.tla");
    let (status, messages) = run_me(&["-nocfg", "-unixEOL", "-reportLabels", &path]);
    assert_eq!(0, status, "{:?}", messages);
    // PcalParams.tlaPcalMapping: the translation's mapping was set up (the
    // Rust translator keeps only the fields of TLAtoPCalMapping that
    // influence the translation: the algorithm's position).
    assert!(params::g(|g| g.alg_column) > 0);

    assert!(messages.len() == 6, "{:?}", messages);
    assert_eq!("The following labels were added:", messages[0]);
    assert_eq!("  Lbl_1 at line 10, column 3", messages[1]);
    assert_eq!("  Lbl_2 at line 19, column 3", messages[2]);
    assert_eq!("Parsing completed.", messages[3]);
    assert_eq!("Translation completed.", messages[4]);
    // Ignore the last line "New file ... written." (depends on the path).
}

// ------------------------------------- Github358, MissingBodyIn{While,With}

fn assert_single_error(file: &str, expected: &str) {
    let (path, _c) = test_model_copy(file);
    let (status, messages) = run_me(&["-nocfg", &path]);
    assert_eq!(STATUS_EXIT_WITH_ERRORS, status, "{:?}", messages);
    assert!(messages.len() == 1, "{:?}", messages);
    assert_eq!(expected, messages[0].trim());
}

/// Java: `pcal.Github358#test`
#[test]
fn github358() {
    assert_single_error(
        "Github358.tla",
        "Unrecoverable error:\n -- Expected \":=\" but found \"skip\"\n    line 5, column 7.",
    );
}

/// Java: `pcal.MissingBodyInWhileTest#test`
#[test]
fn missing_body_in_while() {
    assert_single_error(
        "MissingBodyInWhile.tla",
        "Unrecoverable error:\n -- Missing body of while statement at\n    line 6, column 14.",
    );
}

/// Java: `pcal.MissingBodyInWithTest#test`
#[test]
fn missing_body_in_with() {
    assert_single_error(
        "MissingBodyInWith.tla",
        "Unrecoverable error:\n -- Missing body of with statement\n    at line 5, column 5.",
    );
}

// ----------------------------------------------------------- PcalParamsTest

/// Java: `pcal.PcalParamsTest#test`
#[test]
fn pcal_params_version() {
    assert_ne!(params::VERSION, "1.9");
    assert!(params::VERSION_WEIGHT > params::version_to_number("1.9"));
}

/// `PcalParamsTest`'s `@BeforeClass`: a `dummy*.tla` file in the temp
/// directory.
fn dummy_file() -> (String, Cleanup) {
    write_temp_file("dummy", "")
}

/// Java: `pcal.PcalParamsTest#testLabelRootValid`
#[test]
fn test_label_root_valid() {
    let (test_file, _c) = dummy_file();
    let valid_cases = [
        "validName",  // standard identifier with letters
        "a1",         // letter followed by number
        "A_1",        // letter followed by underscore and number
        "abc123_456", // complex mix of letters, numbers, and underscores
    ];
    for valid in valid_cases {
        let args: Vec<String> = ["-labelRoot", valid, &test_file]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(
            STATUS_OK,
            trans::parse_and_process_arguments(&args),
            "Valid identifier should be accepted: {}",
            valid
        );
    }
}

/// Java: `pcal.PcalParamsTest#testLabelRootInvalid`
#[test]
fn test_label_root_invalid() {
    let (test_file, _c) = dummy_file();
    let invalid_cases = [
        "1abc", // starts with number
        "_abc", // starts with underscore
        "123",  // only numbers
        "_",    // only underscore
        "",     // empty string
    ];
    for invalid in invalid_cases {
        let args: Vec<String> = ["-labelRoot", invalid, &test_file]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let result = trans::parse_and_process_arguments(&args);
        assert_eq!(
            STATUS_EXIT_WITH_ERRORS, result,
            "Invalid identifier should be rejected: {}",
            invalid
        );
    }
}

// ----------------------------------------------- UnhandledInvalidSyntaxTest

/// Java: `pcal.UnhandledInvalidSyntaxTest#test1`
#[test]
fn unhandled_invalid_syntax_test1() {
    let (path, _c) = write_temp_file(
        "MissingSemicolonTest1",
        "---- MODULE algo ----\n\
         (*\n \
         --algorithm algo\n \
         begin\n \
         await;\n \
         end algorithm;\n\
         *)\n\
         ====",
    );
    let (status, messages) = run_me(&["-nocfg", &path]);
    assert_eq!(STATUS_EXIT_WITH_ERRORS, status, "{:?}", messages);
    assert!(
        messages.iter().any(|m| m
            == "\nUnrecoverable error:\n -- Unknown error at or before\n    line 5, column 2.\n"),
        "{:?}",
        messages
    );
}

/// Java: `pcal.UnhandledInvalidSyntaxTest#test2`
#[test]
fn unhandled_invalid_syntax_test2() {
    let (path, _c) = write_temp_file(
        "MissingSemicolonTest2",
        "---- MODULE algo ----\n\
         (*\n \
         --algorithm algo\n \
         begin\n \
         if TRUE then\n \
         end if;\n \
         end algorithm;\n\
         *)\n\
         ====",
    );
    let (status, messages) = run_me(&["-nocfg", &path]);
    assert_eq!(STATUS_EXIT_WITH_ERRORS, status, "{:?}", messages);
    assert!(
        messages.iter().any(|m| m
            == "\nUnrecoverable error:\n -- Unknown error at or before\n    line 6, column 8.\n"),
        "{:?}",
        messages
    );
}

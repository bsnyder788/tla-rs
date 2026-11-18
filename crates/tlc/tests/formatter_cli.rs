//! `tlc formatter.Main` / `tlc Formatter`: the command-line entry point of the
//! TLA+ formatter (`java -cp tla2tools.jar formatter.Main`). The expected
//! outputs are Java's; the formatter itself is tested in `crates/formatter`.

use std::path::{Path, PathBuf};
use std::process::Command;

fn tlc(args: &[&str], cwd: &Path) -> (i32, String, String) {
    let o = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("run tlc");
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8(o.stdout).unwrap(),
        String::from_utf8(o.stderr).unwrap(),
    )
}

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("fmt-cli-{}-{}", tag, std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

const HELP: &str = "usage: java -cp tla2tools.jar formatter.Main [OPTIONS] <FILE> [OUTFILE]
A TLA+ formatter. Use it to reformat your specs.

Options:
  -i, --indent <N>             Set the number of spaces for indentation (default: 4)
  -w, --width <N>              Set the target line width for formatting (default: 80)
  -v, --verbosity <LEVEL>      Set the verbosity level (ERROR, WARN, *INFO, DEBUG)
      --skip-ast-verification  Skip AST verification after formatting (not recommended,
                               verification is enabled by default)
  -h, --help                   Show this help message and exit

Please contribute feedback or get the latest release from https://github.com/FedericoPonzi/tlaplus-formatter
";

#[test]
fn formatter_help() {
    let (code, out, err) = tlc(&["formatter.Main", "--help"], &std::env::temp_dir());
    assert_eq!(code, 0);
    assert!(out.is_empty());
    assert_eq!(err, HELP);
}

#[test]
fn formatter_unrecognized_option() {
    let (code, out, err) = tlc(&["Formatter", "-x", "T.tla"], &std::env::temp_dir());
    assert_eq!(code, 1);
    assert!(out.is_empty());
    let (log, help) = err.split_once('\n').unwrap();
    assert!(log.ends_with(" formatter.Main mainWrapper"), "{}", log);
    assert_eq!(
        help,
        format!(
            "SEVERE: Error parsing command line arguments: Unrecognized option: -x\n{}",
            HELP
        )
    );
}

#[test]
fn formatter_formats_spec() {
    let d = temp_dir("fmt");
    std::fs::write(
        d.join("T.tla"),
        "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0  \\* c\nNext == /\\ x' = x + 1\n        /\\ x < 10\n====\n",
    )
    .unwrap();
    let (code, out, err) = tlc(&["formatter.Main", "T.tla"], &d);
    let _ = std::fs::remove_dir_all(&d);
    assert_eq!(code, 0, "{}", err);
    assert!(err.is_empty());
    assert_eq!(
        out,
        "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\n\\* c\nNext ==\n  /\\ x' = x + 1\n  /\\ x < 10\n====\n\n"
    );
}

#[test]
fn formatter_ast_verification_failure() {
    // A comment on a comma of EXTENDS is lost: the original is printed and
    // the verification failure reported.
    let d = temp_dir("verify");
    let spec = "---- MODULE V ----\nEXTENDS Naturals \\* math\n      , TLC\nVARIABLE x\n====\n";
    std::fs::write(d.join("V.tla"), spec).unwrap();
    let (code, out, err) = tlc(&["formatter.Main", "V.tla"], &d);
    let _ = std::fs::remove_dir_all(&d);
    assert_eq!(code, 1);
    assert_eq!(out, spec);
    assert_eq!(
        err,
        "AST verification failed after formatting.\nAST verification failed:\n  Comment presence mismatch on node: ,. Expected comments: true, found: false\n  Node path: ---- MODULEV----EXTENDSNaturals,TLCVARIABLEx==== (kind=382) -> EXTENDSNaturals,TLC (kind=350) -> , (kind=88)\n\nThis is a bug in the formatter. Please report it at:\n  https://github.com/FedericoPonzi/tlaplus-formatter/issues\n"
    );
}

#[test]
fn formatter_syntax_error() {
    let d = temp_dir("syntax");
    std::fs::write(d.join("Bad.tla"), "---- MODULE Bad ----\nx == 1 +\n====\n").unwrap();
    let (code, out, err) = tlc(&["formatter.Main", "Bad.tla"], &d);
    let cwd = std::fs::canonicalize(&d).unwrap();
    let _ = std::fs::remove_dir_all(&d);
    assert_eq!(code, 1);
    assert!(out.is_empty());
    assert_eq!(
        err,
        format!(
            "Exception in thread \"main\" formatter.exceptions.SanySyntaxException: *** Errors: 1\n\nIn module Bad\n\nCould not parse module Bad from file {}\n\n\n\n\
\tat formatter.SANYWrapper.ThrowOnError(SANYWrapper.java:97)\n\
\tat formatter.SANYWrapper.loadSpecObject(SANYWrapper.java:84)\n\
\tat formatter.SANYWrapper.load(SANYWrapper.java:42)\n\
\tat formatter.TLAPlusFormatter.<init>(TLAPlusFormatter.java:39)\n\
\tat formatter.Main.mainWrapper(Main.java:136)\n\
\tat formatter.Main.main(Main.java:164)\n",
            cwd.join("Bad.tla").display()
        )
    );
}

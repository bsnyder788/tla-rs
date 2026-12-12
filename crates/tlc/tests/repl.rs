//! `tlc tlc2.REPL` (the TLA+ REPL) and `tlc tlc2.pprint.PrettyPrint`.
//!
//! The fixtures in `tests/expected/repl` are Java's output
//! (`java -cp tla2tools.jar tlc2.REPL` / `tlc2.pprint.PrettyPrint`),
//! regenerated with `scripts/compare_repl.py --update`, which also compares
//! the port with the jar directly.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/expected/repl")
}

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!(
        "tlc-repl-test-{}-{}-{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Port of `tlc2.REPLTest.testProcessInput`.
#[test]
fn repl_test_process_input() {
    let dir = temp_dir("unit");
    let repl = tlc::repl::Repl::new(&dir);

    // Numeric expressions.
    assert_eq!(repl.process_input("2+2"), "4");
    assert_eq!(repl.process_input("4-2"), "2");
    assert_eq!(repl.process_input("10 \\div 2"), "5");

    // Set expressions.
    assert_eq!(
        repl.process_input("{1,2} \\X {3,4}"),
        "{<<1, 3>>, <<1, 4>>, <<2, 3>>, <<2, 4>>}"
    );
    assert_eq!(repl.process_input("{1,2} \\cup {3,4}"), "{1, 2, 3, 4}");
    assert_eq!(repl.process_input("{1,2} \\cap {2,3}"), "{2}");

    // Tuple expressions.
    assert_eq!(repl.process_input("Append(<<1,2>>, 3)"), "<<1, 2, 3>>");
    assert_eq!(repl.process_input("Append(3, <<1,2>>)"), ""); // error.
    assert_eq!(repl.process_input("Tail(<<1,2,3>>)"), "<<2, 3>>");
    assert_eq!(repl.process_input("Head(<<1,2,3>>)"), "1");
    assert_eq!(repl.process_input("<<1,2>> \\o <<3>>"), "<<1, 2, 3>>");

    // Other invalid expressions.
    assert_eq!(repl.process_input("invalid"), "");
    assert_eq!(repl.process_input("123abc"), "");

    let _ = std::fs::remove_dir_all(&dir);
}

fn strip_timestamps(hist: &str) -> String {
    hist.lines()
        .map(|l| format!("{}\n", l.split_once(':').map_or(l, |(_, r)| r)))
        .collect()
}

fn normalize_version(out: &str) -> String {
    out.lines()
        .map(|l| {
            if l.starts_with("TLC2 Version ") {
                "TLC2 <version>"
            } else {
                l
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        + if out.ends_with('\n') { "\n" } else { "" }
}

/// Pipes `<name>.in` into `tlc tlc2.REPL` (with `<name>.history` as the
/// history) and compares stdout, the history and the last stderr line with
/// Java's.
fn check_session(name: &str) {
    let fx = fixtures();
    let home = temp_dir(name);
    std::fs::create_dir_all(home.join(".tlaplus")).unwrap();
    let preloaded = fx.join(format!("{name}.history"));
    if preloaded.exists() {
        std::fs::copy(&preloaded, home.join(".tlaplus/history.repl")).unwrap();
    }
    let input = std::fs::read(fx.join(format!("{name}.in"))).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .arg("tlc2.REPL")
        .env("HOME", &home)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run tlc");
    child.stdin.take().unwrap().write_all(&input).unwrap();
    let o = child.wait_with_output().unwrap();
    assert_eq!(o.status.code(), Some(0));
    let out = String::from_utf8_lossy(&o.stdout);
    let expected = std::fs::read_to_string(fx.join(format!("{name}.out"))).unwrap();
    assert_eq!(
        normalize_version(&out),
        expected,
        "stdout of REPL session {name}"
    );
    let hist = std::fs::read_to_string(home.join(".tlaplus/history.repl")).unwrap();
    let expected = std::fs::read_to_string(fx.join(format!("{name}.hist"))).unwrap();
    assert_eq!(
        strip_timestamps(&hist),
        expected,
        "history of REPL session {name}"
    );
    let err = String::from_utf8_lossy(&o.stderr);
    let last = err
        .lines()
        .rev()
        .find(|l| !l.trim().is_empty())
        .unwrap_or("");
    let expected = std::fs::read_to_string(fx.join(format!("{name}.err"))).unwrap();
    assert_eq!(
        format!("{last}\n"),
        expected,
        "stderr of REPL session {name}"
    );
    let _ = std::fs::remove_dir_all(&home);
}

/// Values, sets, records, functions, strings, Print/PrintT, parse,
/// semantic and evaluation errors, history expansion, control characters
/// and a partial last line.
#[test]
fn repl_session_matches_java() {
    check_session("session");
}

/// Expansion against a preloaded history file larger than jline's
/// in-memory history (500 entries).
#[test]
fn repl_history_matches_java() {
    check_session("history");
}

/// `tlc2.REPL <expr>`: evaluates one expression, without the banner.
#[test]
fn repl_single_expression() {
    let run = |e: &str| {
        let o = Command::new(env!("CARGO_BIN_EXE_tlc"))
            .args(["tlc2.REPL", e])
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(0));
        String::from_utf8(o.stdout).unwrap()
    };
    assert_eq!(run("[x \\in 1..3 |-> x * x]"), "<<1, 4, 9>>\n");
    assert_eq!(run("Print(\"p\", 2) + 1"), "\"p\"  2\n3\n");
    assert_eq!(
        run("Head(<<>>)"),
        "Error evaluating expression: 'Head(<<>>)'\ntlc2.tool.EvalException: Attempted to apply \
         Head to the empty sequence.\n"
    );
    assert_eq!(run("1.5"), "Error evaluating expression: '1.5'\n[1.5]\n");
}

/// The cases of `prettyprint.expected` (`=== args: a<TAB>b`, `code: n`,
/// `stderr: <first line>`, `stdout: <byte count>`, the bytes).
#[test]
fn prettyprint_matches_java() {
    let data = std::fs::read(fixtures().join("prettyprint.expected")).unwrap();
    let mut rest: &[u8] = &data;
    let mut n = 0;
    let line = |rest: &mut &[u8]| -> String {
        let i = rest.iter().position(|&b| b == b'\n').unwrap();
        let l = String::from_utf8(rest[..i].to_vec()).unwrap();
        *rest = &rest[i + 1..];
        l
    };
    while !rest.is_empty() {
        let args = line(&mut rest);
        let args = args.strip_prefix("=== args: ").unwrap();
        let args: Vec<&str> = if args.is_empty() {
            vec![]
        } else {
            args.split('\t').collect()
        };
        let code: i32 = line(&mut rest)
            .strip_prefix("code: ")
            .unwrap()
            .parse()
            .unwrap();
        let stderr = line(&mut rest)
            .strip_prefix("stderr: ")
            .unwrap()
            .to_string();
        let len: usize = line(&mut rest)
            .strip_prefix("stdout: ")
            .unwrap()
            .parse()
            .unwrap();
        let stdout = &rest[..len];
        rest = &rest[len..];
        let o = Command::new(env!("CARGO_BIN_EXE_tlc"))
            .arg("tlc2.pprint.PrettyPrint")
            .args(&args)
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(code), "exit code for {args:?}");
        assert_eq!(
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(stdout),
            "stdout for {args:?}"
        );
        let err = String::from_utf8_lossy(&o.stderr);
        assert_eq!(
            err.lines().next().unwrap_or(""),
            stderr,
            "stderr for {args:?}"
        );
        n += 1;
    }
    assert!(n >= 20);
}

/// `PrettyPrint.pp` reports where the parse failed.
#[test]
fn prettyprint_errors() {
    use tlc::pretty::{pp, PpError};
    assert_eq!(pp("{1, 2, 3}", 5, ""), Ok("{ 1,\n  2,\n  3 }".to_string()));
    assert_eq!(
        pp("[a |-> 1, b]", 3, ""),
        Err(PpError::Parse(
            "TLC Bug: while formating output, the formatter couldn't find the token |-> while \
             parsing a record field/value pair starting at index 10 in value [a |-> 1, b]"
                .into()
        ))
    );
    assert_eq!(
        pp("{\"ab", 3, ""),
        Err(PpError::Parse(
            "TLC Bug: while formating output, the formatter ran off the end of the string while \
             parsing a constant starting at index 1 in the value {\"ab\nIndex 4 out of bounds for \
             length 4"
                .into()
        ))
    );
    // mypp is unchanged: failures return the input.
    assert_eq!(tlc::pretty::mypp("{1, 2", 3), "{1, 2");
}

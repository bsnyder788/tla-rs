//! `-dump` (`StateWriter`, `DotStateWriter`): ports of the Java tests that
//! compare the written file with a checked-in master copy (in
//! `tests/expected/dump`). Hand-written: the generator cannot translate the
//! Java tests' file handling (it marks the generated versions as ignored).
mod common;
use common::*;
use std::path::PathBuf;

fn expected(name: &str) -> Vec<u8> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join("dump")
        .join(name);
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {}", p.display(), e))
}

/// `System.getProperty("java.io.tmpdir") + File.separator + name`.
fn tmp_file(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("dump-states");
    std::fs::create_dir_all(&d).unwrap();
    d.join(name)
}

/// Line-by-line comparison as in the Java tests (`BufferedReader.readLine`).
fn assert_same_lines(expected: &[u8], actual: &[u8]) {
    let e = String::from_utf8_lossy(expected);
    let a = String::from_utf8_lossy(actual);
    let el: Vec<&str> = e.lines().collect();
    let al: Vec<&str> = a.lines().collect();
    for (x, y) in el.iter().zip(al.iter()) {
        assert_eq!(x, y);
    }
    assert_eq!(el.len(), al.len(), "number of lines");
}

/// Java: `tlc2.tool.DumpAsDotTest#testSpec`
#[test]
fn dump_as_dot_test() {
    let base = tmp_file("DumpAsDotTest");
    let dot = tmp_file("DumpAsDotTest.dot");
    let _ = std::fs::remove_file(&dot);
    let b = base.to_string_lossy().to_string();
    let t = Setup::new("MCa")
        .path("CodePlexBug08")
        .args(&["-dump", "dot,colorize,actionlabels,stuttering", &b])
        .name("dump_as_dot_test")
        .run();
    t.check(
        t.recorder.recorded(ec::TLC_FINISHED),
        "assertTrue(recorder.recorded(EC.TLC_FINISHED));",
    );
    t.check(
        !t.recorder.recorded(ec::GENERAL),
        "assertFalse(recorder.recorded(EC.GENERAL));",
    );
    t.check(
        t.recorder
            .recorded_with_string_values(ec::TLC_STATS, &["18", "11", "0"]),
        "assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, \"18\", \"11\", \"0\"));",
    );
    t.check(
        !t.recorder.recorded(ec::TLC_POSTCONDITION_FALSE),
        "assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_FALSE));",
    );
    t.check(
        !t.recorder.recorded(ec::TLC_POSTCONDITION_EVALUATION_ERROR),
        "assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_EVALUATION_ERROR));",
    );
    // -dump appends the ".dot" extension to the file name.
    t.check(dot.exists(), "assertTrue(dumpFile.exists());");
    // Arrays.equals(getBytes(master), getBytes(new FileInputStream(dumpFile)))
    assert_eq!(
        String::from_utf8_lossy(&expected("DumpAsDotTest.dot")),
        String::from_utf8_lossy(&std::fs::read(&dot).unwrap())
    );
    t.assert_zero_uncovered();
    t.assert_exit(ec::exit_status::VIOLATION_LIVENESS);
}

/// Java: `tlc2.tool.Github1147Test#testSpec`
///
/// Like the generated tests, it needs a process of its own
/// (`scripts/run_tests.py`): after another TLC run in the same process, the
/// intern order of strings, and thus the counterexample its POSTCONDITION
/// checks, differs.
#[test]
fn github1147_test() {
    let dot = tmp_file("Github1147.dot");
    let _ = std::fs::remove_file(&dot);
    let d = dot.to_string_lossy().to_string();
    let t = Setup::new("Github1147")
        .args(&["-dump", "dot,actionLabels,colorize", &d])
        .dump_dot(false)
        .name("github1147_test")
        .run();
    t.check(
        t.recorder.recorded(ec::TLC_FINISHED),
        "assertTrue(recorder.recorded(EC.TLC_FINISHED));",
    );
    t.check(
        t.recorder
            .recorded_with_string_values(ec::TLC_STATS, &["51", "50", "47"]),
        "assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, \"51\", \"50\", \"47\"));",
    );
    t.check(
        t.recorder
            .recorded_with_string_value(ec::TLC_SEARCH_DEPTH, "3"),
        "assertTrue(recorder.recordedWithStringValue(EC.TLC_SEARCH_DEPTH, \"3\"));",
    );
    t.check(
        !t.recorder.recorded(ec::TLC_POSTCONDITION_FALSE),
        "assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_FALSE));",
    );
    t.check(
        !t.recorder.recorded(ec::TLC_POSTCONDITION_EVALUATION_ERROR),
        "assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_EVALUATION_ERROR));",
    );
    t.check(
        dot.exists(),
        "assertTrue(Files.exists(Github1147Test.dumpFilePath));",
    );
    assert_same_lines(&expected("Github1147.dot"), &std::fs::read(&dot).unwrap());
    t.assert_zero_uncovered();
    t.assert_exit(ec::exit_status::VIOLATION_SAFETY);
}

/// Java: `tlc2.tool.Github407Test#testSpec`
#[test]
fn github407_test() {
    let dump = tmp_file("Github407.dump");
    let _ = std::fs::remove_file(&dump);
    let d = dump.to_string_lossy().to_string();
    let t = Setup::new("Github407")
        .args(&["-dump", &d])
        .dump_dot(false)
        .name("github407_test")
        .run();
    t.check(
        t.recorder.recorded(ec::TLC_FINISHED),
        "assertTrue(recorder.recorded(EC.TLC_FINISHED));",
    );
    t.check(
        t.recorder
            .recorded_with_string_values(ec::TLC_STATS, &["9", "4", "0"]),
        "assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, \"9\", \"4\", \"0\"));",
    );
    t.check(
        t.recorder
            .recorded_with_string_value(ec::TLC_SEARCH_DEPTH, "3"),
        "assertTrue(recorder.recordedWithStringValue(EC.TLC_SEARCH_DEPTH, \"3\"));",
    );
    t.check(
        dump.exists(),
        "assertTrue(Files.exists(Github407Test.dumpFilePath));",
    );
    assert_same_lines(&expected("Github407.dump"), &std::fs::read(&dump).unwrap());
    t.assert_zero_uncovered();
    t.assert_exit(ec::exit_status::SUCCESS);
}

/// `-dump dot` with the `strict` and `snapshot` options and a plain `-dump`
/// of a spec with liveness (the stuttering steps are written again): the
/// files Java TLC writes (recorded in `tests/expected/dump`).
#[test]
fn dump_options_like_java() {
    for (opts, file, master) in [
        (
            "dot,strict,stuttering,colorize",
            "MCaStrict",
            "MCaStrict.dot",
        ),
        ("dot,snapshot", "MCaSnapshot", "MCaSnapshot.dot"),
    ] {
        let base = tmp_file(file);
        let b = base.to_string_lossy().to_string();
        let _ = Setup::new("MCa")
            .path("CodePlexBug08")
            .args(&["-dump", opts, &b])
            .dump_trace(false)
            .coverage(false)
            .name("dump_options_like_java")
            .run();
        let out = std::fs::read(tmp_file(&format!("{}.dot", file))).unwrap();
        assert_eq!(
            String::from_utf8_lossy(&expected(master)),
            String::from_utf8_lossy(&out),
            "{}",
            opts
        );
    }
    let base = tmp_file("MCaPlain");
    let b = base.to_string_lossy().to_string();
    let _ = Setup::new("MCa")
        .path("CodePlexBug08")
        .args(&["-dump", &b])
        .dump_trace(false)
        .dump_dot(false)
        .coverage(false)
        .name("dump_options_like_java")
        .run();
    let out = std::fs::read(tmp_file("MCaPlain.dump")).unwrap();
    assert_eq!(
        String::from_utf8_lossy(&expected("MCaPlain.dump")),
        String::from_utf8_lossy(&out)
    );
}

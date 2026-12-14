//! Hand ports of `ModelCheckerTestCase` tests whose Java classes the
//! converter (`scripts/port_java_tests.py`) cannot translate because part of
//! them inspects the JVM or Java's console streams; their generated versions
//! in `ported_*.rs` stay ignored ("hand-ported in tests/hand_ported_mc.rs").
//! Everything observable of TLC that the Java tests assert is asserted here;
//! the parts that are not are named in each test.

mod common;
use common::*;

/// Java: `tlc2.tool.MonolithSpecTest#testSpec`
///
/// The spec, its config and the modules it extends are all in
/// `MonolithSpec.tla` (`MonolithSpecExtractor`). Java's test redirects
/// `ToolIO.err`/`ToolIO.out` to `TestPrintStream`s; the harness captures
/// TLC's output instead. Not asserted: the three `assertRegex("Parsing file
/// .../EWD840.tla (.../test-model/MonolithSpec.tla)")` (likewise `Mod4711`,
/// `Mod4712`) on SANY's progress output: the port's TLC does not print SANY's
/// `Parsing file` lines (see docs/PORTING.md, "Known divergences"); `tlc SANY`
/// prints them for the extracted modules, see `docs/SANY_STATUS.md`.
#[test]
fn monolith_spec_test() {
    let t = Setup::new("MonolithSpec")
        .args(&["-config", "MonolithSpec.tla"])
        .run();
    t.check(
        t.recorder.recorded(ec::TLC_FINISHED),
        "assertTrue(recorder.recorded(EC.TLC_FINISHED));",
    );
    t.check(
        t.recorder
            .recorded_with_string_values(ec::TLC_STATS, &["214", "54", "0"]),
        "assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, \"214\", \"54\", \"0\"));",
    );
    // testPrintStreamErr.assertNoSubstring("File does not exist"): the
    // warning about a missing module file (TLC's output incl. its errors).
    t.assert_no_substring("File does not exist");
    t.assert_zero_uncovered();
    t.assert_exit(ec::exit_status::SUCCESS); // ModelCheckerTestCase.tearDown
}

/// Java: `tlc2.tool.InliningTest#testSpec`
///
/// Java records the JVM's `jdk.CompilerInlining` events (Java Flight
/// Recorder) while TLC checks `CodePlexBug08/InlineMC` and then asserts that
/// the methods of `Tool`/`FastTool` annotated `@ExpectInlined` were not
/// rejected as "hot method too big" by the JIT. That part is about the JVM's
/// JIT compiler and has no counterpart (the port is compiled ahead of time;
/// its hot paths are inlined by rustc/LLVM, checked by the benchmarks). The
/// model-checking run and its assertions are ported.
#[test]
fn inlining_test() {
    let t = Setup::new("InlineMC")
        .path("CodePlexBug08")
        .coverage(false)
        .dump_dot(false)
        .run();
    t.check(
        t.recorder.recorded(ec::TLC_FINISHED),
        "assertTrue(recorder.recorded(EC.TLC_FINISHED));",
    );
    t.check(
        !t.recorder.recorded(ec::GENERAL),
        "assertFalse(recorder.recorded(EC.GENERAL));",
    );
    t.assert_zero_uncovered();
    t.assert_exit(ec::exit_status::SUCCESS); // ModelCheckerTestCase.tearDown
}

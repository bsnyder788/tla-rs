//! Rust-port tests (expected output recorded from Java TLC 2.20 with
//! CommunityModules.jar on the classpath):
//! * operator arguments are applied with lazy arguments in the caller's
//!   states (`Tool.evalAppl` on an `OpDefNode`: `getOpContext`), so `v'` of
//!   a parameter re-evaluates the argument primed (Github858);
//! * the CommunityModules' `IOUtils!IODeserialize` override
//!   (`tlc2.overrides.IOUtils#ioDeserialize`) and its errors.
mod common;
use common::*;

/// `F(v) == v'` reached through operator arguments, LAMBDAs, a LET-bound
/// argument and a LAMBDA reading `x'`: every column of the ALIAS is the
/// next state's `x` (Java's trace, verbatim).
#[test]
fn lazy_operator_arguments_prime() {
    let t = Setup::new("LazyOpArgs").run();
    t.assert_recorded(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR);
    t.assert_substring(
        ">\n/\\ x = 0\n/\\ f = 1\n/\\ g = 1\n/\\ h = 1\n/\\ l = 1\n\
         /\\ k = 1\n/\\ c = 1\n/\\ d = <<1>>\n/\\ s = 1\n",
    );
    t.assert_substring(
        "/\\ x = 1\n/\\ f = 2\n/\\ g = 2\n/\\ h = 2\n/\\ l = 2\n/\\ k = 2\n/\\ c = 2\n\
         /\\ d = <<2>>\n/\\ s = 2\n",
    );
    t.assert_exit(ec::exit_status::VIOLATION_SAFETY);
}

fn io_deserialize(spec: &str) -> ModelCheckerTestCase {
    Setup::new(spec)
        .system_property("IODeserializeTest.dir", &base_path().to_string_lossy())
        .run()
}

const METHOD: &str = "Attempted to apply the operator overridden by the Java method\n\
public static final tlc2.value.IValue tlc2.overrides.IOUtils.ioDeserialize(tlc2.value.impl.StringValue,\
tlc2.value.impl.BoolValue) throws java.io.IOException,\nbut it produced the following error:\n";

#[test]
fn io_deserialize_missing_file() {
    let t = io_deserialize("IODeserializeMissing");
    t.assert_recorded(ec::TLC_ASSUMPTION_EVALUATION_ERROR);
    t.assert_substring(&format!(
        "{}{} (No such file or directory)",
        METHOD,
        base_path().join("nonexistent.vos").display()
    ));
}

#[test]
fn io_deserialize_path_not_a_string() {
    let t = io_deserialize("IODeserializePath");
    t.assert_recorded(ec::TLC_ASSUMPTION_EVALUATION_ERROR);
    t.assert_substring(&format!(
        "{}Cannot cast tlc2.value.impl.IntValue to tlc2.value.impl.StringValue",
        METHOD
    ));
}

#[test]
fn io_deserialize_flag_not_a_boolean() {
    let t = io_deserialize("IODeserializeFlag");
    t.assert_recorded(ec::TLC_ASSUMPTION_EVALUATION_ERROR);
    t.assert_substring(&format!(
        "{}Cannot cast tlc2.value.impl.IntValue to tlc2.value.impl.BoolValue",
        METHOD
    ));
}

#[test]
fn io_deserialize_not_gzip() {
    // StringDeserialize.vos is uncompressed.
    let t = io_deserialize("IODeserializeGzip");
    t.assert_recorded(ec::TLC_ASSUMPTION_EVALUATION_ERROR);
    t.assert_substring(&format!("{}Not in GZIP format\n", METHOD));
}

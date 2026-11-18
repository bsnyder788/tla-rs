//! Hand ports of the Java JUnit tests of TLC's message printer and its
//! command-line message controls: `test/tlc2/output/MPTest.java` and
//! `test/tlc2/output/WarningControlTest.java` (`tlc::mp`, the port of
//! `tlc2.output.MP`, and `tlc::driver::parse_args`, the port of
//! `TLC.handleParameters`).

use std::sync::{Mutex, MutexGuard};

use tlc::ec;
use tlc::mp;

/// `TLAConstants.Files.MODEL_CHECK_FILE_BASENAME`.
const DUMMY_SPEC: &str = "MC";

/// MP's message controls (and `TLCGlobals.warn`) are process-wide, and JUnit
/// runs the test methods one after the other: serialize the tests.
fn serial() -> MutexGuard<'static, ()> {
    static LOCK: Mutex<()> = Mutex::new(());
    LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

fn strings(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| s.to_string()).collect()
}

/// `ToolIO.setMode(ToolIO.TOOL)` + `ToolIO.reset()` before, and
/// `ToolIO.getAllMessages()` after `f`: the lines `f` wrote to `ToolIO.out`.
fn all_messages(f: impl FnOnce()) -> Vec<String> {
    mp::begin_capture();
    f();
    let out = mp::end_capture();
    out.strip_suffix('\n')
        .unwrap_or(&out)
        .split('\n')
        .filter(|_| !out.is_empty())
        .map(|s| s.to_string())
        .collect()
}

// =================================================================== MPTest

mod mp_test {
    use super::*;

    /// Java: `tlc2.output.MPTest#testPrintErrorInt`
    #[test]
    fn test_print_error_int() {
        let _g = serial();
        let all_messages = all_messages(|| {
            mp::print_error(ec::UNIT_TEST, &[]);
        });
        assert_eq!(1, all_messages.len());
        assert_eq!("Error: [%1%][%2%]", all_messages[0]);
    }

    /// Java: `tlc2.output.MPTest#testPrintErrorIntString`
    #[test]
    fn test_print_error_int_string() {
        let _g = serial();
        let parameter = "EXPECTED";
        let all_messages = all_messages(|| {
            mp::print_error(ec::UNIT_TEST, &strings(&[parameter]));
        });
        assert_eq!(1, all_messages.len());
        assert_eq!(format!("Error: [{}][%2%]", parameter), all_messages[0]);
    }

    /// Java: `tlc2.output.MPTest#testPrintErrorIntStringArray`
    #[test]
    fn test_print_error_int_string_array() {
        let _g = serial();
        let parameters = strings(&["EXPECTED", "EXPECTED2", "TOO MANY"]);
        let all_messages = all_messages(|| {
            mp::print_error(ec::UNIT_TEST, &parameters);
        });
        assert_eq!(1, all_messages.len());
        assert_eq!(
            format!("Error: [{}][{}]", parameters[0], parameters[1]),
            all_messages[0]
        );
    }

    /// Java: `tlc2.output.MPTest#testPrintProgressStats`
    #[test]
    fn test_print_progress_stats() {
        let _g = serial();
        let parameters = vec![
            "this.trace.getLevelForReporting()".to_string(),
            mp::format(3000000),
            mp::format(5000),
            mp::format(1222333444),
            mp::format(10000),
            mp::format(1234),
        ];
        let all_messages = all_messages(|| mp::print_message(ec::TLC_PROGRESS_STATS, &parameters));
        assert_eq!(1, all_messages.len());
        assert!(
            all_messages[0].contains(
                "3,000,000 states generated (10,000 s/min), 5,000 distinct states found (1,234 ds/min), 1,222,333,444 states left on queue."
            ) || all_messages[0].contains(
                "3.000.000 states generated (10.000 s/min), 5.000 distinct states found (1.234 ds/min), 1.222.333.444 states left on queue."
            ),
            "{}",
            all_messages[0]
        );
    }
}

// ======================================================= WarningControlTest

mod warning_control_test {
    use super::*;
    use tlc::driver::{parse_args, Options};

    /// A known TLC (non-SANY) warning code.
    const TLC_CODE: i32 = ec::TLC_FEATURE_UNSUPPORTED; // 2156

    /// A known SANY warning-level code (RECORD_CONSTRUCTOR_FIELD_NAME_CLASH).
    const SANY_WARNING_CODE: i32 = 4802;

    /// A known SANY error-level code (SYMBOL_UNDEFINED).
    const SANY_ERROR_CODE: i32 = 4200;

    /// The test body under the class lock, followed by `@After tearDown()`.
    fn run(f: impl FnOnce()) {
        let _g = serial();
        struct TearDown;
        impl Drop for TearDown {
            fn drop(&mut self) {
                // MP.resetMessageControl(); TLCGlobals.warn = true;
                mp::reset_message_control();
                mp::set_warn(true);
            }
        }
        let _t = TearDown;
        f();
    }

    /// `new TLC().handleParameters(args)`: the parsed options if it returns
    /// true. The per-code controls `handleParameters` registers with `MP`
    /// are kept in the options (`TLC.process` hands them to `MP` and SANY).
    fn handle_parameters(args: &[&str]) -> Option<Options> {
        parse_args(&strings(args)).ok()
    }

    /// `MP.getSanySuppressedCodes().contains(ErrorCode.fromStandardValue(code))`.
    fn sany_suppressed(o: &Options, code: i32) -> bool {
        o.sany_controls.suppressed.contains(&(code as u32))
    }

    /// `MP.getSanyMessagesAsErrorCodes().contains(...)`.
    fn sany_as_error(o: &Options, code: i32) -> bool {
        o.sany_controls.as_errors.contains(&(code as u32))
    }

    // === Parameter parsing: -suppressMessages ===

    /// Java: `tlc2.output.WarningControlTest#testSuppressMessagesSanyCode`
    #[test]
    fn test_suppress_messages_sany_code() {
        run(|| {
            let o = handle_parameters(&[
                "-suppressMessages",
                &SANY_WARNING_CODE.to_string(),
                DUMMY_SPEC,
            ])
            .expect("handleParameters");
            assert!(
                sany_suppressed(&o, SANY_WARNING_CODE),
                "SANY warning code should be suppressed"
            );
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testSuppressMessagesSanyErrorCodeFails`
    #[test]
    fn test_suppress_messages_sany_error_code_fails() {
        run(|| {
            assert!(
                handle_parameters(&[
                    "-suppressMessages",
                    &SANY_ERROR_CODE.to_string(),
                    DUMMY_SPEC
                ])
                .is_none(),
                "SANY error-level code should be rejected for -suppressMessages"
            );
            // "No SANY codes should have been suppressed on failure": the
            // SANY controls only exist in the returned options.
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testSuppressMessagesTlcCode`
    #[test]
    fn test_suppress_messages_tlc_code() {
        run(|| {
            let o = handle_parameters(&["-suppressMessages", &TLC_CODE.to_string(), DUMMY_SPEC])
                .expect("handleParameters");
            assert!(
                o.tlc_suppressed.contains(&TLC_CODE),
                "TLC code should be suppressed"
            );
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testSuppressMessagesMultipleCodes`
    #[test]
    fn test_suppress_messages_multiple_codes() {
        run(|| {
            let codes = format!("{},{}", TLC_CODE, SANY_WARNING_CODE);
            let o = handle_parameters(&["-suppressMessages", &codes, DUMMY_SPEC])
                .expect("handleParameters");
            assert!(o.tlc_suppressed.contains(&TLC_CODE));
            assert!(sany_suppressed(&o, SANY_WARNING_CODE));
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testSuppressMessagesUnknownCodeFails`
    #[test]
    fn test_suppress_messages_unknown_code_fails() {
        run(|| {
            assert!(
                handle_parameters(&["-suppressMessages", "9999999", DUMMY_SPEC]).is_none(),
                "Unknown code should cause handleParameters to return false"
            );
            assert!(
                mp::get_tlc_suppressed_codes().is_empty(),
                "No TLC codes should have been registered on failure"
            );
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testSuppressMessagesMissingArgFails`
    #[test]
    fn test_suppress_messages_missing_arg_fails() {
        run(|| {
            assert!(handle_parameters(&["-suppressMessages", DUMMY_SPEC]).is_none());
        });
    }

    // === Parameter parsing: -messagesAsErrors ===

    /// Java: `tlc2.output.WarningControlTest#testMessagesAsErrorsSanyWarningCode`
    #[test]
    fn test_messages_as_errors_sany_warning_code() {
        run(|| {
            let o = handle_parameters(&[
                "-messagesAsErrors",
                &SANY_WARNING_CODE.to_string(),
                DUMMY_SPEC,
            ])
            .expect("handleParameters");
            assert!(
                sany_as_error(&o, SANY_WARNING_CODE),
                "SANY warning code should be registered as error"
            );
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testMessagesAsErrorsTlcCode`
    #[test]
    fn test_messages_as_errors_tlc_code() {
        run(|| {
            let o = handle_parameters(&["-messagesAsErrors", &TLC_CODE.to_string(), DUMMY_SPEC])
                .expect("handleParameters");
            assert!(
                o.tlc_messages_as_errors.contains(&TLC_CODE),
                "TLC code should be registered as error"
            );
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testMessagesAsErrorsUnknownCodeFails`
    #[test]
    fn test_messages_as_errors_unknown_code_fails() {
        run(|| {
            assert!(handle_parameters(&["-messagesAsErrors", "9999999", DUMMY_SPEC]).is_none());
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testMessagesAsErrorsMissingArgFails`
    #[test]
    fn test_messages_as_errors_missing_arg_fails() {
        run(|| {
            assert!(handle_parameters(&["-messagesAsErrors", DUMMY_SPEC]).is_none());
        });
    }

    // === Parameter parsing: conflict with -nowarning ===

    /// Java: `tlc2.output.WarningControlTest#testNowarningConflictWithSuppressMessages`
    #[test]
    fn test_nowarning_conflict_with_suppress_messages() {
        run(|| {
            assert!(
                handle_parameters(&[
                    "-nowarning",
                    "-suppressMessages",
                    &SANY_WARNING_CODE.to_string(),
                    DUMMY_SPEC
                ])
                .is_none(),
                "-nowarning + -suppressMessages must be rejected"
            );
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testNowarningConflictWithmessagesAsErrors`
    #[test]
    fn test_nowarning_conflict_withmessages_as_errors() {
        run(|| {
            assert!(
                handle_parameters(&[
                    "-nowarning",
                    "-messagesAsErrors",
                    &SANY_WARNING_CODE.to_string(),
                    DUMMY_SPEC
                ])
                .is_some(),
                "-nowarning + -messagesAsErrors is acceptable"
            );
        });
    }

    // === Parameter parsing: overlap between -suppressMessages and -messagesAsErrors ===

    /// Java: `tlc2.output.WarningControlTest#testSameTlcCode`
    #[test]
    fn test_same_tlc_code() {
        run(|| {
            let code = TLC_CODE.to_string();
            assert!(handle_parameters(&[
                "-suppressMessages",
                &code,
                "-messagesAsErrors",
                &code,
                DUMMY_SPEC
            ])
            .is_none());
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testSameSanyCode`
    #[test]
    fn test_same_sany_code() {
        run(|| {
            let code = SANY_WARNING_CODE.to_string();
            assert!(handle_parameters(&[
                "-suppressMessages",
                &code,
                "-messagesAsErrors",
                &code,
                DUMMY_SPEC
            ])
            .is_none());
        });
    }

    // === Runtime behavior: suppressed warnings ===

    /// Java: `tlc2.output.WarningControlTest#testRuntimeSuppressedWarningProducesNoOutput`
    #[test]
    fn test_runtime_suppressed_warning_produces_no_output() {
        run(|| {
            mp::begin_capture();
            mp::add_tlc_suppressed(&[TLC_CODE]);
            let r = mp::print_warning(TLC_CODE, &strings(&["suppression-test"]));
            let captured = mp::end_capture();
            assert!(r.is_ok());
            assert!(
                captured.is_empty(),
                "Suppressed warning should produce no output to ToolIO.out"
            );
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testRuntimeUnsuppressedWarningProducesOutput`
    #[test]
    fn test_runtime_unsuppressed_warning_produces_output() {
        run(|| {
            mp::begin_capture();
            // TLC_CODE is NOT suppressed here.
            let r = mp::print_warning(TLC_CODE, &strings(&["unsuppressed-test"]));
            let captured = mp::end_capture();
            assert!(r.is_ok());
            assert!(
                !captured.is_empty(),
                "Unsuppressed warning should produce output to ToolIO.out"
            );
        });
    }

    // === Runtime behavior: warnings elevated to errors ===

    /// Java: `tlc2.output.WarningControlTest#testRuntimeWarningAsErrorThrowsTLCRuntimeException`
    #[test]
    fn test_runtime_warning_as_error_throws_tlc_runtime_exception() {
        run(|| {
            mp::add_tlc_messages_as_errors(&[TLC_CODE]);
            // @Test(expected = TLCRuntimeException.class)
            let r = mp::print_warning(TLC_CODE, &strings(&["elevation-test"]));
            let e = r.expect_err("expected a TLCRuntimeException");
            assert_eq!(TLC_CODE, e.code);
        });
    }

    /// Java: `tlc2.output.WarningControlTest#testRuntimeWarningWithoutElevationDoesNotThrow`
    #[test]
    fn test_runtime_warning_without_elevation_does_not_throw() {
        run(|| {
            // TLC_CODE is NOT in WARNING_AS_ERRORS here.
            mp::begin_capture();
            let r = mp::print_warning(TLC_CODE, &strings(&["no-elevation-test"]));
            mp::end_capture();
            assert!(r.is_ok());
        });
    }
}

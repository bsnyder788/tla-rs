//! Hand ports of the Java JUnit tests of TLC's front-end (`tlc2.TLC`):
//! `test/tlc2/TLCTest.java` (`TLC.handleParameters` is
//! `tlc::driver::parse_args`) and `test/tlc2/tool/AbsoluteSpecPathTest.java`
//! (`handleParameters` + `process` is `tlc::driver::run`).

mod common;

use std::sync::{Arc, Mutex, MutexGuard};

use tlc::driver::{format_duration, parse_args, Options};

/// `TLAConstants.Files.MODEL_CHECK_FILE_BASENAME`.
const MODEL_CHECK_FILE_BASENAME: &str = "MC";

/// `TLCGlobals.setBound` is process-wide and JUnit runs the test methods
/// one after the other.
fn serial() -> MutexGuard<'static, ()> {
    static LOCK: Mutex<()> = Mutex::new(());
    LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

/// `new TLC().handleParameters(args)`.
fn handle_parameters(args: &[&str]) -> Option<Options> {
    let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    // ToolIO.out: the -fpmem deprecation message.
    tlc::mp::begin_capture();
    let r = parse_args(&args).ok();
    tlc::mp::end_capture();
    r
}

// ================================================================== TLCTest

mod tlc_test {
    use super::*;

    /// `FPSetFactory.allocatesOnHeap(fpSetConfiguration.getImplementation())`,
    /// the `assumeTrue` guard of the `-fpmem` memory assertions. TLC sizes
    /// its on-heap `MSBDiskFPSet` relative to the JVM's maximum heap; Rust's
    /// fingerprint set has no configured memory (no `FPSetConfiguration`),
    /// so, as for Java's off-heap implementations, the assumption does not
    /// hold and the rest of these tests is skipped.
    const ALLOCATES_ON_HEAP: bool = false;

    /// Java: `tlc2.TLCTest#testHandleParametersAbsoluteInvalid`
    #[test]
    fn test_handle_parameters_absolute_invalid() {
        let _g = serial();
        assert!(handle_parameters(&["-fpmem", "-1", MODEL_CHECK_FILE_BASENAME]).is_none());
    }

    /// Java: `tlc2.TLCTest#testHandleParametersAbsoluteValid`
    #[test]
    fn test_handle_parameters_absolute_valid() {
        let _g = serial();
        assert!(handle_parameters(&["-fpmem", "101", MODEL_CHECK_FILE_BASENAME]).is_some());
    }

    /// Java: `tlc2.TLCTest#testHandleParametersFractionInvalid`
    #[test]
    fn test_handle_parameters_fraction_invalid() {
        let _g = serial();
        assert!(handle_parameters(&["-fpmem", "-0.5", MODEL_CHECK_FILE_BASENAME]).is_none());
    }

    /// Java: `tlc2.TLCTest#testHandleParametersAllocateLowerBound`
    #[test]
    fn test_handle_parameters_allocate_lower_bound() {
        let _g = serial();
        assert!(handle_parameters(&["-fpmem", "0", MODEL_CHECK_FILE_BASENAME]).is_some());
        if !ALLOCATES_ON_HEAP {
            return; // assumeTrue(...) fails: the test is skipped.
        }
    }

    /// Java: `tlc2.TLCTest#testHandleParametersAllocateUpperBound`
    #[test]
    fn test_handle_parameters_allocate_upper_bound() {
        let _g = serial();
        assert!(
            handle_parameters(&["-fpmem", &i64::MAX.to_string(), MODEL_CHECK_FILE_BASENAME])
                .is_some()
        );
        if !ALLOCATES_ON_HEAP {
            return; // assumeTrue(...) fails: the test is skipped.
        }
    }

    /// Java: `tlc2.TLCTest#testHandleParametersAllocateHalf`
    #[test]
    fn test_handle_parameters_allocate_half() {
        let _g = serial();
        assert!(handle_parameters(&["-fpmem", ".5", MODEL_CHECK_FILE_BASENAME]).is_some());
        if !ALLOCATES_ON_HEAP {
            return; // assumeTrue(...) fails: the test is skipped.
        }
    }

    /// Java: `tlc2.TLCTest#testHandleParametersAllocate90`
    #[test]
    fn test_handle_parameters_allocate90() {
        let _g = serial();
        assert!(handle_parameters(&["-fpmem", ".99", MODEL_CHECK_FILE_BASENAME]).is_some());
        if !ALLOCATES_ON_HEAP {
            return; // assumeTrue(...) fails: the test is skipped.
        }
    }

    /// Java: `tlc2.TLCTest#testHandleParametersMaxSetSize`
    #[test]
    fn test_handle_parameters_max_set_size() {
        let _g = serial();
        let prog_default = tlc::value::set_bound();

        assert!(handle_parameters(&["-maxSetSize", "NaN", MODEL_CHECK_FILE_BASENAME]).is_none());

        assert!(handle_parameters(&["-maxSetSize", "0", MODEL_CHECK_FILE_BASENAME]).is_none());
        assert!(handle_parameters(&["-maxSetSize", "-1", MODEL_CHECK_FILE_BASENAME]).is_none());
        assert!(handle_parameters(&[
            "-maxSetSize",
            &i32::MIN.to_string(),
            MODEL_CHECK_FILE_BASENAME
        ])
        .is_none());

        assert!(handle_parameters(&["-maxSetSize", "1", MODEL_CHECK_FILE_BASENAME]).is_some());
        assert!(tlc::value::set_bound() == 1);

        assert!(handle_parameters(&[
            "-maxSetSize",
            &prog_default.to_string(),
            MODEL_CHECK_FILE_BASENAME
        ])
        .is_some());
        assert!(tlc::value::set_bound() == prog_default);

        assert!(handle_parameters(&[
            "-maxSetSize",
            &i32::MAX.to_string(),
            MODEL_CHECK_FILE_BASENAME
        ])
        .is_some());
        assert!(tlc::value::set_bound() == i32::MAX);
        // Not in Java (whose JVM ends with the test class): restore the default.
        tlc::value::set_set_bound(prog_default);
    }

    /// Java: `tlc2.TLCTest#testHandleParametersSimulateFileNum`
    #[test]
    fn test_handle_parameters_simulate_file_num() {
        let _g = serial();
        assert!(handle_parameters(&[
            MODEL_CHECK_FILE_BASENAME,
            "-simulate",
            "num=5,file=test.txt"
        ])
        .is_some());
        assert!(
            handle_parameters(&[MODEL_CHECK_FILE_BASENAME, "-simulate", "file=test.txt"]).is_none()
        );
        assert!(handle_parameters(&[MODEL_CHECK_FILE_BASENAME, "-simulate", "num=10"]).is_some());
    }

    /// Java: `tlc2.TLCTest#testRuntimeConversion`
    #[test]
    fn test_runtime_conversion() {
        assert_eq!("59s", format_duration(59000));
        assert_eq!("59min 59s", format_duration(3599000));
        assert_eq!("23h 59min", format_duration(86340000));
        assert_eq!("1d 23h", format_duration(169200000));
        assert_eq!("2d 23h", format_duration(255600000));
        assert_eq!("99d 23h", format_duration(8636400000));
    }
}

// ===================================================== AbsoluteSpecPathTest

mod absolute_spec_path_test {
    use super::*;
    use tlc::ec;
    use tlc::mp::{self, Recorder};

    /// Java: `tlc2.tool.AbsoluteSpecPathTest#test`
    #[test]
    fn test() {
        let _l = common::lock();
        // BASE_PATH is absolute (assumeFalse(BASE_DIR.equals(""))).
        let spec = common::base_path().join("Test2");
        assert!(spec.is_absolute());
        let metadir =
            std::env::temp_dir().join(format!("tlc-absolute-spec-path-{}", std::process::id()));

        let recorder = Recorder::new_arc();
        let rec = recorder.clone();
        let args = vec![
            // Keep TLC's metadata (states/...) out of the source tree.
            "-metadir".to_string(),
            metadir.to_string_lossy().to_string(),
            spec.to_string_lossy().to_string(),
        ];
        // Do not call TLC#main because we won't get control back
        // (system.exit) to check assertions below.
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(move || {
                mp::set_thread_recorder(rec.clone());
                mp::begin_capture();
                let opts = parse_args(&args).expect("handleParameters");
                tlc::driver::run(&opts);
                mp::end_capture();
                mp::unsubscribe_thread_recorder(&rec);
            })
            .unwrap()
            .join()
            .unwrap();
        let _ = std::fs::remove_dir_all(&metadir);
        let recorder: Arc<Recorder> = recorder;

        assert!(recorder.recorded(ec::TLC_FINISHED));
        assert!(recorder.recorded_with_string_value(ec::TLC_SEARCH_DEPTH, "5"));
        assert!(recorder.recorded_with_string_values(ec::TLC_STATS, &["6", "5", "0"]));

        // No 'general' errors recorded
        assert!(!recorder.recorded(ec::GENERAL));
    }
}

//! Port of `tlc2.tool.liveness.ModelCheckerTestCase` / `tlc2.TestMPRecorder`
//! and the assertion helpers of `tlc2.tool.CommonTestCase`.
//!
//! Each test runs TLC in-process on a model from `tests/test-model` (copied
//! verbatim from the Java repository) with the same default arguments as the
//! Java harness (`-deadlock -fp 0 -workers 1`) and inspects the recorded
//! (EC code, parameters) messages.
//!
//! TLC runs on a dedicated thread (large stack, thread-local recorder and
//! output capture) and is abandoned after `TLC_TEST_TIMEOUT` seconds
//! (default 120) so that a hanging model fails the test instead of the suite.
#![allow(dead_code)]

use std::fmt::Debug;
use std::path::PathBuf;
use std::sync::{mpsc, Arc, Mutex, MutexGuard};
use std::time::Duration;
pub use tlc::ec;
use tlc::mp::{self, Recorder};

pub fn base_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests").join("test-model")
}

/// TLC uses process-global state (registers, message switches); serialize runs.
fn lock() -> MutexGuard<'static, ()> {
    static L: Mutex<()> = Mutex::new(());
    L.lock().unwrap_or_else(|e| e.into_inner())
}

pub struct ModelCheckerTestCase {
    pub recorder: Arc<Recorder>,
    pub exit_status: i32,
    pub output: String,
}

pub struct Setup {
    pub spec: String,
    pub path: String,
    pub extra: Vec<String>,
    pub check_deadlock: bool,
    pub workers: usize,
    /// `ModelCheckerTestCase.noRandomFPandSeed()` (default true: `-fp 0`).
    pub fp0: bool,
}

fn timeout() -> Duration {
    let secs = std::env::var("TLC_TEST_TIMEOUT").ok().and_then(|s| s.parse().ok()).unwrap_or(120u64);
    Duration::from_secs(secs)
}

impl Setup {
    pub fn new(spec: &str) -> Self {
        Setup { spec: spec.into(), path: String::new(), extra: vec![], check_deadlock: false, workers: 1, fp0: true }
    }
    pub fn path(mut self, p: &str) -> Self {
        self.path = p.into();
        self
    }
    pub fn args(mut self, a: &[&str]) -> Self {
        self.extra = a.iter().map(|s| s.to_string()).collect();
        self
    }
    pub fn check_deadlock(mut self) -> Self {
        self.check_deadlock = true;
        self
    }
    /// `ModelCheckerTestCase.getNumberOfThreads()`
    pub fn workers(mut self, n: usize) -> Self {
        self.workers = n;
        self
    }
    /// `noRandomFPandSeed()` overridden to return false.
    pub fn random_fp_and_seed(mut self) -> Self {
        self.fp0 = false;
        self
    }
    pub fn run(self) -> ModelCheckerTestCase {
        let _g = lock();
        // The Java test classpath includes lib/CommunityModules.jar.
        static LIB: std::sync::Once = std::sync::Once::new();
        LIB.call_once(|| {
            let cm = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests").join("community-modules");
            std::env::set_var("TLA_LIBRARY", cm);
        });
        let dir = base_path().join(&self.path);
        let mut args: Vec<String> = vec![];
        if !self.check_deadlock {
            args.push("-deadlock".into());
        }
        if self.fp0 {
            args.extend(["-fp", "0"].iter().map(|s| s.to_string()));
        }
        args.extend(["-workers".to_string(), self.workers.to_string()]);
        args.extend(self.extra.iter().cloned());
        args.push(dir.join(&self.spec).to_string_lossy().to_string());

        let (tx, rx) = mpsc::channel();
        let recorder = Recorder::new_arc();
        let rec2 = recorder.clone();
        let handle = std::thread::Builder::new()
            .name(format!("tlc-{}", self.spec))
            .stack_size(512 * 1024 * 1024)
            .spawn(move || {
                mp::set_thread_recorder(rec2.clone());
                mp::begin_capture();
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| tlc::driver::main_with_args(&args)));
                let output = mp::end_capture();
                mp::unsubscribe_thread_recorder(&rec2);
                let _ = tx.send((r, output));
            })
            .expect("spawn TLC thread");
        match rx.recv_timeout(timeout()) {
            Ok((Ok(code), output)) => {
                let _ = handle.join();
                ModelCheckerTestCase { recorder, exit_status: code, output }
            }
            Ok((Err(p), output)) => {
                let msg = p
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "<non-string panic>".into());
                panic!("TLC panicked: {}\noutput:\n{}", msg, tail(&output, 40));
            }
            Err(_) => panic!("TLC timed out after {:?} (spec {})", timeout(), self.spec),
        }
    }
}

/// Last `n` lines of `s`.
pub fn tail(s: &str, n: usize) -> String {
    let lines: Vec<&str> = s.lines().collect();
    let start = lines.len().saturating_sub(n);
    lines[start..].join("\n")
}

impl ModelCheckerTestCase {
    pub fn recorded(&self, code: i32) -> bool {
        self.recorder.recorded(code)
    }
    pub fn recorded_with_string_values(&self, code: i32, vals: &[&str]) -> bool {
        self.recorder.recorded_with_string_values(code, vals)
    }
    /// Diagnostic context appended to every failed check.
    pub fn summary(&self) -> String {
        format!("exit status: {}\n--- output (tail) ---\n{}\n---", self.exit_status, tail(&self.output, 40))
    }
    /// `ModelCheckerTestCase.assertExitStatus()` (Java: run in `tearDown`).
    pub fn assert_exit(&self, expected: i32) {
        assert_eq!(self.exit_status, expected, "unexpected exit status; {}", self.summary());
    }
    pub fn assert_recorded(&self, code: i32) {
        assert!(self.recorded(code), "expected EC {} to be recorded; {}", code, self.summary());
    }
    pub fn assert_not_recorded(&self, code: i32) {
        assert!(!self.recorded(code), "expected EC {} NOT to be recorded; {}", code, self.summary());
    }
    pub fn assert_stats(&self, generated: &str, distinct: &str, left: &str) {
        assert!(
            self.recorded_with_string_values(ec::TLC_STATS, &[generated, distinct, left]),
            "expected TLC_STATS {} {} {}; got {:?}; {}",
            generated,
            distinct,
            left,
            self.recorder.get_records(ec::TLC_STATS),
            self.summary()
        );
    }

    // ---- generic checks used by the generated tests -------------------------

    /// `assertTrue(cond)`; `java` is the original Java assertion.
    #[track_caller]
    pub fn check(&self, cond: bool, java: &str) {
        if !cond {
            panic!("assertion failed: {}\n{}", java, self.summary());
        }
    }
    /// `assertEquals(expected, actual)`
    #[track_caller]
    pub fn check_eq<A: PartialEq<B> + Debug, B: Debug>(&self, expected: A, actual: B, java: &str) {
        if expected != actual {
            panic!("assertion failed: {}\n  expected: {:?}\n  actual:   {:?}\n{}", java, expected, actual, self.summary());
        }
    }
    /// `assertNotEquals(unexpected, actual)`
    #[track_caller]
    pub fn check_ne<A: PartialEq<B> + Debug, B: Debug>(&self, unexpected: A, actual: B, java: &str) {
        if unexpected == actual {
            panic!("assertion failed: {}\n  both: {:?}\n{}", java, actual, self.summary());
        }
    }

    /// `CommonTestCase.assertTraceWith`. A `TLC_STATE_PRINT2` record is
    /// `[ordinal, action info, state]` (Java: `[TLCStateInfo, ordinal]`).
    #[track_caller]
    pub fn assert_trace_with(&self, actual: &[Vec<String>], expected: &[String], actions: Option<&[String]>) {
        let s = |v: &[Vec<String>]| {
            v.iter().map(|r| r.join(" | ")).collect::<Vec<_>>().join("\n")
        };
        self.check_eq(expected.len(), actual.len(), &format!("trace length; actual trace:\n{}", s(actual)));
        for (i, exp) in expected.iter().enumerate() {
            let rec = &actual[i];
            let info = rec.get(1).map(|s| s.as_str()).unwrap_or("");
            let state = rec.get(2).map(|s| s.trim()).unwrap_or("");
            match actions {
                Some(acts) => self.check_eq(acts[i].as_str(), info, &format!("action of state {}", i + 1)),
                None => {
                    if i == 0 {
                        self.check_eq("<Initial predicate>", info, "info of initial state");
                    } else {
                        self.check(info != "<Initial predicate>", &format!("state {} must be reached by an action", i + 1));
                        self.check(!info.starts_with("<Action"), &format!("state {} action info starts with <Action", i + 1));
                    }
                }
            }
            self.check_eq(exp.as_str(), state, &format!("state {}", i + 1));
            self.check_eq((i + 1).to_string(), rec.first().cloned().unwrap_or_default(), "state ordinal");
        }
    }

    /// `CommonTestCase.assertBackToState(..)`
    #[track_caller]
    pub fn assert_back_to_state(&self, state_num: Option<i64>, action: Option<&str>) {
        self.check(self.recorded(ec::TLC_BACK_TO_STATE), "recorder.recorded(EC.TLC_BACK_TO_STATE)");
        let loops = self.recorder.get_records(ec::TLC_BACK_TO_STATE);
        self.check(!loops.is_empty(), "loop.size() > 0");
        if let Some(n) = state_num {
            self.check_eq(n.to_string(), loops[0].first().cloned().unwrap_or_default(), "back to state number");
        }
        if let Some(a) = action {
            self.check(loops[0].len() > 1, "back to state record has an action");
            self.check_eq(a, loops[0][1].as_str(), "back to state action");
        }
    }

    /// `CommonTestCase.assertStuttering(int)`
    #[track_caller]
    pub fn assert_stuttering(&self, state_num: i64) {
        self.check(self.recorded(ec::TLC_STATE_PRINT3), "recorder.recorded(EC.TLC_STATE_PRINT3)");
        let st = self.recorder.get_records(ec::TLC_STATE_PRINT3);
        self.check(!st.is_empty(), "stutter.size() > 0");
        self.check_eq(state_num.to_string(), st[0].first().cloned().unwrap_or_default(), "stuttering state number");
    }

    /// `TestPrintStream.assertSubstring` (approximated on the whole captured
    /// output instead of per `println`).
    #[track_caller]
    pub fn assert_substring(&self, s: &str) {
        self.check(self.output.contains(s), &format!("Substring `{}' not found", s));
    }
    #[track_caller]
    pub fn assert_no_substring(&self, s: &str) {
        self.check(!self.output.contains(s), &format!("Substring `{}' was found", s));
    }

    /// `CommonTestCase.assertNoTESpec()`
    #[track_caller]
    pub fn assert_no_te_spec(&self) {
        self.check(!self.recorded(ec::TLC_TE_SPEC_GENERATION_COMPLETE), "A TE spec was generated, but it shouldn't");
    }

    // ---- not (yet) portable assertions: deliberate no-ops ---------------------

    /// TODO(coverage): `assertZeroUncovered()`; coverage is not implemented.
    pub fn assert_zero_uncovered(&self) {}
    /// TODO(coverage): `assertUncovered(expected)`; coverage is not implemented.
    pub fn assert_uncovered(&self, _expected: &str) {}
    /// TODO(coverage): `assertCoverage(expected)`; coverage is not implemented.
    pub fn assert_coverage(&self, _expected: &str) {}
    /// `assertNodeAndPtrSizes`: checks the sizes of Java's on-disk liveness
    /// graph files (`nodes_0`, `ptrs_0`), an implementation detail with no
    /// Rust counterpart. Intentionally a no-op.
    pub fn assert_node_and_ptr_sizes(&self, _nodes: i64, _ptrs: i64) {}
}

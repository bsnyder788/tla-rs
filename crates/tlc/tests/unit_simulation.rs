//! Hand ports of the Java JUnit tests of TLC's simulation mode
//! (`tlc::simulate`, the port of `tlc2.tool.Simulator` and
//! `SimulationWorker`):
//!
//! * `test/tlc2/tool/SimulationWorkerTest.java` (`SimulationWorker.getTrace`:
//!   `tlc::simulate::get_trace`),
//! * `test/tlc2/tool/SimulatorTest.java` (`Simulator.printBehavior`),
//! * `test/tlc2/tool/simulation/SimulationWorkerTest.java` (a worker run on
//!   `BasicMultiTrace`: `tlc::simulate::run_simulation_worker`),
//! * `test/tlc2/tool/simulation/SimulatorTest.java` and its subclass
//!   `SimulatorMultiThreadTest` (`new Simulator(...).simulate()`: TLC's
//!   `-simulate` mode run in-process, the main generator seeded with 0).

mod common;

use std::path::PathBuf;
use std::sync::{Arc, MutexGuard};

use tlc::ec;
use tlc::mp::{self, Recorder};
use tlc::value::Value;

/// The simulator's state (statistics, `TLCGet` hook) is process-wide.
fn serial() -> MutexGuard<'static, ()> {
    common::lock()
}

/// Runs `f` on a thread with a large stack (TLC's evaluator recurses).
fn on_big_stack<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap_or_else(|p| std::panic::resume_unwind(p))
}

fn basic_multi_trace_dir() -> PathBuf {
    common::base_path()
        .join("simulation")
        .join("BasicMultiTrace")
}

/// `new FastTool(dir, spec, config, resolver, Mode.Simulation)`.
fn tool(dir: &std::path::Path, spec: &str, config: &str) -> tlc::driver::Built {
    let mut o = tlc::driver::Options::new(dir.join(format!("{}.tla", spec)));
    o.config = Some(dir.join(format!("{}.cfg", config)));
    o.mode = tlc::driver::RunMode::Simulate;
    match tlc::driver::build(&o) {
        Ok(b) => b,
        Err((code, params)) => panic!("failed to process {}: {} {:?}", spec, code, params),
    }
}

// ================================================ tlc2.tool.SimulationWorkerTest

mod tool_simulation_worker_test {
    use tlc::simulate::get_trace;

    /// `EqualityDummyTLCState(fp, id)`: equal iff fingerprint and id are.
    #[derive(Clone, Copy, Debug, PartialEq)]
    struct EqualityDummyTLCState {
        fp: i64,
        id: i32,
    }

    fn st(fp: i64, id: i32) -> EqualityDummyTLCState {
        EqualityDummyTLCState { fp, id }
    }

    /// `sw.getTrace(t)` for the predecessor chain `chain` (the initial
    /// state first, `t` last): the trace's states with their level
    /// (`isInitial()`: level 1) and the index (in `chain`) of their
    /// predecessor.
    struct Trace {
        states: Vec<EqualityDummyTLCState>,
        chain_idx: Vec<usize>,
    }

    impl Trace {
        fn new(chain: &[EqualityDummyTLCState]) -> Trace {
            let idx = get_trace(chain, |a, b| a == b);
            Trace {
                states: idx.iter().map(|&i| chain[i]).collect(),
                chain_idx: idx,
            }
        }
        fn size(&self) -> usize {
            self.states.len()
        }
        fn is_initial(&self, i: usize) -> bool {
            // The i-th state of the trace has level i + 1.
            i == 0
        }
        /// `trace.elementAt(i).getPredecessor()`: an index into the chain.
        fn predecessor(&self, i: usize) -> Option<usize> {
            if i == 0 {
                None
            } else {
                Some(self.chain_idx[i - 1])
            }
        }
        fn finger_print(&self, i: usize) -> i64 {
            self.states[i].fp
        }
    }

    /// Java: `tlc2.tool.SimulationWorkerTest#testGetTraceTLCState0`
    #[test]
    fn test_get_trace_tlc_state0() {
        let trace = Trace::new(&[]);
        assert_eq!(0, trace.size());
    }

    /// Java: `tlc2.tool.SimulationWorkerTest#testGetTraceTLCState1`
    #[test]
    fn test_get_trace_tlc_state1() {
        let a = st(0, 0);
        let trace = Trace::new(&[a]);
        assert_eq!(1, trace.size());
        assert!(trace.is_initial(0));
        assert_eq!(None, trace.predecessor(0));
        assert_eq!(0, trace.finger_print(0));
    }

    /// Java: `tlc2.tool.SimulationWorkerTest#testGetTraceTLCState2`
    #[test]
    fn test_get_trace_tlc_state2() {
        let a = st(0, 0);
        let b = st(0, 0);
        let trace = Trace::new(&[a, b]);
        assert_eq!(1, trace.size());
        assert!(trace.is_initial(0));
        assert_eq!(None, trace.predecessor(0));
        assert_eq!(0, trace.finger_print(0));
    }

    /// Java: `tlc2.tool.SimulationWorkerTest#testGetTraceTLCState3`
    #[test]
    fn test_get_trace_tlc_state3() {
        let a = st(0, 0);
        let b = st(0, 0);
        let c = st(0, 0);
        let trace = Trace::new(&[a, b, c]);
        assert_eq!(1, trace.size());
        assert!(trace.is_initial(0));
        assert_eq!(None, trace.predecessor(0));
        assert_eq!(0, trace.finger_print(0));
    }

    /// Java: `tlc2.tool.SimulationWorkerTest#testGetTraceTLCState4`
    #[test]
    fn test_get_trace_tlc_state4() {
        let a = st(0, 0);
        let b = st(0, 0);
        let c = st(0, 0);
        let d = st(1, 1);
        let trace = Trace::new(&[a, b, c, d]);
        assert_eq!(2, trace.size());
        assert!(trace.is_initial(0));
        assert_eq!(0, trace.finger_print(0));
        assert_eq!(None, trace.predecessor(0));
        assert!(!trace.is_initial(1));
        assert_eq!(1, trace.finger_print(1));
        // assertSame(a, trace.elementAt(1).getPredecessor())
        assert_eq!(Some(0), trace.predecessor(1));
    }

    /// Java: `tlc2.tool.SimulationWorkerTest#testGetTraceTLCState5`
    #[test]
    fn test_get_trace_tlc_state5() {
        let a = st(0, 0);
        let b = st(0, 0);
        let c = st(0, 0);
        let d = st(1, 1);
        let e = st(2, 2);
        let trace = Trace::new(&[a, b, c, d, e]);
        assert_eq!(3, trace.size());
        assert!(trace.is_initial(0));
        assert_eq!(0, trace.finger_print(0));
        assert_eq!(None, trace.predecessor(0));
        assert!(!trace.is_initial(1));
        assert_eq!(1, trace.finger_print(1));
        assert_eq!(Some(0), trace.predecessor(1)); // a
        assert!(!trace.is_initial(2));
        assert_eq!(2, trace.finger_print(2));
        assert_eq!(Some(3), trace.predecessor(2)); // d
    }

    /// Java: `tlc2.tool.SimulationWorkerTest#testGetTraceTLCState6`
    #[test]
    fn test_get_trace_tlc_state6() {
        let a = st(0, 0);
        let b = st(0, 0);
        let c = st(0, 0);
        let d = st(1, 1);
        let e = st(1, 1);
        let trace = Trace::new(&[a, b, c, d, e]);
        assert_eq!(2, trace.size());
        assert!(trace.is_initial(0));
        assert_eq!(None, trace.predecessor(0));
        assert_eq!(0, trace.finger_print(0));
        assert!(!trace.is_initial(1));
        assert_eq!(1, trace.finger_print(1));
        assert_eq!(Some(0), trace.predecessor(1)); // a
    }
}

// ======================================================= tlc2.tool.SimulatorTest

mod tool_simulator_test {
    use super::*;

    /// Java: `tlc2.tool.SimulatorTest#testPrintBehaviorShouldPrintErrorState`
    #[test]
    fn test_print_behavior_should_print_error_state() {
        let _g = serial();
        let recorder = on_big_stack(|| {
            let recorder = Recorder::new_arc();
            mp::set_thread_recorder(recorder.clone());
            mp::begin_capture();
            // new Simulator(new FastTool(BASE_PATH + "Github726", ...), null, "",
            //     false, -1 /* traceDepth */, 0, null, new RandomGenerator(0), ...)
            let built = tool(&common::base_path(), "Github726", "Github726");
            // stateVec.addElement(TLCStateMut.Empty.createEmpty())
            let state_vec: Vec<Vec<Value>> = vec![vec![]];
            tlc::simulate::print_behavior_with_exception(
                &built.model,
                -1,
                &tlc::value::EvalError::new("TestException"),
                &state_vec,
            );
            mp::end_capture();
            mp::unsubscribe_thread_recorder(&recorder);
            recorder
        });
        assert!(recorder.recorded(ec::TLC_ERROR_STATE));
    }
}

// =========================================== tlc2.tool.simulation.SimulationWorkerTest

mod simulation_worker_test {
    use super::*;
    use tlc::simulate::{
        run_simulation_worker, SimulationWorkerError, SimulationWorkerResult, WorkerStatistics,
    };

    /// The results a worker put on its queue (`resultQueue.take()` in
    /// order) and its statistics.
    struct WorkerRun {
        results: std::collections::VecDeque<SimulationWorkerResult>,
        stats: WorkerStatistics,
        vars: Vec<String>,
    }

    impl WorkerRun {
        fn take(&mut self) -> SimulationWorkerResult {
            self.results
                .pop_front()
                .expect("resultQueue.take(): no result")
        }
    }

    /// `ToolIO.setUserDir(BASE_PATH/simulation/BasicMultiTrace)`, `new
    /// FastTool("", "BasicMultiTrace", config, ..., Mode.Simulation)`,
    /// `tool.getInitStates()`, `new SimulationWorker(0, tool, resultQueue,
    /// 0, traceDepth, traceNum, checkDeadlock, null, new NoOpLiveCheck(...))`,
    /// `worker.start(initStates)`, `worker.join()`. `interrupt_after`: the
    /// test calls `worker.interrupt()` after taking that many results.
    fn run_worker(
        config: &'static str,
        trace_depth: i32,
        trace_num: i64,
        check_deadlock: bool,
        interrupt_after: Option<usize>,
    ) -> WorkerRun {
        let _g = serial();
        on_big_stack(move || {
            let built = tool(&basic_multi_trace_dir(), "BasicMultiTrace", config);
            let m = &built.model;
            tlc::eval::runtime()
                .level
                .store(0, std::sync::atomic::Ordering::Relaxed);
            let mut init_states: Vec<Vec<Value>> = vec![];
            tlc::enumerate::init_states(&m.spec, &m.init, &mut |st: &[Option<Value>]| {
                init_states.push(st.iter().map(|v| v.clone().unwrap()).collect());
                Ok(true)
            })
            .unwrap();
            let mut results = std::collections::VecDeque::new();
            mp::begin_capture();
            let stats = run_simulation_worker(
                m,
                None,
                &init_states,
                0,
                trace_depth,
                trace_num,
                check_deadlock,
                &mut |r| {
                    results.push_back(r);
                    interrupt_after.is_none_or(|n| results.len() < n)
                },
            );
            mp::end_capture();
            WorkerRun {
                results,
                stats,
                vars: m.spec.vars.iter().map(|v| v.to_string()).collect(),
            }
        })
    }

    /// `getStateVal(s, name)`: `s.getVals().get(name).toString()`.
    fn get_state_val(run: &WorkerRun, err: &SimulationWorkerError, i: usize, name: &str) -> String {
        let k = run.vars.iter().position(|v| v == name).unwrap();
        err.state_trace[i].vals[k]
            .as_ref()
            .map(|v| v.to_string())
            .unwrap_or_else(|| "null".into())
    }

    fn is_error(r: &SimulationWorkerResult) -> bool {
        r.is_some()
    }

    #[track_caller]
    fn error(r: SimulationWorkerResult) -> SimulationWorkerError {
        r.expect("res.isError()")
    }

    /// `assertTrue(err.stateTrace.elementAt(0).isInitial())` and every
    /// state's level is its position + 1.
    #[track_caller]
    fn assert_levels(err: &SimulationWorkerError) {
        assert_eq!(1, err.state_trace[0].level);
        assert!(err
            .state_trace
            .iter()
            .enumerate()
            .all(|(i, s)| s.level == i as i32 + 1));
    }

    /// The `(depth, branch)` values of the states of `err`'s trace.
    #[track_caller]
    fn assert_trace(run: &WorkerRun, err: &SimulationWorkerError, expected: &[(&str, &str)]) {
        for (i, (depth, branch)) in expected.iter().enumerate() {
            assert_eq!(
                *depth,
                get_state_val(run, err, i, "depth"),
                "depth of state {}",
                i
            );
            assert_eq!(
                *branch,
                get_state_val(run, err, i, "branch"),
                "branch of state {}",
                i
            );
        }
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testSuccessfulRun`
    #[test]
    fn test_successful_run() {
        let mut run = run_worker("MC", 100, 1000, false, None);
        let res = run.take();
        assert!(!is_error(&res));
        assert!(run.results.is_empty());
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testInvariantViolation`
    #[test]
    fn test_invariant_violation() {
        let max_trace_num = 3;
        let mut run = run_worker("MCInv", 100, max_trace_num, false, None);
        let err = error(run.take());
        assert_eq!(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, err.error_code);
        assert_eq!(4, err.state_trace.len());
        assert_levels(&err);
        // Check the generated trace.
        assert_trace(
            &run,
            &err,
            &[("0", "0"), ("0", "6"), ("1", "6"), ("2", "6")],
        );

        // The worker should continue to generate random traces even after an
        // invariant violation, so we should be able to receive more results.
        let err = error(run.take());
        assert_eq!(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, err.error_code);
        assert_eq!(4, err.state_trace.len());
        assert_levels(&err);
        assert_trace(&run, &err, &[("0", "0"), ("0", "2"), ("1", "2")]);

        let err = error(run.take());
        assert_eq!(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, err.error_code);
        assert_eq!(4, err.state_trace.len());
        assert_levels(&err);
        assert_trace(
            &run,
            &err,
            &[("0", "0"), ("0", "5"), ("1", "5"), ("2", "5")],
        );

        // The worker should push one final OK result onto the queue upon termination.
        let res = run.take();
        assert!(!is_error(&res));
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testActionPropertyViolation`
    #[test]
    fn test_action_property_violation() {
        let mut run = run_worker("MCActionProp", 100, 100, false, None);
        let err = error(run.take());
        assert_eq!(ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR, err.error_code);
        assert_eq!(3, err.state_trace.len());
        assert_levels(&err);
        assert_trace(&run, &err, &[("0", "0"), ("0", "6"), ("1", "6")]);

        // Check another result.
        let err = error(run.take());
        assert_eq!(ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR, err.error_code);
        assert_eq!(3, err.state_trace.len());
        assert_levels(&err);
        assert_trace(&run, &err, &[("0", "0"), ("0", "10"), ("1", "10")]);
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testInvariantBadEval`
    #[test]
    fn test_invariant_bad_eval() {
        let mut run = run_worker("MCBadInvNonInitState", 100, 100, false, None);
        let err = error(run.take());
        assert_eq!(ec::TLC_INVARIANT_EVALUATION_FAILED, err.error_code);
        assert_eq!(2, err.state_trace.len());
        assert_levels(&err);
        assert_trace(&run, &err, &[("0", "0"), ("0", "1")]);
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testActionPropertyBadEval`
    #[test]
    fn test_action_property_bad_eval() {
        let mut run = run_worker("MCActionPropBadEval", 100, 100, false, None);
        let err = error(run.take());
        assert_eq!(ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED, err.error_code);
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testUnderspecifiedNext`
    #[test]
    fn test_underspecified_next() {
        let mut run = run_worker("MCUnderspecNext", 100, 100, false, None);
        let err = error(run.take());
        assert_eq!(ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT, err.error_code);
        assert_eq!(2, err.state_trace.len());
        assert_levels(&err);
        assert_eq!("0", get_state_val(&run, &err, 0, "depth"));
        assert_eq!("0", get_state_val(&run, &err, 0, "branch"));
        // assertEquals(null, err.stateTrace.last().getVals().get("depth"))
        let k = run.vars.iter().position(|v| v == "depth").unwrap();
        assert!(err.state_trace.last().unwrap().vals[k].is_none());
        assert_eq!("0", get_state_val(&run, &err, 1, "branch"));
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testDeadlock`
    #[test]
    fn test_deadlock() {
        let mut run = run_worker("MC", 100, 100, true, None);
        let err = error(run.take());
        assert_eq!(ec::TLC_DEADLOCK_REACHED, err.error_code);
        assert_eq!(7, err.state_trace.len());
        assert_levels(&err);
        assert_trace(
            &run,
            &err,
            &[
                ("0", "0"),
                ("0", "6"),
                ("1", "6"),
                ("2", "6"),
                ("3", "6"),
                ("4", "6"),
                ("5", "6"),
            ],
        );
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testModelStateConstraint`
    #[test]
    fn test_model_state_constraint() {
        let mut run = run_worker("MCWithConstraint", 100, 100, false, None);
        let res = run.take();
        assert!(!is_error(&res));
        assert!(run.results.is_empty());
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testModelActionConstraint`
    #[test]
    fn test_model_action_constraint() {
        let mut run = run_worker("MCWithActionConstraint", 100, 100, false, None);
        let res = run.take();
        assert!(!is_error(&res));
        assert!(run.results.is_empty());
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testWorkerInterruption`
    #[test]
    fn test_worker_interruption() {
        // If we set the trace limit to the max, the worker should effectively
        // run forever. We verify that after it generates a result, we can
        // cancel it and the worker will terminate.
        let trace_num = i64::MAX;
        // Check one result, then cancel the worker (worker.interrupt()).
        let mut run = run_worker("MCInv", 100, trace_num, false, Some(1));
        let err = error(run.take());
        assert_eq!(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, err.error_code);
        assert_eq!(4, err.state_trace.len());
        assert_levels(&err);
        // The worker terminated (worker.join(); !worker.isAlive()) with the
        // OK result of an interrupted worker.
        assert!(!is_error(&run.take()));
        assert!(run.results.is_empty());
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testTraceDepthObeyed`
    #[test]
    fn test_trace_depth_obeyed() {
        // At this trace depth, the worker should never find the invariant violation.
        let trace_depth = 1;
        let mut run = run_worker("MCInv", trace_depth, 100, false, None);
        let res = run.take();
        assert!(!is_error(&res));
        assert!(run.results.is_empty());
    }

    /// Java: `tlc2.tool.simulation.SimulationWorkerTest#testStateAndTraceGenerationCount`
    #[test]
    fn test_state_and_trace_generation_count() {
        // Have the worker generate a specified number of traces of a fixed length.
        let trace_depth = 5;
        let trace_num = 5;
        let run = run_worker("MC", trace_depth, trace_num, false, None);
        assert_eq!(70, run.stats.num_of_gen_states);
        assert_eq!(5, run.stats.num_of_gen_traces);
        // With traces all length 5, mean is 5 and m2 is 0, hence m2AndMean = 5
        assert_eq!(5, run.stats.m2_and_mean);
    }
}

// ============================================ tlc2.tool.simulation.SimulatorTest

/// `runSimulatorTest(spec, config, deadlock, traceDepth, traceNum)` with
/// `numWorkers()` workers: `new Simulator(..., rng = new RandomGenerator(0),
/// ...)` and `simulate()`, i.e. TLC's `-simulate` mode with seed 0.
fn run_simulator_test(
    config: &str,
    deadlock: bool,
    trace_depth: i32,
    trace_num: i64,
    workers: usize,
    continuation: bool,
) -> Arc<Recorder> {
    let _g = serial();
    let dir = basic_multi_trace_dir();
    let metadir = std::env::temp_dir().join(format!(
        "tlc-unit-simulator-{}-{}",
        std::process::id(),
        config
    ));
    let mut args: Vec<String> = vec![
        "-simulate".into(),
        format!("num={}", trace_num),
        "-depth".into(),
        trace_depth.to_string(),
        "-seed".into(),
        "0".into(),
        "-workers".into(),
        workers.to_string(),
        "-config".into(),
        dir.join(format!("{}.cfg", config))
            .to_string_lossy()
            .to_string(),
        // The Simulator alone writes no trace exploration spec.
        "-noGenerateSpecTE".into(),
        "-metadir".into(),
        metadir.to_string_lossy().to_string(),
    ];
    if !deadlock {
        args.push("-deadlock".into());
    }
    if continuation {
        // TLCGlobals.continuation = true
        args.push("-continue".into());
    }
    args.push(
        dir.join("BasicMultiTrace.tla")
            .to_string_lossy()
            .to_string(),
    );
    let recorder = on_big_stack(move || {
        // public SimulatorTest() { MP.setRecorder(recorder); }
        let recorder = Recorder::new_arc();
        mp::set_thread_recorder(recorder.clone());
        mp::begin_capture();
        let opts = tlc::driver::parse_args(&args).expect("parameters");
        tlc::driver::run(&opts);
        mp::end_capture();
        mp::unsubscribe_thread_recorder(&recorder);
        recorder
    });
    let _ = std::fs::remove_dir_all(&metadir);
    recorder
}

macro_rules! simulator_tests {
    ($workers:expr) => {
        /// Java: `tlc2.tool.simulation.SimulatorTest#testSuccessfulSimulation`
        #[test]
        fn test_successful_simulation() {
            let recorder = run_simulator_test("MC", false, 100, 100, $workers, false);
            assert!(!recorder.recorded(ec::TLC_INVARIANT_VIOLATED_INITIAL));
            assert!(recorder.recorded(ec::TLC_PROGRESS_SIMU));
            assert!(recorder.recorded(ec::TLC_STATS_SIMU));
        }

        /// Java: `tlc2.tool.simulation.SimulatorTest#testInvariantViolationInitialState`
        #[test]
        fn test_invariant_violation_initial_state() {
            let recorder = run_simulator_test("MCInvInitState", false, 100, 100, $workers, false);
            assert!(recorder
                .recorded_with_string_value(ec::TLC_INVARIANT_VIOLATED_INITIAL, "InvInitState"));
        }

        /// Java: `tlc2.tool.simulation.SimulatorTest#testInvariantViolation`
        #[test]
        fn test_invariant_violation() {
            let recorder = run_simulator_test("MCInv", false, 100, 100, $workers, false);
            assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
            assert!(recorder.recorded_with_string_value(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
        }

        /// Java: `tlc2.tool.simulation.SimulatorTest#testInvariantBadEvalInitState`
        #[test]
        fn test_invariant_bad_eval_init_state() {
            let recorder =
                run_simulator_test("MCBadInvInitState", false, 100, 100, $workers, false);
            assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
            assert!(recorder.recorded(ec::TLC_INITIAL_STATE));
        }

        /// Java: `tlc2.tool.simulation.SimulatorTest#testInvariantBadEvalNonInitState`
        #[test]
        fn test_invariant_bad_eval_non_init_state() {
            let recorder =
                run_simulator_test("MCBadInvNonInitState", false, 100, 100, $workers, false);
            assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
            assert!(recorder.recorded_with_string_value(
                ec::TLC_INVARIANT_EVALUATION_FAILED,
                "InvBadEvalNonInitState"
            ));
        }

        /// Java: `tlc2.tool.simulation.SimulatorTest#testUnderspecifiedInit`
        #[test]
        fn test_underspecified_init() {
            let recorder = run_simulator_test("MCUnderspecInit", false, 100, 100, $workers, false);
            assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
            assert!(recorder.recorded(ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL));
        }

        /// Java: `tlc2.tool.simulation.SimulatorTest#testInvariantViolationContinue`
        #[test]
        fn test_invariant_violation_continue() {
            let recorder = run_simulator_test("MCInv", false, 100, 100, $workers, true);
            assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
            assert!(recorder.recorded_with_string_value(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
        }

        /// Java: `tlc2.tool.simulation.SimulatorTest#testDontContinueOnRuntimeSpecError`
        #[test]
        fn test_dont_continue_on_runtime_spec_error() {
            // We should only continue simulating if a worker encounters a
            // safety or liveness violation. Errors in the spec e.g. runtime
            // evaluation errors should terminate all workers, even if
            // continue=true. We set the traceCnt to something extremely
            // high, so that this test should hang if the simulator does not
            // terminate on the first error.
            let recorder =
                run_simulator_test("MCBadInvNonInitState", false, 100, i64::MAX, $workers, true);
            assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
            assert!(recorder.recorded_with_string_value(
                ec::TLC_INVARIANT_EVALUATION_FAILED,
                "InvBadEvalNonInitState"
            ));
        }

        /// Java: `tlc2.tool.simulation.SimulatorTest#testLivenessViolation`
        #[test]
        fn test_liveness_violation() {
            let recorder = run_simulator_test("MCLivenessProp", false, 100, 100, $workers, false);
            assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
            assert!(recorder.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED));
            assert!(recorder.recorded(ec::TLC_COUNTER_EXAMPLE));
        }

        /// Java: `tlc2.tool.simulation.SimulatorTest#testLivenessViolationIgnoresContinue`
        #[test]
        fn test_liveness_violation_ignores_continue() {
            // We should always terminate after the first liveness violation,
            // regardless of the "continue" parameter.
            let recorder =
                run_simulator_test("MCLivenessProp", false, 100, i64::MAX, $workers, true);
            assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
            assert!(recorder.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED));
            assert!(recorder.recorded(ec::TLC_COUNTER_EXAMPLE));
        }
    };
}

mod simulator_test {
    use super::*;
    simulator_tests!(1);
}

/// `SimulatorMultiThreadTest extends SimulatorTest` with `numWorkers() = 4`:
/// the inherited tests (`// Java:` lines name the subclass).
mod simulator_multi_thread_test {
    use super::*;

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testSuccessfulSimulation`
    #[test]
    fn test_successful_simulation() {
        let recorder = run_simulator_test("MC", false, 100, 100, 4, false);
        assert!(!recorder.recorded(ec::TLC_INVARIANT_VIOLATED_INITIAL));
        assert!(recorder.recorded(ec::TLC_PROGRESS_SIMU));
        assert!(recorder.recorded(ec::TLC_STATS_SIMU));
    }

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testInvariantViolationInitialState`
    #[test]
    fn test_invariant_violation_initial_state() {
        let recorder = run_simulator_test("MCInvInitState", false, 100, 100, 4, false);
        assert!(
            recorder.recorded_with_string_value(ec::TLC_INVARIANT_VIOLATED_INITIAL, "InvInitState")
        );
    }

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testInvariantViolation`
    #[test]
    fn test_invariant_violation() {
        let recorder = run_simulator_test("MCInv", false, 100, 100, 4, false);
        assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
        assert!(recorder.recorded_with_string_value(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
    }

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testInvariantBadEvalInitState`
    #[test]
    fn test_invariant_bad_eval_init_state() {
        let recorder = run_simulator_test("MCBadInvInitState", false, 100, 100, 4, false);
        assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
        assert!(recorder.recorded(ec::TLC_INITIAL_STATE));
    }

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testInvariantBadEvalNonInitState`
    #[test]
    fn test_invariant_bad_eval_non_init_state() {
        let recorder = run_simulator_test("MCBadInvNonInitState", false, 100, 100, 4, false);
        assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
        assert!(recorder.recorded_with_string_value(
            ec::TLC_INVARIANT_EVALUATION_FAILED,
            "InvBadEvalNonInitState"
        ));
    }

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testUnderspecifiedInit`
    #[test]
    fn test_underspecified_init() {
        let recorder = run_simulator_test("MCUnderspecInit", false, 100, 100, 4, false);
        assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
        assert!(recorder.recorded(ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL));
    }

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testInvariantViolationContinue`
    #[test]
    fn test_invariant_violation_continue() {
        let recorder = run_simulator_test("MCInv", false, 100, 100, 4, true);
        assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
        assert!(recorder.recorded_with_string_value(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
    }

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testDontContinueOnRuntimeSpecError`
    #[test]
    fn test_dont_continue_on_runtime_spec_error() {
        let recorder = run_simulator_test("MCBadInvNonInitState", false, 100, i64::MAX, 4, true);
        assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
        assert!(recorder.recorded_with_string_value(
            ec::TLC_INVARIANT_EVALUATION_FAILED,
            "InvBadEvalNonInitState"
        ));
    }

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testLivenessViolation`
    #[test]
    fn test_liveness_violation() {
        let recorder = run_simulator_test("MCLivenessProp", false, 100, 100, 4, false);
        assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
        assert!(recorder.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED));
        assert!(recorder.recorded(ec::TLC_COUNTER_EXAMPLE));
    }

    /// Java: `tlc2.tool.simulation.SimulatorMultiThreadTest#testLivenessViolationIgnoresContinue`
    #[test]
    fn test_liveness_violation_ignores_continue() {
        let recorder = run_simulator_test("MCLivenessProp", false, 100, i64::MAX, 4, true);
        assert!(recorder.recorded_with_string_value(ec::TLC_COMPUTING_INIT_PROGRESS, "1"));
        assert!(recorder.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED));
        assert!(recorder.recorded(ec::TLC_COUNTER_EXAMPLE));
    }
}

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

pub mod dbg;
pub mod overrides;
pub mod values;
#[allow(unused_imports)]
pub use values::{state_vals, Val};

use std::fmt::Debug;
use std::path::PathBuf;
use std::sync::{mpsc, Arc, Mutex, MutexGuard};
use std::time::Duration;
pub use tlc::ec;
use tlc::mp::{self, Recorder};

/// `Runtime.getRuntime().availableProcessors()` (`-workers auto`).
pub fn available_processors() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

pub fn base_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("test-model")
}

/// TLC uses process-global state (registers, message switches); serialize runs.
pub fn lock() -> MutexGuard<'static, ()> {
    static L: Mutex<()> = Mutex::new(());
    L.lock().unwrap_or_else(|e| e.into_inner())
}

pub struct ModelCheckerTestCase {
    pub recorder: Arc<Recorder>,
    pub exit_status: i32,
    pub output: String,
    /// TLC ran with `-debugger` (Java: `TLCState.Empty instanceof TLCStateMutExt`).
    pub extended: bool,
    /// The `TLCSet` registers of every worker at the end of the run
    /// (`registers[i][w]`: register `i` of worker `w`; Java:
    /// `TLCGlobals.mainChecker.getAllValue(i)`).
    pub registers: Vec<Vec<Option<tlc::value::Value>>>,
    /// `getStateWriter()` overridden to observe the flags of the
    /// `writeState(state, successor, stateFlags, action, pred)` calls: their
    /// union (see `Setup::record_state_writer_flags`).
    pub state_writer_flags: u16,
    /// What `Print`/`PrintT` wrote to `TLC.OUTPUT` (`Setup::tlc_output`),
    /// one string per `write(String)` (Java: the test writer's `log`).
    pub tlc_output_log: Vec<String>,
}

pub struct Setup {
    /// `AbstractChecker.LIVENESS_TESTING_IMPLEMENTATION = true` (a static
    /// initializer of the test class): `AddAndCheckLiveCheck`.
    pub liveness_testing: bool,
    pub spec: String,
    pub path: String,
    pub extra: Vec<String>,
    pub check_deadlock: bool,
    pub workers: usize,
    /// `ModelCheckerTestCase.noRandomFPandSeed()` (default true: `-fp 0`).
    pub fp0: bool,
    /// `ModelCheckerTestCase.noGenerateSpec()` (default false: the Java
    /// harness runs TLC with `-generateSpecTE -teSpecOutDir ...`).
    pub no_generate_spec: bool,
    /// Name of the test whose per-test overrides (`NO_DEBUGGER`) apply
    /// (default: the running test).
    pub name: Option<String>,
    /// Simple name of the Java test class (`getTESpecOutDir()` writes
    /// `<class>TTrace.tla`); defaults to the running test's name.
    pub java_class: Option<String>,
    /// Additional module search paths (Java: `getResolver()`).
    pub lib_paths: Vec<PathBuf>,
    /// `TTraceModelCheckerTestCase`: the original test, run first to
    /// generate the TE spec that this test checks.
    pub pre: Option<Box<Setup>>,
    /// Directory into which the TE spec is generated.
    pub te_dir: Option<PathBuf>,
    /// `getTESpecOutDir()` overridden: the `-teSpecOutDir` argument verbatim
    /// (e.g. a directory, in which case the TE spec is named
    /// `<Spec>_TTrace_<secs>.tla`).
    pub te_spec_out: Option<PathBuf>,
    /// Directory of the spec if not in `test-model` (the TE spec checked by
    /// a `TTraceModelCheckerTestCase`).
    pub spec_dir: Option<PathBuf>,
    /// `pcal.PCalModelCheckerTestCase`: run the PlusCal translator with these
    /// extra arguments before TLC.
    pub pcal: Option<Vec<String>>,
    /// `ModelCheckerTestCase.doCoverage()` (default true: `-coverage 1`).
    pub coverage: bool,
    /// `ModelCheckerTestCase.doDumpTrace()` (default true: `-dumpTrace json
    /// <metaRoot>/<test>.json`).
    pub dump_trace: bool,
    /// `ModelCheckerTestCase.doDump()` (default true: `-dump dot
    /// ${metadir}/<test>.dot`).
    pub dump_dot: bool,
    /// `ModelCheckerTestCase.doCheckpoint()` (default 0: `-checkpoint 0`).
    pub checkpoint: i64,
    /// `System.setProperty("tlc2.TLC.stopAfter", n)` in `setUp()`.
    pub stop_after: Option<i64>,
    /// `setUp()` extracts `<test-model>/<dir>/<zip>` into `<dir>` (a
    /// pre-made checkpoint): the port extracts it into a temporary
    /// directory and redirects arguments under `${BASE_DIR}/test-model/<dir>/`
    /// there.
    pub unzip: Option<(String, String)>,
    /// `runWithDebugger()` overridden to return false.
    pub no_debugger: bool,
    /// User operator overrides (Java: override classes on the classpath).
    pub overrides: Option<Arc<tlc::overrides::UserOverrides>>,
    /// Jars on the classpath whose TLA+ modules TLC resolves (extracted
    /// into a temporary directory added to the module search path).
    pub lib_jars: Vec<PathBuf>,
    /// `beforeSetUp()` replaces the state queue (`IStateQueue.Factory.sq`):
    /// see `tlc::parallel::QueueHook`.
    pub queue_hook: Option<Arc<dyn tlc::parallel::QueueHook>>,
    /// `tlc2.module.TLC.OUTPUT = <writer>` (a writer that logs what `Print`
    /// and `PrintT` write; see `ModelCheckerTestCase::tlc_output_log`).
    pub tlc_output: bool,
    /// `beforeSetUp()` rewrites a file of the model directory (and
    /// `beforeTearDown()` restores it): the file and its (token,
    /// replacement) pairs. The port rewrites a copy of the directory.
    pub model_edits: Option<(String, Vec<(String, String)>)>,
    /// `getStateWriter()` wraps the `-dump` writer to observe the flags it
    /// is written with.
    pub record_state_writer_flags: bool,
    /// `getLivenessThreshold()` overridden to return TLC's default
    /// (`TLCGlobals.livenessThreshold`) instead of `Double.MAX_VALUE`.
    pub default_liveness_threshold: bool,
    /// `System.setProperty(name, value)` in the test's constructor (the port
    /// reads Java system properties from the environment); set while TLC runs.
    pub system_properties: Vec<(String, String)>,
}

/// Tests whose Java class overrides `ModelCheckerTestCase.runWithDebugger()`
/// to return false (all other single-worker tests run TLC with `-debugger`,
/// under which initial states are labelled with the initial predicate).
const NO_DEBUGGER: &[&str] = &[
    "diff_trace_lasso_test",
    "diff_trace_safety_prop_test",
    "diff_trace_type_change_test",
    "github297_test",
    "github602_test",
    "random_element_simulation_test",
    "tlc_set_multi_sim_test",
    "action_composition_distributive_a_test",
    "action_composition_distributive_b_test",
    "alias_safety_test",
    "cdot_with_context_a_test",
    "cdot_with_context_b_test",
    "cdot_with_context_c_test",
    "cdot_with_context_d_test",
    "chained_cdots_test",
    "cyclic_redefine_init_test",
    "cyclic_redefine_instance_test",
    "cyclic_redefine_next_test",
    "cyclic_redefine_op_test",
    "cyclic_redefine_sub_action_test",
    "cyclic_redefine_vars_test",
    "examples_aba_asyn_byz_test",
    "examples_acpnbtlc_test",
    "examples_async_termination_detection_test",
    "examples_bcast_byz_test",
    "examples_bcast_folklore_test",
    "examples_blocking_queue_poison_apple_test",
    "examples_buffered_random_access_file_test",
    "examples_cf1s_folklore_test",
    "examples_coffee_can100_beans_test",
    "examples_environment_controller_test",
    "examples_ewd840_test",
    "examples_ewd998_chan_id_test",
    "examples_ewd998_test",
    "examples_huang_test",
    "examples_live_hour_clock_test",
    "examples_lock_hs_test",
    "examples_mc_alternating_bit_test",
    "examples_mc_distributed_replicated_log_test",
    "examples_mc_live_internal_memory_test",
    "examples_mc_live_write_through_cache_test",
    "examples_mc_write_through_cache_test",
    "examples_mc_yo_yo_no_pruning_test",
    "examples_mcewd687a_test",
    "examples_nbacg_guer01_test",
    "examples_prisoners_test",
    "examples_scheduling_allocator_test",
    "examples_sdp_attack_new_solution_test",
    "examples_sdp_attack_test",
    "examples_simple_allocator_test",
    "examples_single_lane_bridge_test",
    "examples_span_tree_random_test",
    "examples_span_tree_test",
    "examples_sync_termination_detection_test",
    "github1037_test",
    "github1145b_test",
    "github1161_test",
    "github1161_violated_test",
    "github1191_test",
    "github1191a_test",
    "github1302_test",
    "github1302b_test",
    "github1302c_test",
    "github1389_counting_test",
    "github1389_loops_test",
    "github1389_state_guard_test",
    "github1389_test",
    "github1389_violated_b_test",
    "github1389_violated_c_test",
    "github1389_violated_test",
    "github1445_test",
    "github1445b_sim_test",
    "github1445b_test",
    "github1445c_test",
    "github1445d_test",
    "github1445e_test",
    "github1445f_test",
    "github1445g_test",
    "github1445h_test",
    "github1445i_sim_test",
    "github1445i_test",
    "github1445j_test",
    "github1445k_test",
    "github1445l_test",
    "github1455_test",
    "github680a_test",
    "github680b_test",
    "github680c_test",
    "github725_test",
    "github725b_test",
    "github725c_test",
    "github725d_test",
    "github725e_test",
    "github725f_test",
    "github725g_test",
    "github725h_test",
    "github726_test",
    "github790_test",
    "github807_test",
    "github858_test",
    "github866_test",
    "github971a_test",
    "github971b_test",
    "github971c_test",
    "github971d_test",
    "github971e_test",
    "initial_liveness_evaluation_error_invariant_only_test",
    "initial_liveness_evaluation_error_test",
    "let_def1_boxed_test",
    "let_def1_boxedb_test",
    "let_def2_boxed_test",
    "let_def2_boxedb_test",
    "module_semantics_assume_test",
    "temporal_double_negation_always_double_negation_test_valid_property",
    "temporal_double_negation_always_dual_test_valid_property",
    "temporal_double_negation_eventually_double_negation_test_valid_property",
    "temporal_double_negation_fair_eventually_double_negation_test_valid_property",
    "temporal_double_negation_fair_leads_to_dual_test_valid_property",
    "temporal_double_negation_implication_double_negation_test_valid_property",
    "temporal_double_negation_implication_tautology_test_valid_property",
    "temporal_double_negation_leads_to_dual_test_valid_property",
    "tlc_ext_test",
    "undeclared_recursion_test",
    "value_semantics_assume_test",
];

/// `FooBarTest` -> `foo_bar_test` (the generator's test names).
fn snake_case(n: &str) -> String {
    let c: Vec<char> = n.chars().collect();
    let mut out = String::new();
    for i in 0..c.len() {
        let up = c[i].is_ascii_uppercase();
        if up && i > 0 {
            let prev_lower = c[i - 1].is_ascii_lowercase() || c[i - 1].is_ascii_digit();
            let next_lower = c.get(i + 1).is_some_and(|x| x.is_ascii_lowercase());
            if prev_lower || (c[i - 1].is_ascii_uppercase() && next_lower) {
                out.push('_');
            }
        }
        out.push(c[i].to_ascii_lowercase());
    }
    out
}

/// A TCP port nobody listens on (for `-debugger port=N`).
pub fn free_port() -> u16 {
    std::net::TcpListener::bind(("0.0.0.0", 0))
        .and_then(|l| l.local_addr())
        .map(|a| a.port())
        .unwrap_or(4712)
}

/// Name of the running test (libtest names the test thread after the test).
fn test_name() -> String {
    std::thread::current()
        .name()
        .unwrap_or("")
        .rsplit("::")
        .next()
        .unwrap_or("")
        .to_string()
}

fn timeout() -> Duration {
    let secs = std::env::var("TLC_TEST_TIMEOUT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(120u64);
    Duration::from_secs(secs)
}

impl Setup {
    pub fn new(spec: &str) -> Self {
        Setup {
            liveness_testing: false,
            spec: spec.into(),
            path: String::new(),
            extra: vec![],
            check_deadlock: false,
            workers: 1,
            fp0: true,
            no_generate_spec: false,
            name: None,
            java_class: None,
            lib_paths: vec![],
            pre: None,
            te_dir: None,
            te_spec_out: None,
            spec_dir: None,
            pcal: None,
            coverage: true,
            dump_trace: true,
            dump_dot: true,
            checkpoint: 0,
            stop_after: None,
            unzip: None,
            no_debugger: false,
            overrides: None,
            lib_jars: vec![],
            model_edits: None,
            record_state_writer_flags: false,
            default_liveness_threshold: false,
            system_properties: vec![],
            queue_hook: None,
            tlc_output: false,
        }
    }
    /// `beforeSetUp()`: `Files.deleteIfExists(path)` (`states/...` is under
    /// [`meta_root`], like TLC's arguments).
    pub fn delete_before(self, path: &str) -> Self {
        let _ = std::fs::remove_file(harness_path(path));
        self
    }
    /// `tlc2.module.TLC.OUTPUT = writer` in the test's constructor.
    pub fn tlc_output(mut self) -> Self {
        self.tlc_output = true;
        self
    }
    /// `IStateQueue.Factory.sq = ...` in `beforeSetUp()`.
    pub fn queue_hook(mut self, h: Arc<dyn tlc::parallel::QueueHook>) -> Self {
        self.queue_hook = Some(h);
        self
    }
    /// `System.setProperty(name, value)` for the run.
    pub fn system_property(mut self, name: &str, value: &str) -> Self {
        self.system_properties.push((name.into(), value.into()));
        self
    }
    /// `getLivenessThreshold()` returns `TLCGlobals.livenessThreshold`:
    /// liveness is checked periodically on the incomplete state graph.
    pub fn default_liveness_threshold(mut self) -> Self {
        self.default_liveness_threshold = true;
        self
    }
    /// `getStateWriter(sw)` overridden to return the same `-dump` writer
    /// that notes the flags of its `writeState(state, successor,
    /// stateFlags, action, pred)` calls (`ModelCheckerTestCase::
    /// state_writer_flagged`).
    pub fn record_state_writer_flags(mut self) -> Self {
        self.record_state_writer_flags = true;
        self
    }
    /// `beforeSetUp()` replaces tokens in the model file `file`
    /// (Github432Test.createConfigFile): line by line, the first line that
    /// contains a token not replaced yet (tokens tried in the given order)
    /// has the token's first occurrence replaced; every token is replaced
    /// at most once.
    pub fn replace_in_model_file(mut self, file: &str, reps: &[(&str, &str)]) -> Self {
        self.model_edits = Some((
            file.to_string(),
            reps.iter()
                .map(|(a, b)| (a.to_string(), b.to_string()))
                .collect(),
        ));
        self
    }
    /// `doCheckpoint()` overridden (minutes).
    pub fn checkpoint(mut self, minutes: i64) -> Self {
        self.checkpoint = minutes;
        self
    }
    /// `setUp()` sets the system property `tlc2.TLC.stopAfter` (seconds).
    pub fn stop_after(mut self, secs: i64) -> Self {
        self.stop_after = Some(secs);
        self
    }
    /// `setUp()` extracts the zip archive `zip` of the model directory
    /// `dir` (`CodePlexBug08EWD840FL2FromCheckpointTest`).
    pub fn unzip_checkpoint(mut self, dir: &str, zip: &str) -> Self {
        self.unzip = Some((dir.to_string(), zip.to_string()));
        self
    }
    /// `runWithDebugger()` overridden to return false.
    pub fn no_debugger(mut self) -> Self {
        self.no_debugger = true;
        self
    }
    /// The override classes of Java's test classpath (`customBuild.xml`):
    /// see `common/overrides.rs`.
    pub fn java_overrides(mut self) -> Self {
        self.overrides = Some(overrides::java_test_classpath());
        self.lib_jars.push(overrides::from_jar());
        self
    }
    /// Run TLC with these user overrides.
    pub fn overrides(mut self, o: tlc::overrides::UserOverrides) -> Self {
        self.overrides = Some(Arc::new(o));
        self
    }
    /// `doDump()` overridden.
    pub fn dump_dot(mut self, on: bool) -> Self {
        self.dump_dot = on;
        self
    }
    /// `doDumpTrace()` overridden.
    pub fn dump_trace(mut self, on: bool) -> Self {
        self.dump_trace = on;
        self
    }
    /// `doCoverage()` overridden.
    pub fn coverage(mut self, on: bool) -> Self {
        self.coverage = on;
        self
    }
    /// `TTraceModelCheckerTestCase(clazz, [path | extraArgs], exitStatus)`:
    /// `original` is the setup of the test `clazz` (named `java_class`),
    /// which generates the TE spec `<java_class>TTrace.tla`; this test then
    /// runs TLC on that spec with `-config <java_class>TTrace.tla` and
    /// `extra`, resolving the original spec's modules in `path`.
    pub fn ttrace(original: Setup, java_class: &str, path: &str, extra: &[&str]) -> Self {
        // TTraceModelCheckerTestCase.getSpecFileName(clazz)
        let file = format!("{}TTrace.tla", java_class);
        let te_dir = te_root().join(format!("{}-{}", exe_name(), test_name()));
        let mut orig = original;
        orig.java_class = Some(java_class.to_string());
        if orig.name.is_none() {
            // The original test's per-test overrides (NO_DEBUGGER) apply to
            // its run.
            orig.name = Some(snake_case(java_class));
        }
        orig.te_dir = Some(te_dir.clone());
        orig.no_generate_spec = false;
        let mut extra_args = vec!["-config".to_string(), file.clone()];
        extra_args.extend(extra.iter().map(|s| s.to_string()));
        let mut s = Setup::new(&file);
        s.extra = extra_args;
        // TTraceModelCheckerTestCase.noGenerateSpec()
        s.no_generate_spec = true;
        // TTraceModelCheckerTestCase.doCoverage()
        s.coverage = false;
        s.lib_paths = vec![base_path().join(path.trim_start_matches('/'))];
        s.spec_dir = Some(te_dir.clone());
        s.te_dir = Some(te_dir);
        s.pre = Some(Box::new(orig));
        s
    }
    /// `noGenerateSpec()` overridden to return true.
    pub fn no_generate_spec(mut self) -> Self {
        self.no_generate_spec = true;
        self
    }
    /// `getTESpecOutDir()` overridden.
    pub fn te_spec_out_dir(mut self, p: impl Into<PathBuf>) -> Self {
        self.te_spec_out = Some(p.into());
        self
    }
    /// The test whose `NO_DEBUGGER`/`CHECKPOINT` overrides apply.
    pub fn name(mut self, n: &str) -> Self {
        self.name = Some(n.into());
        self
    }
    /// `PCalModelCheckerTestCase`: translate the spec with `pcal.trans`
    /// (`-unixEOL` + `extra`) before model checking it.
    pub fn pcal(mut self, extra: &[&str]) -> Self {
        self.pcal = Some(extra.iter().map(|s| s.to_string()).collect());
        self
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
    /// `static { AbstractChecker.LIVENESS_TESTING_IMPLEMENTATION = true; }`
    /// (applies to all TLC runs of the test, like the Java static).
    pub fn liveness_testing(mut self) -> Self {
        self.liveness_testing = true;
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
        let testing = self.liveness_testing
            || self
                .pre
                .as_ref()
                .map(|p| p.liveness_testing)
                .unwrap_or(false);
        tlc::liveness::TESTING.store(testing, std::sync::atomic::Ordering::Relaxed);
        // ModelCheckerTestCase.setUp: `TLCGlobals.livenessThreshold =
        // Double.MAX_VALUE` to prevent liveness checking of an incomplete graph.
        // Java still runs the first periodic check (growth from an empty graph
        // is infinite) if a run takes longer than 3s; the tests' expectations
        // assume runs end before that (Java's build excludes the slow ones).
        // Use infinity so that no periodic check depends on the run time.
        tlc::liveness::set_liveness_threshold(if self.default_liveness_threshold {
            tlc::liveness::DEFAULT_LIVENESS_THRESHOLD
        } else {
            f64::INFINITY
        });
        let hooked = self.queue_hook.is_some();
        if hooked {
            tlc::parallel::set_queue_hook(self.queue_hook.clone());
        }
        let tlc_output = self.tlc_output;
        if tlc_output {
            tlc::modules::set_tlc_output_writes(true);
        }
        let mut r = self.run_locked();
        if tlc_output {
            r.tlc_output_log = tlc::modules::set_tlc_output_writes(false);
        }
        if hooked {
            tlc::parallel::set_queue_hook(None);
        }
        tlc::liveness::TESTING.store(false, std::sync::atomic::Ordering::Relaxed);
        tlc::liveness::set_liveness_threshold(tlc::liveness::DEFAULT_LIVENESS_THRESHOLD);
        r
    }

    fn run_locked(mut self) -> ModelCheckerTestCase {
        if let Some(mut pre) = self.pre.take() {
            // TTraceModelCheckerTestCase: the original test generates the TE spec.
            let te_dir = self.te_dir.clone().expect("TE spec directory");
            let te_file = te_dir.join(&self.spec);
            let _ = std::fs::remove_file(&te_file);
            // A PlusCal original: Java translates the spec in place, so the TE
            // spec's run also resolves the translated module. Translate once
            // and use that copy for both runs.
            let pcal_dir = pre.pcal.take().map(|extra| {
                let src = base_path().join(pre.path.trim_start_matches('/'));
                translate_pcal(&src, &pre.spec, &extra)
            });
            if let Some(d) = &pcal_dir {
                pre.spec_dir = Some(d.clone());
                self.lib_paths = vec![d.clone()];
            }
            let r = self.run_with_pre(*pre, te_file);
            if let Some(d) = &pcal_dir {
                let _ = std::fs::remove_dir_all(d);
            }
            return r;
        }
        self.run_main()
    }

    fn run_with_pre(self, pre: Setup, te_file: PathBuf) -> ModelCheckerTestCase {
        let orig = pre.run_locked();
        assert!(
            te_file.is_file(),
            "No TE spec was generated by the original test ({}); its run:\n{}",
            te_file.display(),
            orig.summary()
        );
        self.run_main()
    }

    fn run_main(self) -> ModelCheckerTestCase {
        // The Java test classpath includes lib/CommunityModules.jar.
        static LIB: std::sync::Once = std::sync::Once::new();
        LIB.call_once(|| {
            let cm = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("tests")
                .join("community-modules");
            std::env::set_var("TLA_LIBRARY", cm);
        });
        let mut dir = match &self.spec_dir {
            Some(d) => d.clone(),
            None => base_path().join(self.path.trim_start_matches('/')),
        };
        let name = self.name.clone().unwrap_or_else(test_name);
        let pcal_dir = self
            .pcal
            .as_ref()
            .map(|extra| translate_pcal(&dir, &self.spec, extra));
        if let Some(d) = &pcal_dir {
            dir = d.clone();
        }
        let edited_dir = self
            .model_edits
            .as_ref()
            .map(|(file, reps)| edit_model_file(&dir, file, reps));
        if let Some(d) = &edited_dir {
            dir = d.clone();
        }
        let mut args: Vec<String> = vec![];
        if !self.check_deadlock {
            args.push("-deadlock".into());
        }
        if self.no_generate_spec {
            args.push("-noGenerateSpecTE".into());
        } else {
            // Make sure the generated spec ends up in a designated location.
            let te_dir = self
                .te_dir
                .clone()
                .unwrap_or_else(|| te_root().join(format!("{}-{}", exe_name(), name)));
            let class = self.java_class.clone().unwrap_or_else(|| name.clone());
            let out = self
                .te_spec_out
                .clone()
                .unwrap_or_else(|| te_dir.join(format!("{}TTrace.tla", class)));
            args.push("-generateSpecTE".into());
            args.push("-teSpecOutDir".into());
            args.push(out.to_string_lossy().to_string());
        }
        if self.fp0 {
            // Deterministic simulation (order in which actions are explored).
            args.extend(["-fp", "0", "-seed", "1"].iter().map(|s| s.to_string()));
        }
        if self.coverage {
            args.extend(["-coverage", "1"].iter().map(|s| s.to_string()));
        }
        let extended =
            self.workers == 1 && !self.no_debugger && !NO_DEBUGGER.contains(&name.as_str());
        let explicit_debugger = self.extra.iter().any(|a| a == "-debugger");
        if extended {
            // ModelCheckerTestCase: `-debugger nosuspend,port=<random>,nohalt`.
            // Java picks a random port; pick one that is free right now (if
            // it is taken by the time TLC binds it, TLC runs without a
            // debugger front-end, like Java).
            args.push("-debugger".into());
            args.push(format!("nosuspend,port={},nohalt", free_port()));
        }
        // TLC_TEST_WORKERS=n runs every test with (at least) n workers: a
        // stress test of multi-worker model checking (not a Java setting).
        let workers = std::env::var("TLC_TEST_WORKERS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .map_or(self.workers, |n| n.max(self.workers));
        args.extend(["-workers".to_string(), workers.to_string()]);
        args.extend(["-checkpoint".to_string(), self.checkpoint.to_string()]);
        // ModelCheckerTestCase: `-metadir states/<class>` (TLCGlobals.metaRoot).
        let metadir = meta_root().join(format!("{}-{}", exe_name(), name));
        args.extend([
            "-metadir".to_string(),
            metadir.to_string_lossy().to_string(),
        ]);
        // setUp(): a pre-made checkpoint extracted from a zip archive.
        let unzipped = self.unzip.as_ref().map(|(d, zip)| {
            let dest =
                std::env::temp_dir().join(format!("tlc-unzip-{}-{}", std::process::id(), name));
            let _ = std::fs::remove_dir_all(&dest);
            unzip(&base_path().join(d).join(zip), &dest);
            (format!("${{BASE_DIR}}/test-model/{}/", d), dest)
        });
        // The files the harness has TLC write (removed after the run: no
        // test reads them, and state graphs can be large).
        let mut harness_files: Vec<PathBuf> = vec![];
        if self.dump_dot {
            // ModelCheckerTestCase: `-dump dot ${metadir}/<class>.dot`.
            let f = meta_root().join(format!("{}-{}.dot", exe_name(), name));
            harness_files.push(f.clone());
            args.extend([
                "-dump".to_string(),
                "dot".to_string(),
                f.to_string_lossy().to_string(),
            ]);
        }
        if self.dump_trace {
            // ModelCheckerTestCase: `-dumpTrace json <metaRoot>/<class>.json`.
            let f = meta_root().join(format!("{}-{}.json", exe_name(), name));
            harness_files.push(f.clone());
            args.extend([
                "-dumpTrace".to_string(),
                "json".to_string(),
                f.to_string_lossy().to_string(),
            ]);
        }
        // Java resolves "states/..." (TLCGlobals.metaRoot) against its working
        // directory; keep such files out of the source tree.
        args.extend(self.extra.iter().map(|a| {
            if let Some((prefix, dest)) = &unzipped {
                if let Some(rest) = a.strip_prefix(prefix.as_str()) {
                    return dest.join(rest).to_string_lossy().to_string();
                }
            }
            match a.strip_prefix("states/") {
                Some(rest) => meta_root().join(rest).to_string_lossy().to_string(),
                None => resolve_base_dir(a),
            }
        }));
        args.push(
            dir.join(resolve_base_dir(&self.spec))
                .to_string_lossy()
                .to_string(),
        );

        let mut lib_paths = self.lib_paths.clone();
        // Jars on the classpath: their modules are resolved from the
        // extracted archive (removed after the run).
        let jar_dirs: Vec<PathBuf> = self
            .lib_jars
            .iter()
            .enumerate()
            .map(|(k, jar)| {
                let dest = std::env::temp_dir().join(format!(
                    "tlc-jar-{}-{}-{}",
                    std::process::id(),
                    name,
                    k
                ));
                let _ = std::fs::remove_dir_all(&dest);
                unzip(jar, &dest);
                dest
            })
            .collect();
        lib_paths.extend(jar_dirs.iter().cloned());
        let user_overrides = self.overrides.clone();
        // System.setProperty("tlc2.TLC.stopAfter", ...) (cleared after the run).
        tlc::checkpoint::set_stop_after(self.stop_after);
        for (n, v) in &self.system_properties {
            std::env::set_var(n, v);
        }
        let sw_flags = Arc::new(std::sync::atomic::AtomicU16::new(0));
        if self.record_state_writer_flags {
            let f = sw_flags.clone();
            tlc::dump::set_write_listener(Some(Arc::new(move |flags: u16| {
                f.fetch_or(flags, std::sync::atomic::Ordering::SeqCst);
            })));
        }
        let (tx, rx) = mpsc::channel();
        let recorder = Recorder::new_arc();
        let rec2 = recorder.clone();
        let handle = std::thread::Builder::new()
            .name(format!("tlc-{}", self.spec))
            .stack_size(512 * 1024 * 1024)
            .spawn(move || {
                mp::set_thread_recorder(rec2.clone());
                mp::begin_capture();
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    if lib_paths.is_empty() && user_overrides.is_none() {
                        tlc::driver::main_with_args(&args)
                    } else {
                        // getResolver(): look up modules in additional directories.
                        match tlc::driver::parse_args(&args) {
                            Ok(mut o) => {
                                o.extra_paths.extend(lib_paths.iter().cloned());
                                o.user_overrides = user_overrides.clone();
                                tlc::driver::run(&o)
                            }
                            Err(_) => tlc::driver::main_with_args(&args),
                        }
                    }
                }));
                let output = mp::end_capture();
                mp::unsubscribe_thread_recorder(&rec2);
                let _ = tx.send((r, output));
            })
            .expect("spawn TLC thread");
        let res = rx.recv_timeout(timeout());
        tlc::checkpoint::set_stop_after(None);
        for (n, _) in &self.system_properties {
            std::env::remove_var(n);
        }
        // The registers TLC's workers hold at the end of the run (read
        // before another run in this process resets them).
        let registers = if res.is_ok() {
            snapshot_registers()
        } else {
            vec![]
        };
        if self.record_state_writer_flags {
            tlc::dump::set_write_listener(None);
        }
        let state_writer_flags = sw_flags.load(std::sync::atomic::Ordering::SeqCst);
        if let Some((_, d)) = &unzipped {
            if res.is_ok() {
                let _ = std::fs::remove_dir_all(d);
            }
        }
        if res.is_ok() {
            for f in &harness_files {
                let _ = std::fs::remove_file(f);
            }
        }
        if let Some(d) = &pcal_dir {
            if res.is_ok() {
                let _ = std::fs::remove_dir_all(d);
            }
        }
        if let Some(d) = &edited_dir {
            if res.is_ok() {
                let _ = std::fs::remove_dir_all(d);
            }
        }
        if res.is_ok() {
            for d in &jar_dirs {
                let _ = std::fs::remove_dir_all(d);
            }
        }
        match res {
            Ok((Ok(code), output)) => {
                let _ = handle.join();
                ModelCheckerTestCase {
                    recorder,
                    exit_status: code,
                    output,
                    extended: extended || explicit_debugger,
                    registers,
                    state_writer_flags,
                    tlc_output_log: vec![],
                }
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

/// Every set register of every worker (see `ModelCheckerTestCase::registers`).
fn snapshot_registers() -> Vec<Vec<Option<tlc::value::Value>>> {
    let n = tlc::eval::runtime()
        .registers
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .map(|r| r.len())
        .max()
        .unwrap_or(0);
    (0..n).map(tlc::modules::get_all_value).collect()
}

/// Extract the zip archive `zip` into `dest` (stored and deflated entries).
pub fn unzip(zip: &std::path::Path, dest: &std::path::Path) {
    let data = std::fs::read(zip).unwrap_or_else(|e| panic!("{}: {}", zip.display(), e));
    let u16_at = |i: usize| u16::from_le_bytes([data[i], data[i + 1]]) as usize;
    let u32_at =
        |i: usize| u32::from_le_bytes([data[i], data[i + 1], data[i + 2], data[i + 3]]) as usize;
    // The central directory (sizes are reliable there, not always in the
    // local headers).
    let eocd = (0..data.len().saturating_sub(21))
        .rev()
        .find(|&i| data[i..i + 4] == [0x50, 0x4b, 0x05, 0x06])
        .expect("zip: no end of central directory");
    let n = u16_at(eocd + 10);
    let mut p = u32_at(eocd + 16);
    for _ in 0..n {
        assert_eq!(
            &data[p..p + 4],
            &[0x50, 0x4b, 0x01, 0x02],
            "zip: bad central header"
        );
        let method = u16_at(p + 10);
        let csize = u32_at(p + 20);
        let name_len = u16_at(p + 28);
        let extra_len = u16_at(p + 30);
        let comment_len = u16_at(p + 32);
        let local = u32_at(p + 42);
        let name = String::from_utf8_lossy(&data[p + 46..p + 46 + name_len]).to_string();
        p += 46 + name_len + extra_len + comment_len;
        let out = dest.join(&name);
        if name.ends_with('/') {
            std::fs::create_dir_all(&out).expect("zip: create dir");
            continue;
        }
        let start = local + 30 + u16_at(local + 26) + u16_at(local + 28);
        let raw = &data[start..start + csize];
        let bytes = match method {
            0 => raw.to_vec(),
            8 => tlc::vos::gzip::inflate(raw).expect("zip: inflate").0,
            m => panic!("zip: unsupported method {}", m),
        };
        if let Some(parent) = out.parent() {
            std::fs::create_dir_all(parent).expect("zip: create dir");
        }
        std::fs::write(&out, bytes).expect("zip: write");
    }
}

/// `CommonTestCase.BASE_DIR` (the Java project's root) in a path: its
/// `test-model/` is `tests/test-model`, its `test/tla2sany/` (SANY's test
/// specs) `crates/tla-front/tests`.
pub fn resolve_base_dir(p: &str) -> String {
    let Some(rest) = p.strip_prefix("${BASE_DIR}/") else {
        return p.to_string();
    };
    if let Some(r) = rest.strip_prefix("test-model/") {
        return base_path().join(r).to_string_lossy().to_string();
    }
    if let Some(r) = rest.strip_prefix("test/tla2sany/") {
        let front = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("tla-front")
            .join("tests");
        return front.join(r).to_string_lossy().to_string();
    }
    p.to_string()
}

/// `TLCGlobals.metaRoot` ("states") of the tests: a directory under the
/// target directory.
pub fn meta_root() -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("states");
    let _ = std::fs::create_dir_all(&d);
    d
}

/// `TTraceModelCheckerTestCase.GEN_SPEC_PATH`: where generated TE specs go.
pub fn te_root() -> PathBuf {
    PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("GeneratedTESpecs")
}

/// Name of the test binary (without the hash suffix).
fn exe_name() -> String {
    std::env::current_exe()
        .ok()
        .and_then(|p| p.file_stem().map(|s| s.to_string_lossy().to_string()))
        .map(|s| s.split('-').next().unwrap_or("").to_string())
        .unwrap_or_default()
}

/// `PCalModelCheckerTestCase.setUp`: runs `pcal.trans -unixEOL <extra> spec.tla`
/// and checks it succeeded with 4 or 5 messages. Java translates the spec in
/// place; the port translates a copy of the model directory (returned).
fn translate_pcal(src: &std::path::Path, spec: &str, extra: &[String]) -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!("tlc-pcal-{}-{}-{}", std::process::id(), n, spec));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create pcal temp dir");
    for e in std::fs::read_dir(src).expect("read model dir").flatten() {
        if e.path().is_file() {
            std::fs::copy(e.path(), dir.join(e.file_name())).expect("copy model file");
        }
    }
    let mut args = vec!["-unixEOL".to_string()];
    args.extend(extra.iter().cloned());
    args.push(
        dir.join(format!("{}.tla", spec))
            .to_string_lossy()
            .to_string(),
    );
    let run = pcal::run_tool(&args);
    assert_eq!(0, run.status, "pcal.trans failed: {:?}", run.messages);
    assert!(
        run.messages.len() == 4 || run.messages.len() == 5,
        "{:?}",
        run.messages
    );
    dir
}

/// A copy of the model directory `src` in which `file` has its tokens
/// replaced (see `Setup::replace_in_model_file`).
fn edit_model_file(src: &std::path::Path, file: &str, reps: &[(String, String)]) -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!(
        "tlc-model-{}-{}-{}",
        std::process::id(),
        n,
        test_name()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create model temp dir");
    for e in std::fs::read_dir(src).expect("read model dir").flatten() {
        if e.path().is_file() {
            std::fs::copy(e.path(), dir.join(e.file_name())).expect("copy model file");
        }
    }
    let text = std::fs::read_to_string(src.join(file)).expect("read model file");
    let mut found = vec![false; reps.len()];
    let mut out = String::new();
    for line in text.lines() {
        let hit = reps.iter().enumerate().find_map(|(k, (tok, _))| {
            (!found[k])
                .then(|| line.find(tok.as_str()).map(|i| (k, i)))
                .flatten()
        });
        match hit {
            Some((k, i)) => {
                found[k] = true;
                out.push_str(&line[..i]);
                out.push_str(&reps[k].1);
                out.push_str(&line[i + reps[k].0.len()..]);
            }
            None => out.push_str(line),
        }
        out.push('\n');
    }
    std::fs::write(dir.join(file), out).expect("write model file");
    dir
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
    /// The `AtomicBoolean` of a `getStateWriter` override that is set when
    /// the writer is written with `flag` (`isSet(stateFlags, flag)`).
    pub fn state_writer_flagged(&self, flag: u16) -> bool {
        self.state_writer_flags & flag == flag
    }
    /// `TLCGlobals.mainChecker.getAllValue(idx)`: register `idx` of every
    /// worker (`Val::Null`: not set).
    pub fn get_all_value(&self, idx: usize) -> Vec<Val> {
        let workers = tlc::modules::num_workers();
        match self.registers.get(idx) {
            Some(r) => r
                .iter()
                .map(|v| v.as_ref().map(Val::from).unwrap_or(Val::Null))
                .collect(),
            None => vec![Val::Null; workers],
        }
    }
    /// `CommonTestCase.isExtendedTLCState()`.
    pub fn is_extended_tlc_state(&self) -> bool {
        self.extended
    }
    pub fn recorded_with_string_values(&self, code: i32, vals: &[&str]) -> bool {
        self.recorder.recorded_with_string_values(code, vals)
    }
    /// Diagnostic context appended to every failed check.
    pub fn summary(&self) -> String {
        format!(
            "exit status: {}\n--- output (tail) ---\n{}\n---",
            self.exit_status,
            tail(&self.output, 40)
        )
    }
    /// `ModelCheckerTestCase.assertExitStatus()` (Java: run in `tearDown`).
    pub fn assert_exit(&self, expected: i32) {
        assert_eq!(
            self.exit_status,
            expected,
            "unexpected exit status; {}",
            self.summary()
        );
    }
    pub fn assert_recorded(&self, code: i32) {
        assert!(
            self.recorded(code),
            "expected EC {} to be recorded; {}",
            code,
            self.summary()
        );
    }
    pub fn assert_not_recorded(&self, code: i32) {
        assert!(
            !self.recorded(code),
            "expected EC {} NOT to be recorded; {}",
            code,
            self.summary()
        );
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
            panic!(
                "assertion failed: {}\n  expected: {:?}\n  actual:   {:?}\n{}",
                java,
                expected,
                actual,
                self.summary()
            );
        }
    }
    /// `assertNotEquals(unexpected, actual)`
    #[track_caller]
    pub fn check_ne<A: PartialEq<B> + Debug, B: Debug>(
        &self,
        unexpected: A,
        actual: B,
        java: &str,
    ) {
        if unexpected == actual {
            panic!(
                "assertion failed: {}\n  both: {:?}\n{}",
                java,
                actual,
                self.summary()
            );
        }
    }

    /// `CommonTestCase.assertTraceWith`. A `TLC_STATE_PRINT2` record is
    /// `[ordinal, action info, state]` (Java: `[TLCStateInfo, ordinal]`).
    #[track_caller]
    pub fn assert_trace_with(
        &self,
        actual: &[Vec<String>],
        expected: &[String],
        actions: Option<&[String]>,
    ) {
        let s = |v: &[Vec<String>]| {
            v.iter()
                .map(|r| r.join(" | "))
                .collect::<Vec<_>>()
                .join("\n")
        };
        self.check_eq(
            expected.len(),
            actual.len(),
            &format!("trace length; actual trace:\n{}", s(actual)),
        );
        for (i, exp) in expected.iter().enumerate() {
            let rec = &actual[i];
            let info = rec.get(1).map(|s| s.as_str()).unwrap_or("");
            let state = rec.get(2).map(|s| s.trim()).unwrap_or("");
            match actions {
                Some(acts) => self.check_eq(
                    acts[i].as_str(),
                    info,
                    &format!("action of state {}", i + 1),
                ),
                None => {
                    if i == 0 && !self.extended {
                        self.check_eq("<Initial predicate>", info, "info of initial state");
                    } else {
                        self.check(
                            info != "<Initial predicate>",
                            &format!("state {} must be reached by an action", i + 1),
                        );
                        self.check(
                            !info.starts_with("<Action"),
                            &format!("state {} action info starts with <Action", i + 1),
                        );
                    }
                }
            }
            self.check_eq(exp.as_str(), state, &format!("state {}", i + 1));
            self.check_eq(
                (i + 1).to_string(),
                rec.first().cloned().unwrap_or_default(),
                "state ordinal",
            );
        }
    }

    /// `CommonTestCase.assertState(actual, ordinal, expectedState, expectedAction)`:
    /// the `ordinal`-th record (1-based) is state `ordinal` with that state
    /// (trimmed) and action info.
    #[track_caller]
    pub fn assert_state(&self, actual: &[Vec<String>], ordinal: i64, state: &str, action: &str) {
        self.check(
            actual.len() as i64 >= ordinal,
            "assertTrue(actual.size() >= ordinal)",
        );
        let rec = &actual[(ordinal - 1) as usize];
        self.check_eq(
            ordinal.to_string(),
            rec.first().cloned().unwrap_or_default(),
            "assertEquals(ordinal, objs[1])",
        );
        self.check_eq(
            state,
            rec.get(2).map(|s| s.trim()).unwrap_or(""),
            "assertEquals(expectedState, stateInfo.toString().trim())",
        );
        self.check_eq(
            action,
            rec.get(1).map(|s| s.as_str()).unwrap_or(""),
            "assertEquals(expectedAction, info)",
        );
    }

    /// `CommonTestCase.assertBackToState(..)`
    #[track_caller]
    pub fn assert_back_to_state(&self, state_num: Option<i64>, action: Option<&str>) {
        self.check(
            self.recorded(ec::TLC_BACK_TO_STATE),
            "recorder.recorded(EC.TLC_BACK_TO_STATE)",
        );
        let loops = self.recorder.get_records(ec::TLC_BACK_TO_STATE);
        self.check(!loops.is_empty(), "loop.size() > 0");
        if let Some(n) = state_num {
            self.check_eq(
                n.to_string(),
                loops[0].first().cloned().unwrap_or_default(),
                "back to state number",
            );
        }
        if let Some(a) = action {
            self.check(loops[0].len() > 1, "back to state record has an action");
            self.check_eq(a, loops[0][1].as_str(), "back to state action");
        }
    }

    /// `CommonTestCase.assertStuttering(int)`
    #[track_caller]
    pub fn assert_stuttering(&self, state_num: i64) {
        self.check(
            self.recorded(ec::TLC_STATE_PRINT3),
            "recorder.recorded(EC.TLC_STATE_PRINT3)",
        );
        let st = self.recorder.get_records(ec::TLC_STATE_PRINT3);
        self.check(!st.is_empty(), "stutter.size() > 0");
        self.check_eq(
            state_num.to_string(),
            st[0].first().cloned().unwrap_or_default(),
            "stuttering state number",
        );
    }

    /// `TestPrintStream.assertSubstring` (approximated on the whole captured
    /// output instead of per `println`).
    #[track_caller]
    pub fn assert_substring(&self, s: &str) {
        self.check(
            self.output.contains(s),
            &format!("Substring `{}' not found", s),
        );
    }
    #[track_caller]
    pub fn assert_no_substring(&self, s: &str) {
        self.check(
            !self.output.contains(s),
            &format!("Substring `{}' was found", s),
        );
    }

    /// `CommonTestCase.assertNoTESpec()`
    #[track_caller]
    pub fn assert_no_te_spec(&self) {
        self.check(
            !self.recorded(ec::TLC_TE_SPEC_GENERATION_COMPLETE),
            "A TE spec was generated, but it shouldn't",
        );
    }

    // ---- not (yet) portable assertions: deliberate no-ops ---------------------

    /// `CommonTestCase.assertZeroUncovered()`
    #[track_caller]
    pub fn assert_zero_uncovered(&self) {
        let z = self.coverage_records(ec::TLC_COVERAGE_VALUE, |c| c.is_zero());
        self.check(z.is_empty(), &format!("uncovered: {:?}", z));
    }
    /// `CommonTestCase.assertUncovered(expected)`
    #[track_caller]
    pub fn assert_uncovered(&self, expected: &str) {
        let exp: Vec<Coverage> = expected.trim().split('\n').map(Coverage::parse).collect();
        let mut e: Vec<Coverage> = exp.into_iter().filter(|c| c.is_zero()).collect();
        let mut a = self.coverage_records(ec::TLC_COVERAGE_VALUE, |c| c.is_zero());
        e.sort();
        e.dedup();
        a.sort();
        a.dedup();
        self.check(
            e == a,
            &format!("uncovered: expected {:?}, actual {:?}", e, a),
        );
    }
    /// `CommonTestCase.assertCoverage(expected)`
    #[track_caller]
    pub fn assert_coverage(&self, expected: &str) {
        let exp: Vec<Coverage> = expected.split('\n').map(Coverage::parse).collect();
        // Step A: all uncovered (zero) lines, and no more.
        let mut ez: Vec<Coverage> = exp
            .iter()
            .filter(|c| c.is_zero() && !c.action)
            .cloned()
            .collect();
        let mut az = self.coverage_records(ec::TLC_COVERAGE_VALUE, |c| c.is_zero());
        ez.sort();
        ez.dedup();
        az.sort();
        az.dedup();
        self.check(
            ez == az,
            &format!("zero coverage: expected {:?}, actual {:?}", ez, az),
        );
        // Step B1: non-zero coverage.
        let actual = self.coverage_records(ec::TLC_COVERAGE_VALUE, |c| !c.is_zero());
        let expected: Vec<Coverage> = exp
            .iter()
            .filter(|c| !c.action && c.cost < 0 && !ez.contains(c))
            .cloned()
            .collect();
        self.check(
            actual == expected,
            &format!("coverage: expected {:?}, actual {:?}", expected, actual),
        );
        // Step B2: coverage with cost.
        let actual = self.coverage_records(ec::TLC_COVERAGE_VALUE_COST, |c| !c.is_zero());
        let expected: Vec<Coverage> = exp
            .iter()
            .filter(|c| !c.action && c.cost >= 0)
            .cloned()
            .collect();
        self.check(
            actual == expected,
            &format!("cost: expected {:?}, actual {:?}", expected, actual),
        );
        // Step C: actions.
        let mut actual = vec![];
        for code in [
            ec::TLC_COVERAGE_INIT,
            ec::TLC_COVERAGE_NEXT,
            ec::TLC_COVERAGE_PROPERTY,
            ec::TLC_COVERAGE_CONSTRAINT,
        ] {
            actual.extend(
                self.recorder
                    .get_records(code)
                    .iter()
                    .map(|r| Coverage::from_params(r))
                    .filter(|c| c.action),
            );
        }
        let expected: Vec<Coverage> = exp.iter().filter(|c| c.action).cloned().collect();
        self.check(
            actual == expected,
            &format!("actions: expected {:?}, actual {:?}", expected, actual),
        );
    }

    fn coverage_records(&self, code: i32, p: impl Fn(&Coverage) -> bool) -> Vec<Coverage> {
        self.recorder
            .get_records(code)
            .iter()
            .map(|r| Coverage::from_params(r))
            .filter(|c| p(c))
            .collect()
    }
    /// `assertNodeAndPtrSizes`: checks the sizes of Java's on-disk liveness
    /// graph files (`nodes_0`, `ptrs_0`), an implementation detail with no
    /// Rust counterpart. Intentionally a no-op.
    pub fn assert_node_and_ptr_sizes(&self, _nodes: i64, _ptrs: i64) {}
}

/// `TestMPRecorder.Coverage` (equality ignores the nesting level).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Coverage {
    pub line: String,
    pub count: i64,
    pub cost: i64,
    pub action: bool,
}

impl Coverage {
    /// From the `:`-separated fields of a line of the expected output.
    pub fn parse(s: &str) -> Coverage {
        let parts: Vec<String> = s.split(':').map(|x| x.to_string()).collect();
        Coverage::from_params(&parts)
    }
    pub fn from_params(p: &[String]) -> Coverage {
        let action = p[0].starts_with('<');
        let line = p[0].replace('|', "").trim().to_string();
        let num = |s: &String| s.trim().parse::<i64>().expect("coverage count");
        let (count, cost) = match p.len() {
            1 => (-1, -1),
            2 => (num(&p[1]), -1),
            3 => (num(&p[1]), num(&p[2])),
            _ => panic!("bad coverage record {:?}", p),
        };
        Coverage {
            line,
            count,
            cost,
            action,
        }
    }
    pub fn is_zero(&self) -> bool {
        self.count == 0
    }
}

/// `IStateQueue.Factory.sq = new IStateQueue() { CountDownLatch signal = new
/// CountDownLatch(count); ... }` (Github971*Test.beforeSetUp): every
/// `sDequeue()` counts the latch down; an `sEnqueue(state)` of a state for
/// which `block` holds waits until the latch is zero (one worker gets
/// blocked so that another one gets ahead).
pub fn latch_queue_hook(
    count: usize,
    block: impl Fn(&dyn Fn(&str) -> Option<tlc::value::Value>) -> bool + Send + Sync + 'static,
) -> Arc<dyn tlc::parallel::QueueHook> {
    struct Latch<F> {
        count: Mutex<usize>,
        cv: std::sync::Condvar,
        block: F,
    }
    impl<F> tlc::parallel::QueueHook for Latch<F>
    where
        F: Fn(&dyn Fn(&str) -> Option<tlc::value::Value>) -> bool + Send + Sync,
    {
        fn s_dequeue(&self) {
            let mut c = self.count.lock().unwrap_or_else(|e| e.into_inner());
            if *c > 0 {
                *c -= 1;
                if *c == 0 {
                    self.cv.notify_all();
                }
            }
        }
        fn s_enqueue(&self, lookup: &dyn Fn(&str) -> Option<tlc::value::Value>) {
            if !(self.block)(lookup) {
                return;
            }
            let mut c = self.count.lock().unwrap_or_else(|e| e.into_inner());
            while *c > 0 {
                c = self.cv.wait(c).unwrap_or_else(|e| e.into_inner());
            }
        }
    }
    Arc::new(Latch {
        count: Mutex::new(count),
        cv: std::sync::Condvar::new(),
        block,
    })
}

/// `<value>.equals(state.lookup(var))` with the value given as TLC prints it
/// (`IntValue.ValOne`: `"1"`, `new StringValue("b")`: `"\"b\""`).
pub fn lookup_is(
    lookup: &dyn Fn(&str) -> Option<tlc::value::Value>,
    var: &str,
    value: &str,
) -> bool {
    lookup(var).is_some_and(|v| v.to_string() == value)
}

/// A path as the harness passes it to TLC: `states/...` (Java's
/// `TLCGlobals.metaRoot`, relative to its working directory) is under
/// [`meta_root`].
pub fn harness_path(p: &str) -> PathBuf {
    match p.strip_prefix("states/") {
        Some(rest) => meta_root().join(rest),
        None => PathBuf::from(resolve_base_dir(p)),
    }
}

/// `Files.exists(path)` of a file named as in TLC's arguments.
pub fn file_exists(p: &str) -> bool {
    harness_path(p).exists()
}

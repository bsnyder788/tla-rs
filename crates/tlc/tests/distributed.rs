//! Distributed TLC (`tlc TLCServer`, `tlc TLCWorker`, `tlc DistributedFPSet`):
//! hand ports of the Java tests in `test/tlc2/tool/distributed` (the
//! `DistributedTLCTestCase` and `TLCServerTestCase` subclasses,
//! `TLCWorkerSmartProxyTest`, `fp/DynamicFPSetManagerTest`,
//! `fp/FPSetManagerTest`) and tests of our own.
//!
//! Like `DistributedTLCTestCase`, the server runs in-process (its messages
//! are recorded); its workers and fingerprint-set servers run as separate
//! `tlc` processes (Java runs them as threads of the test's JVM, which the
//! port cannot: TLC keeps process-wide state). The server listens on a free
//! port of 127.0.0.1.
mod common;
use common::*;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::Ordering;
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};
use tlc::distributed::app::TLCState;
use tlc::distributed::fp::{BitVector, DynamicFpSetManager, FpSetManager, FpSetRmi, MemFpSet};
use tlc::distributed::worker::{CallError, NextStateResult, SmartProxy, TLCWorkerRmi};
use tlc::mp::{self, Recorder};

const TLC: &str = env!("CARGO_BIN_EXE_tlc");
const PORT: &str = "tlc2.tool.distributed.TLCServer.port";

/// The processes of a distributed run besides the server.
#[derive(Clone)]
struct Cluster {
    /// `TLCWorker` processes.
    workers: usize,
    /// `tlc2.tool.distributed.TLCWorker.threadCount` of each worker.
    threads: usize,
    /// `DistributedFPSet` processes (`TLCServer.expectedFPSetCount`).
    fpsets: usize,
    /// `TLCWorkerAndFPSet` processes (a worker and a fingerprint set each).
    combined: usize,
    /// System properties of the server (environment variables).
    props: Vec<(&'static str, String)>,
}

impl Cluster {
    fn new(workers: usize, threads: usize, fpsets: usize) -> Cluster {
        Cluster {
            workers,
            threads,
            fpsets,
            combined: 0,
            props: vec![],
        }
    }

    fn prop(mut self, k: &'static str, v: &str) -> Cluster {
        self.props.push((k, v.to_string()));
        self
    }

    /// A deterministic search: each worker request takes the whole queue
    /// (`BlockSelector`); with one worker thread, the server explores the
    /// state space level by level.
    fn unlimiting(self) -> Cluster {
        self.prop(
            "tlc2.tool.distributed.selector.bsf.unlimitingselector",
            "true",
        )
    }
}

struct DistRun {
    tc: ModelCheckerTestCase,
    workers: Vec<String>,
    fpsets: Vec<String>,
}

impl DistRun {
    fn stats(&self) -> Vec<String> {
        self.tc
            .recorder
            .get_records(ec::TLC_STATS)
            .last()
            .cloned()
            .unwrap_or_default()
    }

    fn summary(&self) -> String {
        format!(
            "{}\n--- workers ---\n{}\n--- fpsets ---\n{}",
            self.tc.summary(),
            self.workers.join("\n---\n"),
            self.fpsets.join("\n---\n")
        )
    }
}

fn out_dir(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("distributed")
        .join(format!("{}-{}", name, std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// A spawned `tlc` process that is killed (and reaped) when dropped, so a
/// failing assertion doesn't leave orphan servers, workers or fingerprint
/// sets behind.
struct Proc(Child);

impl std::ops::Deref for Proc {
    type Target = Child;
    fn deref(&self) -> &Child {
        &self.0
    }
}

impl std::ops::DerefMut for Proc {
    fn deref_mut(&mut self) -> &mut Child {
        &mut self.0
    }
}

impl Drop for Proc {
    fn drop(&mut self) {
        if !matches!(self.0.try_wait(), Ok(Some(_))) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

fn spawn(args: &[&str], port: u16, threads: usize, out: &Path) -> Proc {
    let f = std::fs::File::create(out).unwrap();
    let e = f.try_clone().unwrap();
    Proc(
        Command::new(TLC)
            .args(args)
            .env(PORT, port.to_string())
            .env(
                "tlc2.tool.distributed.TLCWorker.threadCount",
                threads.to_string(),
            )
            .env("TLC_DISTRIBUTED_BIND", "127.0.0.1")
            .stdin(Stdio::null())
            .stdout(f)
            .stderr(e)
            .spawn()
            .expect("spawn tlc"),
    )
}

fn wait_until(deadline: Instant, mut f: impl FnMut() -> bool) -> bool {
    while Instant::now() < deadline {
        if f() {
            return true;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    f()
}

fn timeout() -> Duration {
    Duration::from_secs(
        std::env::var("TLC_TEST_TIMEOUT")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(120u64),
    )
}

/// Run `tlc TLCServer <args>` in-process with the processes of `cluster`.
/// `during` is called once the workers were started (with them and the
/// recorder).
fn run_server(
    name: &str,
    args: &[String],
    cluster: &Cluster,
    during: impl FnOnce(&mut Vec<Proc>, &Arc<Recorder>),
) -> DistRun {
    let _g = lock();
    let dir = out_dir(name);
    tlc::distributed::set_port(Some(0));
    tlc::distributed::set_bind_addr(Some("127.0.0.1"));
    tlc::distributed::BOUND_PORT.store(0, Ordering::SeqCst);
    let mut props = cluster.props.clone();
    props.push((
        "tlc2.tool.distributed.TLCServer.expectedFPSetCount",
        (cluster.fpsets + cluster.combined).to_string(),
    ));
    for (k, v) in &props {
        std::env::set_var(k, v);
    }
    let mut full = vec!["TLCServer".to_string()];
    full.extend(args.iter().cloned());
    let recorder = Recorder::new_arc();
    let rec2 = recorder.clone();
    let (tx, rx) = mpsc::channel();
    let handle = std::thread::Builder::new()
        .name(format!("TLCServer-{}", name))
        .stack_size(512 * 1024 * 1024)
        .spawn(move || {
            mp::set_thread_recorder(rec2.clone());
            mp::begin_capture();
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                tlc::driver::main_with_args(&full)
            }));
            let output = mp::end_capture();
            mp::unsubscribe_thread_recorder(&rec2);
            let _ = tx.send((r, output));
        })
        .unwrap();
    let deadline = Instant::now() + timeout();
    let mut children: Vec<Proc> = vec![];
    let mut outs: Vec<(bool, PathBuf)> = vec![];
    let port_bound = wait_until(deadline, || {
        tlc::distributed::BOUND_PORT.load(Ordering::SeqCst) != 0 || handle.is_finished()
    });
    let port = tlc::distributed::BOUND_PORT.load(Ordering::SeqCst);
    if port_bound && port != 0 {
        for i in 0..cluster.fpsets {
            let o = dir.join(format!("fpset{}.out", i));
            children.push(spawn(&["DistributedFPSet", "localhost"], port, 1, &o));
            outs.push((false, o));
        }
        for i in 0..cluster.combined {
            let o = dir.join(format!("combined{}.out", i));
            children.push(spawn(
                &["TLCWorkerAndFPSet", "localhost"],
                port,
                cluster.threads,
                &o,
            ));
            outs.push((true, o));
        }
        // Start the workers once the server can take them (they would
        // otherwise poll the server every second, like Java's).
        wait_until(deadline, || {
            recorder.recorded(ec::TLC_DISTRIBUTED_SERVER_RUNNING) || handle.is_finished()
        });
        if !handle.is_finished() {
            for i in 0..cluster.workers {
                let o = dir.join(format!("worker{}.out", i));
                children.push(spawn(
                    &["TLCWorker", "localhost"],
                    port,
                    cluster.threads,
                    &o,
                ));
                outs.push((true, o));
            }
            during(&mut children, &recorder);
        }
    }
    let res = rx.recv_timeout(deadline.saturating_duration_since(Instant::now()));
    // The workers and fingerprint sets exit when the server exits them.
    let end = Instant::now() + Duration::from_secs(30);
    for c in children.iter_mut() {
        if !wait_until(end, || matches!(c.try_wait(), Ok(Some(_)))) {
            let _ = c.kill();
            let _ = c.wait();
        }
    }
    for (k, _) in &props {
        std::env::remove_var(k);
    }
    tlc::distributed::set_port(None);
    tlc::distributed::set_bind_addr(None);
    let read = |p: &Path| std::fs::read_to_string(p).unwrap_or_default();
    let workers: Vec<String> = outs.iter().filter(|o| o.0).map(|o| read(&o.1)).collect();
    let fpsets: Vec<String> = outs.iter().filter(|o| !o.0).map(|o| read(&o.1)).collect();
    match res {
        Ok((Ok(code), output)) => {
            let _ = handle.join();
            let _ = std::fs::remove_dir_all(&dir);
            DistRun {
                tc: ModelCheckerTestCase {
                    recorder,
                    exit_status: code,
                    output,
                    extended: false,
                    registers: vec![],
                    state_writer_flags: 0,
                    tlc_output_log: vec![],
                },
                workers,
                fpsets,
            }
        }
        Ok((Err(p), output)) => {
            let msg = p
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default();
            panic!(
                "TLCServer panicked: {}\n{}\nworkers:\n{}",
                msg,
                tail(&output, 40),
                workers.join("\n---\n")
            );
        }
        Err(_) => panic!(
            "TLCServer timed out ({})\nworkers:\n{}\nfpsets:\n{}",
            name,
            workers.join("\n---\n"),
            fpsets.join("\n---\n")
        ),
    }
}

/// `DistributedTLCTestCase(spec, path, args, fpSets)`: `TLCServer` with
/// the arguments followed by `path + spec`.
fn distributed(name: &str, spec_path: &Path, args: &[&str], cluster: &Cluster) -> DistRun {
    let metadir = meta_root().join(format!("distributed-{}", name));
    let mut a: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    a.extend([
        "-metadir".to_string(),
        metadir.to_string_lossy().to_string(),
    ]);
    a.push(spec_path.to_string_lossy().to_string());
    run_server(name, &a, cluster, |_, _| {})
}

/// `TLCServerTestCase(spec, path)`: the server alone (`new TLCApp(spec,
/// spec, deadlock = false, ...)`, `TLCGlobals.chkptDuration = 0`).
fn tlc_server(name: &str, spec_path: &Path) -> DistRun {
    distributed(
        name,
        spec_path,
        &["-deadlock", "-checkpoint", "0"],
        &Cluster::new(0, 1, 0),
    )
}

fn model(rel: &str) -> PathBuf {
    base_path().join(rel)
}

// ------------------------------------------------------------ Java ports

/// Java: `tlc2.tool.distributed.DieHardDistributedTLCTest#testSpec`
///
/// (`DistributedTLCTestCase.setUp` skips the Java test: "broken with
/// OffHeapDiskFPSet". One worker thread and `BlockSelector` make the search
/// breadth-first, so that the shortest trace is found.)
#[test]
fn die_hard_distributed_tlc_test() {
    let r = distributed(
        "DieHard",
        &model("DieHard"),
        &["-deadlock"],
        &Cluster::new(1, 1, 0).unlimiting(),
    );
    let t = &r.tc;
    assert!(t.recorded(ec::TLC_FINISHED), "{}", r.summary());
    assert!(!t.recorded(ec::GENERAL), "{}", r.summary());
    assert!(
        t.recorded(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT),
        "{}",
        r.summary()
    );
    assert!(t.recorded(ec::TLC_STATE_PRINT2), "{}", r.summary());
    let expected: Vec<String> = [
        "/\\ action = \"nondet\"\n/\\ smallBucket = 0\n/\\ bigBucket = 0\n/\\ water_to_pour = 0",
        "/\\ action = \"fill big\"\n/\\ smallBucket = 0\n/\\ bigBucket = 5\n/\\ water_to_pour = 0",
        "/\\ action = \"pour big to small\"\n/\\ smallBucket = 3\n/\\ bigBucket = 2\n/\\ water_to_pour = 3",
        "/\\ action = \"empty small\"\n/\\ smallBucket = 0\n/\\ bigBucket = 2\n/\\ water_to_pour = 3",
        "/\\ action = \"pour big to small\"\n/\\ smallBucket = 2\n/\\ bigBucket = 0\n/\\ water_to_pour = 2",
        "/\\ action = \"fill big\"\n/\\ smallBucket = 2\n/\\ bigBucket = 5\n/\\ water_to_pour = 2",
        "/\\ action = \"pour big to small\"\n/\\ smallBucket = 3\n/\\ bigBucket = 4\n/\\ water_to_pour = 1",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    t.assert_trace_with(
        &t.recorder.get_records(ec::TLC_STATE_PRINT2),
        &expected,
        None,
    );
}

/// Java: `tlc2.tool.distributed.EWD840DistributedTLCTest#test`
#[test]
fn ewd840_distributed_tlc_test() {
    let r = distributed(
        "EWD840",
        &model("EWD840/MC06"),
        &["-deadlock"],
        &Cluster::new(1, 2, 0),
    );
    let t = &r.tc;
    assert!(t.recorded(ec::TLC_FINISHED), "{}", r.summary());
    // Number of generated states differs because of distributed TLC
    assert!(
        t.recorder
            .recorded_with_string_value_at(ec::TLC_STATS, "114942", 1),
        "{}",
        r.summary()
    );
    assert!(
        t.recorder
            .recorded_with_string_value_at(ec::TLC_STATS, "0", 2),
        "{}",
        r.summary()
    );
    assert!(!t.recorded(ec::GENERAL), "{}", r.summary());
}

/// Java: `tlc2.tool.distributed.EWD840DistributedWithFPSetTLCTest#test`
#[test]
fn ewd840_distributed_with_fpset_tlc_test() {
    let r = distributed(
        "EWD840FPSet",
        &model("EWD840/MC06"),
        &["-deadlock"],
        &Cluster::new(1, 2, 1),
    );
    let t = &r.tc;
    assert!(t.recorded(ec::TLC_FINISHED), "{}", r.summary());
    assert!(
        t.recorder
            .recorded_with_string_value_at(ec::TLC_STATS, "114942", 1),
        "{}",
        r.summary()
    );
    assert!(
        t.recorder
            .recorded_with_string_value_at(ec::TLC_STATS, "0", 2),
        "{}",
        r.summary()
    );
    assert!(!t.recorded(ec::GENERAL), "{}", r.summary());
    assert!(
        t.recorded(ec::TLC_DISTRIBUTED_SERVER_FPSET_REGISTERED),
        "{}",
        r.summary()
    );
    assert!(
        r.fpsets[0].contains("work completed. Thank you!"),
        "{}",
        r.summary()
    );
}

/// Java: `tlc2.tool.distributed.TSnapShotDistributedTLCTest#test`
///
/// (One worker thread and `BlockSelector`: the queue is empty when the
/// worker reports the error, as the test expects.)
#[test]
fn tsnap_shot_distributed_tlc_test() {
    let r = distributed(
        "TSnapShot",
        &model("TSnapShot/MC"),
        &["-deadlock"],
        &Cluster::new(1, 1, 0).unlimiting(),
    );
    let t = &r.tc;
    assert!(t.recorded(ec::TLC_FINISHED), "{}", r.summary());
    assert!(
        t.recorder
            .recorded_with_string_value_at(ec::TLC_STATS, "0", 2),
        "{}",
        r.summary()
    );
    assert!(!t.recorded(ec::GENERAL), "{}", r.summary());
    assert!(
        t.recorded(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT),
        "{}",
        r.summary()
    );
}

/// Java: `tlc2.tool.distributed.TLCSetTest#testSpec`
#[test]
fn tlc_set_test() {
    let r = tlc_server("TLCSet", &model("TLCSet"));
    let t = &r.tc;
    assert!(t.recorded(ec::TLC_COMPUTING_INIT), "{}", r.summary());
    assert!(t.recorded(ec::TLC_FEATURE_UNSUPPORTED), "{}", r.summary());
    assert!(!t.recorded(ec::GENERAL), "{}", r.summary());
}

/// Java: `tlc2.tool.distributed.DistributedDoInitFunctorEvalExceptionTest#testSpec`
#[test]
fn distributed_do_init_functor_eval_exception_test() {
    let r = tlc_server(
        "DoInitFunctorEvalException",
        &model("DoInitFunctor/DoInitFunctorEvalException"),
    );
    let t = &r.tc;
    assert!(t.recorded(ec::TLC_FINISHED), "{}", r.summary());
    assert!(t.recorded(ec::TLC_STATS), "{}", r.summary());
    assert!(!t.recorded(ec::GENERAL), "{}", r.summary());
    assert!(
        t.recorded_with_string_values(
            ec::TLC_INITIAL_STATE,
            &[
                "TLC expected a boolean value, but did not find one. line 15, col 15 to line 15, col 18 of module DoInitFunctorEvalException",
                "x = 1\n"
            ]
        ),
        "{:?}\n{}",
        t.recorder.get_records(ec::TLC_INITIAL_STATE),
        r.summary()
    );
}

// ------------------------------------------------------------ TLCWorkerSmartProxyTest

/// `selector.DummyTLCWorker`: a worker whose results report the given
/// computation time.
struct DummyTLCWorker {
    duration: i64,
}

impl TLCWorkerRmi for DummyTLCWorker {
    fn get_next_states(&mut self, _states: &[TLCState]) -> Result<NextStateResult, CallError> {
        Ok(NextStateResult {
            next_states: vec![],
            next_fps: vec![],
            computation_time: self.duration,
            states_computed: -1,
        })
    }
    fn is_alive(&mut self) -> Result<bool, CallError> {
        Ok(true)
    }
    fn exit(&mut self) -> Result<(), CallError> {
        Ok(())
    }
    fn uri(&self) -> String {
        String::new()
    }
    fn cache_rate_ratio(&mut self) -> Result<f64, CallError> {
        Ok(0.0)
    }
}

const ZERO: usize = 0;
const ONE: usize = 1;
/// `Integer.MAX_VALUE * (1/10)` (int arithmetic: 0).
const MAX_ARRAY_SIZE: usize = 0;

fn smart_proxy_overhead(duration: i64, states: usize) -> f64 {
    let mut proxy = SmartProxy::new(Box::new(DummyTLCWorker { duration }));
    let dummy = TLCState {
        vals: tlc::varc::VArc::new(vec![]),
        level: 1,
        uid: 0,
    };
    let states = vec![dummy; states];
    // let proxy calculate current network overhead
    let nsr = proxy.get_next_states(&states);
    assert!(nsr.is_ok());
    proxy.network_overhead()
}

/// Java: `tlc2.tool.distributed.TLCWorkerSmartProxyTest#testGetNetworkOverheadMaxStateOne`
#[test]
fn get_network_overhead_max_state_one() {
    assert!(smart_proxy_overhead(i64::MAX, ONE) > 0.0);
}

/// Java: `tlc2.tool.distributed.TLCWorkerSmartProxyTest#testGetNetworkOverheadMinStateOne`
#[test]
fn get_network_overhead_min_state_one() {
    assert!(smart_proxy_overhead(i64::MIN, ONE) > 0.0);
}

/// Java: `tlc2.tool.distributed.TLCWorkerSmartProxyTest#testGetNetworkOverheadZeroStateOne`
#[test]
fn get_network_overhead_zero_state_one() {
    assert!(smart_proxy_overhead(0, ONE) > 0.0);
}

/// Java: `tlc2.tool.distributed.TLCWorkerSmartProxyTest#testGetNetworkOverheadMaxStateZero`
#[test]
fn get_network_overhead_max_state_zero() {
    assert!(smart_proxy_overhead(i64::MAX, ZERO) > 0.0);
}

/// Java: `tlc2.tool.distributed.TLCWorkerSmartProxyTest#testGetNetworkOverheadMinStateZero`
#[test]
fn get_network_overhead_min_state_zero() {
    assert!(smart_proxy_overhead(i64::MIN, ZERO) > 0.0);
}

/// Java: `tlc2.tool.distributed.TLCWorkerSmartProxyTest#testGetNetworkOverheadZeroStateZero`
#[test]
fn get_network_overhead_zero_state_zero() {
    assert!(smart_proxy_overhead(0, ZERO) > 0.0);
}

/// Java: `tlc2.tool.distributed.TLCWorkerSmartProxyTest#testGetNetworkOverheadMinStateMax`
#[test]
fn get_network_overhead_min_state_max() {
    assert!(smart_proxy_overhead(i64::MIN, MAX_ARRAY_SIZE) > 0.0);
}

/// Java: `tlc2.tool.distributed.TLCWorkerSmartProxyTest#testGetNetworkOverheadMaxStateMa`
#[test]
fn get_network_overhead_max_state_ma() {
    assert!(smart_proxy_overhead(i64::MAX, MAX_ARRAY_SIZE) > 0.0);
}

/// Java: `tlc2.tool.distributed.TLCWorkerSmartProxyTest#testGetNetworkOverheadZeroStateMax`
#[test]
fn get_network_overhead_zero_state_max() {
    assert!(smart_proxy_overhead(0, MAX_ARRAY_SIZE) > 0.0);
}

// ------------------------------------------------------------ DynamicFPSetManagerTest

/// `fp.FaultyFPSet`: a `MemFPSet` whose `put` and `contains` fail after
/// their first invocation (a simulated network error).
#[derive(Default)]
struct FaultyFpSet {
    set: MemFpSet,
    puts: std::sync::Mutex<u32>,
    contains: std::sync::Mutex<u32>,
}

impl FpSetRmi for FaultyFpSet {
    fn put(&self, fp: u64) -> std::io::Result<bool> {
        let mut n = self.puts.lock().unwrap();
        *n += 1;
        if *n > 1 {
            return Err(std::io::Error::other("Test FPSet"));
        }
        self.set.put(fp)
    }
    fn contains(&self, fp: u64) -> std::io::Result<bool> {
        let mut n = self.contains.lock().unwrap();
        *n += 1;
        if *n > 1 {
            return Err(std::io::Error::other("Test FPSet"));
        }
        self.set.contains(fp)
    }
    fn contains_block(&self, fps: &[u64]) -> std::io::Result<BitVector> {
        // FPSet.containsBlock: contains(fp) for each fingerprint.
        let mut bv = BitVector::new(fps.len());
        for (i, &fp) in fps.iter().enumerate() {
            if !self.contains(fp)? {
                bv.set(i);
            }
        }
        Ok(bv)
    }
    fn size(&self) -> std::io::Result<u64> {
        self.set.size()
    }
    fn states_seen(&self) -> std::io::Result<u64> {
        self.set.states_seen()
    }
    fn check_fps(&self) -> std::io::Result<i64> {
        self.set.check_fps()
    }
    fn check_invariant(&self) -> std::io::Result<bool> {
        Ok(true)
    }
    fn begin_chkpt(&self, _f: Option<&str>) -> std::io::Result<()> {
        Ok(())
    }
    fn commit_chkpt(&self, _f: Option<&str>) -> std::io::Result<()> {
        Ok(())
    }
    fn recover(&self, _f: &str) -> std::io::Result<()> {
        Ok(())
    }
    fn exit(&self, _cleanup: bool) -> std::io::Result<()> {
        Ok(())
    }
    fn name(&self) -> String {
        "FaultyFPSet".into()
    }
}

fn mem() -> Arc<dyn FpSetRmi> {
    Arc::new(MemFpSet::default())
}

fn faulty() -> Arc<dyn FpSetRmi> {
    Arc::new(FaultyFpSet::default())
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testCtorInvalidZero`
#[test]
fn ctor_invalid_zero() {
    assert!(DynamicFpSetManager::new(0).is_err(), "Exception expected");
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testCtorInvalidMin1`
#[test]
fn ctor_invalid_min1() {
    assert!(DynamicFpSetManager::new(-1).is_err(), "Exception expected");
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testCtor1`
#[test]
fn ctor1() {
    assert_eq!(1, DynamicFpSetManager::new(1).unwrap().get_mask());
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testCtor10`
#[test]
fn ctor10() {
    assert_eq!(15, DynamicFpSetManager::new(10).unwrap().get_mask());
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testCtor31`
#[test]
fn ctor31() {
    assert_eq!(31, DynamicFpSetManager::new(31).unwrap().get_mask());
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testCtor32`
#[test]
fn ctor32() {
    assert_eq!(63, DynamicFpSetManager::new(32).unwrap().get_mask());
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testCtor33`
#[test]
fn ctor33() {
    assert_eq!(63, DynamicFpSetManager::new(33).unwrap().get_mask());
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testCtorMax`
#[test]
fn ctor_max() {
    assert_eq!(
        i32::MAX as u64,
        DynamicFpSetManager::new(i32::MAX).unwrap().get_mask()
    );
}

fn do_test_get_index(expected: i32, pairs: &[(i64, usize)]) {
    let dfm = DynamicFpSetManager::new(expected).unwrap();
    for i in 0..expected {
        dfm.register(mem(), &format!("localhost{}", i)).unwrap();
    }
    for &(fp, idx) in pairs {
        assert_eq!(idx, dfm.get_fpset_index(fp as u64), "fp {}", fp);
    }
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testGetIndexSingleFPSet`
#[test]
fn get_index_single_fpset() {
    do_test_get_index(1, &[(i64::MAX, 0), (i64::MIN, 0), (0, 0), (1, 0)]);
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testGetIndex10FPSet`
#[test]
fn get_index10_fpset() {
    let mut pairs = vec![(i64::MAX, 5), (i64::MIN, 0)];
    for i in 0..10 {
        pairs.push((i, i as usize));
    }
    pairs.extend([
        (10, 0),
        (11, 1),
        (12, 2),
        (48, 0),
        (49, 1),
        (50, 2),
        (51, 3),
    ]);
    do_test_get_index(10, &pairs);
}

fn managers(n: i32) -> DynamicFpSetManager {
    let dfm = DynamicFpSetManager::new(n).unwrap();
    for i in 0..n {
        dfm.register(mem(), &format!("localhost{}", i)).unwrap();
    }
    dfm
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testReassingInvalidMin1`
#[test]
fn reassing_invalid_min1() {
    assert!(managers(1).reassign(-1).is_err());
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testReassingInvalid2`
#[test]
fn reassing_invalid2() {
    assert!(managers(1).reassign(1).is_err());
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testReassingTerminate`
#[test]
fn reassing_terminate() {
    assert_eq!(Ok(-1), managers(1).reassign(0));
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testReassing`
#[test]
fn reassing() {
    let dfm = managers(10);
    // subsequently replace all FPSets until we hit the end of the list (-1)
    for (i, e) in [
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 5),
        (5, 6),
        (6, 7),
        (7, 8),
        (8, 9),
        (9, 0),
        (0, -1),
    ] {
        assert_eq!(Ok(e), dfm.reassign(i), "reassign({})", i);
    }
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testFailoverPut`
#[test]
fn failover_put() {
    let dfm = DynamicFpSetManager::new(2).unwrap();
    dfm.register(faulty(), "TestFPSet").unwrap();
    dfm.register(mem(), "RegularFPSet").unwrap();
    let fp = 2u64;
    assert_eq!(
        0,
        dfm.get_fpset_index(fp),
        "Assert fingerprint corresponds to TestFPSet"
    );
    // DFM behaves correctly while TestFPSet works as expected.
    assert!(!dfm.put(fp));
    assert!(dfm.contains(fp));
    // DFM fails over to the successor of TestFPSet (the fingerprint is
    // thought to be new after the crash).
    assert!(!dfm.put(fp));
    assert!(dfm.contains(fp));
}

fn two_blocks() -> Vec<Vec<u64>> {
    vec![vec![0], vec![1]]
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testFailoverPutBlock`
#[test]
fn failover_put_block() {
    let dfm = DynamicFpSetManager::new(2).unwrap();
    dfm.register(faulty(), "TestFPSet").unwrap();
    dfm.register(mem(), "RegularFPSet").unwrap();
    assert_eq!(2, dfm.num_of_servers());
    let fps = two_blocks();
    assert_eq!(0, dfm.get_fpset_index(0));
    assert_eq!(1, dfm.get_fpset_index(1));
    let bvs = dfm.put_block(&fps);
    assert_eq!((1, 1), (bvs[0].true_cnt(), bvs[1].true_cnt()));
    let bvs = dfm.contains_block(&fps);
    assert_eq!((0, 0), (bvs[0].true_cnt(), bvs[1].true_cnt()));
    let bvs = dfm.put_block(&fps);
    // fingerprint is unknown after the fpset crash
    assert_eq!((1, 0), (bvs[0].true_cnt(), bvs[1].true_cnt()));
    assert_eq!(1, dfm.num_of_alive_servers());
    let bvs = dfm.contains_block(&fps);
    assert_eq!((0, 0), (bvs[0].true_cnt(), bvs[1].true_cnt()));
}

fn failover_termination(concurrent: bool) {
    let dfm = DynamicFpSetManager::new(2).unwrap();
    dfm.register(faulty(), "TestFPSet1").unwrap();
    dfm.register(faulty(), "TestFPSet2").unwrap();
    let fps = two_blocks();
    assert_eq!(0, dfm.get_fpset_index(0));
    assert_eq!(1, dfm.get_fpset_index(1));
    let put = |f: &[Vec<u64>]| {
        if concurrent {
            dfm.put_block_concurrent(f)
        } else {
            dfm.put_block(f)
        }
    };
    let contains = |f: &[Vec<u64>]| {
        if concurrent {
            dfm.contains_block_concurrent(f)
        } else {
            dfm.contains_block(f)
        }
    };
    let bvs = put(&fps);
    assert_eq!((1, 1), (bvs[0].true_cnt(), bvs[1].true_cnt()));
    let bvs = contains(&fps);
    assert_eq!((0, 0), (bvs[0].true_cnt(), bvs[1].true_cnt()));
    let bvs = put(&fps);
    assert_eq!((1, 1), (bvs[0].true_cnt(), bvs[1].true_cnt()));
    // Both FPSets failed.
    assert_eq!(0, dfm.num_of_alive_servers());
    let bvs = contains(&fps);
    assert_eq!((1, 1), (bvs[0].true_cnt(), bvs[1].true_cnt()));
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testFailoverTerminationPutBlock`
#[test]
fn failover_termination_put_block() {
    failover_termination(false);
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testFailoverTerminationPutBlockConcurrent`
#[test]
fn failover_termination_put_block_concurrent() {
    failover_termination(true);
}

/// Java: `tlc2.tool.distributed.fp.DynamicFPSetManagerTest#testPutBlockConcurrentOrder`
#[test]
fn put_block_concurrent_order() {
    let n = 20;
    let dfm = DynamicFpSetManager::new(n).unwrap();
    for i in 0..n - 1 {
        dfm.register(mem(), &format!("TestFPSet{}", i)).unwrap();
    }
    let fp = 1u64;
    // a single non-empty fpset at the last position
    let last = MemFpSet::default();
    last.put(fp).unwrap();
    dfm.register(Arc::new(last), "localhost").unwrap();
    let fps: Vec<Vec<u64>> = (0..n).map(|_| vec![fp]).collect();
    let bvs = dfm.contains_block_concurrent(&fps);
    for b in bvs.iter().take(n as usize - 1) {
        assert_eq!(1, b.true_cnt());
    }
    assert_eq!(0, bvs[n as usize - 1].true_cnt());
}

// ------------------------------------------------------------ FPSetManagerTest

fn fpset_manager_test(expected: i32) {
    // fpBits = 1: two nested fingerprint sets.
    let manager = DynamicFpSetManager::new(expected).unwrap();
    for i in 0..2 {
        manager.register(mem(), &format!("localhost{}", i)).unwrap();
    }
    // Index uses LSBs
    assert_eq!(0, manager.get_fpset_index(0));
    assert_eq!(1, manager.get_fpset_index(1));
    assert_eq!(0, manager.get_fpset_index(2));
    assert_eq!(1, manager.get_fpset_index(3));
    assert_eq!(0, manager.get_fpset_index((1u64 << 63) + 2));
    assert_eq!(1, manager.get_fpset_index((1u64 << 63) + 1));
    let mut fps: Vec<u64> = vec![];
    for low in 1..=8u64 {
        for high in [0u64, 1 << 62, 1 << 63, 3 << 62] {
            fps.push(high + low);
        }
    }
    let mut unseen = fps.clone();
    for &fp in &fps {
        // Unseen fingerprints must not be in set.
        for &u in &unseen {
            assert!(!manager.contains(u));
        }
        unseen.retain(|&x| x != fp);
        assert!(!manager.put(fp), "{:064b}", fp);
        assert!(manager.contains(fp), "{:064b}", fp);
    }
    assert_eq!(fps.len() as u64, manager.size());
    assert!(manager.check_invariant());
}

/// Java: `tlc2.tool.distributed.fp.FPSetManagerTest#test2`
#[test]
fn fpset_manager_test2() {
    fpset_manager_test(2);
}

/// Java: `tlc2.tool.distributed.fp.FPSetManagerTest#test3`
#[test]
fn fpset_manager_test3() {
    fpset_manager_test(3);
}

/// Java: `tlc2.tool.distributed.fp.FPSetManagerTest#test4`
#[test]
fn fpset_manager_test4() {
    fpset_manager_test(4);
}

/// Java: `tlc2.tool.distributed.fp.FPSetManagerTest#test5`
#[test]
fn fpset_manager_test5() {
    fpset_manager_test(5);
}

/// Java: `tlc2.tool.distributed.fp.FPSetManagerTest#test8`
#[test]
fn fpset_manager_test8() {
    fpset_manager_test(8);
}

// ------------------------------------------------------------ our own tests

/// Write `files` into a fresh directory.
fn spec_dir(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let d = out_dir(&format!("spec-{}", test));
    for (name, text) in files {
        std::fs::write(d.join(name), text).unwrap();
    }
    d
}

/// The single-process run's (distinct states, states left).
fn plain(spec: &str, dir: &Path) -> (String, String) {
    let mut s = Setup::new(spec)
        .coverage(false)
        .no_generate_spec()
        .no_debugger()
        .dump_dot(false)
        .dump_trace(false);
    s.spec_dir = Some(dir.to_path_buf());
    let t = s.run();
    let st = t.recorder.get_records(ec::TLC_STATS);
    let st = st.last().expect("TLC_STATS");
    (st[1].clone(), st[2].clone())
}

const RECORDS: &str = r#"---- MODULE Records ----
EXTENDS Naturals, FiniteSets, Sequences
CONSTANT Procs
VARIABLES pc, msgs, cnt, log
Init == pc = [p \in Procs |-> "idle"] /\ msgs = {} /\ cnt = 0 /\ log = <<>>
Send(p) == /\ pc[p] = "idle"
           /\ pc' = [pc EXCEPT ![p] = "sent"]
           /\ msgs' = msgs \cup {[from |-> p, n |-> cnt, tag |-> "m" \o "sg"]}
           /\ cnt' = (cnt + 1) % 3
           /\ log' = IF Len(log) < 2 THEN Append(log, p) ELSE log
Recv(p) == /\ \E m \in msgs : m.from = p
           /\ pc' = [pc EXCEPT ![p] = "idle"]
           /\ msgs' = {m \in msgs : m.from # p}
           /\ UNCHANGED <<cnt, log>>
Next == \E p \in Procs : Send(p) \/ Recv(p)
Spec == Init /\ [][Next]_<<pc, msgs, cnt, log>>
TypeOK == /\ pc \in [Procs -> {"idle", "sent"}]
          /\ Cardinality(msgs) <= Cardinality(Procs)
====
"#;

const RECORDS_CFG: &str =
    "CONSTANT Procs = {p1, p2, p3, p4}\nSPECIFICATION Spec\nINVARIANT TypeOK\n";

/// Model values, strings created at run time, symmetry and a state
/// constraint (the processes must agree on the order of strings and model
/// values, `UniqueString.setSource(InternRMI)`).
const SYM: &str = r#"---- MODULE Sym ----
EXTENDS Naturals, Sequences, TLC
CONSTANT P
VARIABLES s, n, t
Init == s = [p \in P |-> 0] /\ n = 0 /\ t = {}
Next == \E p \in P : /\ s[p] < 5
                     /\ s' = [s EXCEPT ![p] = s[p] + 1]
                     /\ n' = n + 1
                     /\ t' = t \cup {ToString(s[p]) \o "x"}
Constr == n < 14
Perms == Permutations(P)
====
"#;

const SYM_CFG: &str =
    "CONSTANT P = {a, b, c, d}\nINIT Init\nNEXT Next\nCONSTRAINT Constr\nSYMMETRY Perms\n";

/// Distributed runs find the same distinct states as a single process, for
/// several numbers of workers, worker threads and fingerprint-set servers.
#[test]
fn counts_match_single_process() {
    let records = spec_dir(
        "records",
        &[("Records.tla", RECORDS), ("Records.cfg", RECORDS_CFG)],
    );
    let sym = spec_dir("sym", &[("Sym.tla", SYM), ("Sym.cfg", SYM_CFG)]);
    let bench = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../benchmarks/specs");
    let cases: Vec<(&str, PathBuf, Vec<Cluster>)> = vec![
        (
            "Records",
            records.clone(),
            vec![
                Cluster::new(1, 1, 0),
                Cluster::new(2, 2, 0),
                Cluster::new(3, 1, 2),
            ],
        ),
        (
            "Hanoi",
            bench.clone(),
            vec![Cluster::new(2, 1, 0), Cluster::new(1, 3, 1)],
        ),
        (
            "Sym",
            sym.clone(),
            vec![Cluster::new(3, 1, 0), Cluster::new(2, 2, 3)],
        ),
        (
            "MC06",
            base_path().join("EWD840"),
            vec![Cluster::new(3, 2, 2)],
        ),
    ];
    for (spec, dir, clusters) in &cases {
        let expected = plain(spec, dir);
        for c in clusters {
            let name = format!("counts-{}-{}-{}-{}", spec, c.workers, c.threads, c.fpsets);
            let r = distributed(&name, &dir.join(spec), &["-deadlock"], c);
            let st = r.stats();
            assert_eq!(
                (st[1].clone(), st[2].clone()),
                expected,
                "{} with {} workers x {} threads, {} fp sets:\n{}",
                spec,
                c.workers,
                c.threads,
                c.fpsets,
                r.summary()
            );
            assert!(r.tc.recorded(ec::TLC_SUCCESS), "{}", r.summary());
            assert_eq!(
                r.tc.recorder
                    .get_records(ec::TLC_DISTRIBUTED_WORKER_STATS)
                    .len(),
                c.workers * c.threads,
                "{}",
                r.summary()
            );
            for w in &r.workers {
                assert_eq!(
                    w.matches("work completed at:").count(),
                    c.threads,
                    "{}",
                    r.summary()
                );
            }
        }
    }
}

/// With several workers the error trace may be longer than the shortest,
/// but it is a behavior that ends in a violating state.
#[test]
fn violation_trace_with_several_workers() {
    for c in [Cluster::new(2, 2, 0), Cluster::new(2, 1, 2)] {
        let r = distributed(
            &format!("DieHardTrace-{}", c.fpsets),
            &model("DieHard"),
            &["-deadlock"],
            &c,
        );
        let t = &r.tc;
        assert!(
            t.recorded(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT),
            "{}",
            r.summary()
        );
        // Distributed TLC prints the trace only (not the violation's message).
        assert!(
            !t.recorded(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR),
            "{}",
            r.summary()
        );
        let trace = t.recorder.get_records(ec::TLC_STATE_PRINT2);
        assert!(trace.len() >= 7, "{}", r.summary());
        assert_eq!(trace[0][1], "<Initial predicate>");
        assert!(
            trace.last().unwrap()[2].contains("/\\ bigBucket = 4"),
            "{}",
            r.summary()
        );
        assert!(!t.recorded(ec::TLC_SEARCH_DEPTH), "{}", r.summary());
        assert!(!t.recorded(ec::GENERAL), "{}", r.summary());
    }
}

/// The state blocks (`/\\ ...` lines) of a trace recorded from Java TLC in
/// `tests/expected/lazy/<case>.out`.
fn java_trace_states(case: &str) -> Vec<String> {
    let out = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("tests/expected/lazy")
            .join(format!("{}.out", case)),
    )
    .unwrap();
    let mut states: Vec<Vec<&str>> = vec![];
    let mut inside = false;
    for l in out.lines() {
        if l.starts_with("State ") {
            states.push(vec![]);
            inside = true;
        } else if inside && l.starts_with("/\\ ") {
            states.last_mut().unwrap().push(l);
        } else {
            inside = false;
        }
    }
    states.into_iter().map(|s| s.join("\n")).collect()
}

/// Lazily represented sets (`SUBSET S`, `[S -> T]`, `S \X T`, ...) travel in
/// their structural form, as Java serialization sends SubsetValue & co.: the
/// violating state, which the worker computed from a state that went
/// through the server's queue, prints `subBig = SUBSET (1..8)` like Java's
/// sequential trace (`tests/expected/lazy/trace.out`).
#[test]
fn lazy_sets_in_transferred_states() {
    let r = distributed(
        "LazyState",
        &PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/expected/lazy/LazyState"),
        &["-deadlock"],
        &Cluster::new(1, 1, 0).unlimiting(),
    );
    let t = &r.tc;
    assert!(
        t.recorded(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT),
        "{}",
        r.summary()
    );
    let expected = java_trace_states("trace");
    let trace = t.recorder.get_records(ec::TLC_STATE_PRINT2);
    let got: Vec<String> = trace.iter().map(|r| r[2].trim_end().to_string()).collect();
    assert_eq!(got, expected, "{}", r.summary());
    assert!(!t.recorded(ec::GENERAL), "{}", r.summary());
}

const DEADLOCK: &str = r#"---- MODULE Deadlock ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
"#;

/// A deadlock is reported by the trace only (`WorkerException("Error:
/// deadlock reached.")`, whose message the server does not print).
#[test]
fn deadlock_trace() {
    let d = spec_dir(
        "deadlock",
        &[
            ("Deadlock.tla", DEADLOCK),
            ("Deadlock.cfg", "INIT Init\nNEXT Next\n"),
        ],
    );
    let r = distributed("Deadlock", &d.join("Deadlock"), &[], &Cluster::new(1, 1, 0));
    let t = &r.tc;
    assert!(!t.recorded(ec::TLC_DEADLOCK_REACHED), "{}", r.summary());
    let trace = t.recorder.get_records(ec::TLC_STATE_PRINT2);
    assert_eq!(trace.len(), 4, "{}", r.summary());
    assert_eq!(trace[3][2].trim(), "x = 3");
    t.assert_stats("4", "4", "0");
}

const LIVE: &str = r#"---- MODULE Live ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Spec == Init /\ [][Next]_x
Never == <>(x = 7)
====
"#;

/// Distributed TLC does not check liveness (temporal properties are
/// ignored, as in Java: `TLCServerMXWrapper`, "Distributed TLC does not
/// support liveness checking").
#[test]
fn liveness_is_not_checked() {
    let d = spec_dir(
        "live",
        &[
            ("Live.tla", LIVE),
            ("Live.cfg", "SPECIFICATION Spec\nPROPERTY Never\n"),
        ],
    );
    let r = distributed("Live", &d.join("Live"), &[], &Cluster::new(1, 2, 0));
    let t = &r.tc;
    assert!(t.recorded(ec::TLC_SUCCESS), "{}", r.summary());
    assert!(
        !t.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED),
        "{}",
        r.summary()
    );
    assert!(!t.recorded(ec::TLC_LIVE_IMPLIED), "{}", r.summary());
    t.assert_stats("4", "4", "0");
}

const SLOW: &str = r#"---- MODULE Slow ----
EXTENDS Naturals
CONSTANTS N, W
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < N /\ x' = x + 1 /\ y' = y
        \/ y < N /\ y' = y + 1 /\ x' = x
Work(n) == \A i \in 1..W : (n + i) % 7919 # 7918 \/ TRUE
Inv == Work(x) /\ Work(y)
====
"#;

const SLOW_CFG: &str = "CONSTANTS N = 160\n W = 2000\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

/// The distinct states of `Slow` ((N + 1)^2) and the states left.
fn slow_expected() -> (String, String) {
    ("25921".to_string(), "0".to_string())
}

/// A worker process killed during the search: the server reports the lost
/// worker, returns its states to the queue and the others finish the
/// search with the same result.
#[test]
fn worker_killed_mid_run() {
    let d = spec_dir("slow", &[("Slow.tla", SLOW), ("Slow.cfg", SLOW_CFG)]);
    let expected = slow_expected();
    let metadir = meta_root().join("distributed-killed");
    let args = vec![
        "-deadlock".to_string(),
        "-metadir".to_string(),
        metadir.to_string_lossy().to_string(),
        d.join("Slow").to_string_lossy().to_string(),
    ];
    let mut killed_at = None;
    let r = run_server("Killed", &args, &Cluster::new(2, 1, 0), |children, rec| {
        let deadline = Instant::now() + Duration::from_secs(30);
        wait_until(deadline, || {
            rec.get_records(ec::TLC_DISTRIBUTED_WORKER_REGISTERED).len() >= 2
        });
        std::thread::sleep(Duration::from_millis(500));
        killed_at = Some(rec.recorded(ec::TLC_FINISHED));
        let _ = children[0].kill();
    });
    let t = &r.tc;
    assert_eq!(
        killed_at,
        Some(false),
        "the run ended before a worker was killed"
    );
    assert!(
        t.recorded(ec::TLC_DISTRIBUTED_WORKER_DEREGISTERED),
        "{}",
        r.summary()
    );
    assert!(
        t.recorded(ec::TLC_DISTRIBUTED_WORKER_LOST),
        "{}",
        r.summary()
    );
    assert!(t.recorded(ec::TLC_SUCCESS), "{}", r.summary());
    let st = r.stats();
    assert_eq!((st[1].clone(), st[2].clone()), expected, "{}", r.summary());
    // Only the remaining worker's statistics are reported.
    assert_eq!(
        t.recorder
            .get_records(ec::TLC_DISTRIBUTED_WORKER_STATS)
            .len(),
        1,
        "{}",
        r.summary()
    );
}

/// Checkpoints of a distributed run, and recovery: a server (a separate
/// process) is killed after it took a checkpoint; a new server recovers
/// from it and finds the remaining states.
#[test]
fn checkpoint_and_recover() {
    let d = spec_dir("ckpt", &[("Slow.tla", SLOW), ("Slow.cfg", SLOW_CFG)]);
    let expected = slow_expected();
    let metaroot = out_dir("ckpt-meta");
    let port = free_port();
    let out = d.join("server.out");
    let f = std::fs::File::create(&out).unwrap();
    // The in-process servers of other tests set TLC properties in the
    // environment, which a server spawned meanwhile would inherit.
    let g = lock();
    let mut server = Proc(
        Command::new(TLC)
            .args([
                "TLCServer",
                "-deadlock",
                "-metadir",
                &metaroot.to_string_lossy(),
                &d.join("Slow").to_string_lossy(),
            ])
            .env(PORT, port.to_string())
            .env("TLC_DISTRIBUTED_BIND", "127.0.0.1")
            .env("tlc2.tool.distributed.TLCServer.report", "200")
            .env("tlc2.TLCGlobals.chkpt", "1")
            .stdout(f)
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    // A loaded machine can take a while to parse the spec and bind.
    let deadline = Instant::now() + timeout().max(Duration::from_secs(120));
    let read = || std::fs::read_to_string(&out).unwrap_or_default();
    assert!(
        wait_until(deadline, || read().contains("is ready")),
        "{}",
        read()
    );
    let wout = d.join("worker.out");
    let mut worker = spawn(&["TLCWorker", "localhost"], port, 1, &wout);
    let ok = wait_until(deadline, || {
        read().matches("Checkpointing completed").count() >= 2
    });
    let _ = server.kill();
    let _ = worker.kill();
    let _ = server.wait();
    let _ = worker.wait();
    drop(g);
    let text = read();
    assert!(ok, "no checkpoint:\n{}", text);
    assert!(
        !text.contains("Model checking completed"),
        "the run ended before it was killed:\n{}",
        text
    );
    assert!(
        text.contains("Checkpointing of run -- Checkpointing of run "),
        "{}",
        text
    );
    // The metadata directory of the killed run.
    let dirs: Vec<PathBuf> = std::fs::read_dir(&metaroot)
        .unwrap()
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.is_dir())
        .collect();
    assert_eq!(dirs.len(), 1, "{:?}", dirs);
    let chk = &dirs[0];
    for f in ["queue.chkpt", "Slow.st", "Slow.st.chkpt", "vars.chkpt"] {
        assert!(chk.join(f).is_file(), "{} missing in {}", f, chk.display());
    }
    let args = vec![
        "-deadlock".to_string(),
        "-recover".to_string(),
        chk.to_string_lossy().to_string(),
        d.join("Slow").to_string_lossy().to_string(),
    ];
    let r = run_server("Recover", &args, &Cluster::new(2, 1, 0), |_, _| {});
    let t = &r.tc;
    assert!(
        t.recorded(ec::TLC_CHECKPOINT_RECOVER_START),
        "{}",
        r.summary()
    );
    assert!(
        t.recorded(ec::TLC_CHECKPOINT_RECOVER_END),
        "{}",
        r.summary()
    );
    assert!(!t.recorded(ec::TLC_COMPUTING_INIT), "{}", r.summary());
    assert!(t.recorded(ec::TLC_SUCCESS), "{}", r.summary());
    let st = r.stats();
    assert_eq!((st[1].clone(), st[2].clone()), expected, "{}", r.summary());
    // A successful run deletes its metadata directory.
    assert!(!chk.exists());
}

/// The fingerprint-set server and a worker in one process
/// (`TLCWorkerAndFPSet`).
#[test]
fn worker_and_fpset_process() {
    let d = spec_dir(
        "wfp",
        &[("Records.tla", RECORDS), ("Records.cfg", RECORDS_CFG)],
    );
    let expected = plain("Records", &d);
    let mut c = Cluster::new(0, 2, 0);
    c.combined = 2;
    let r = distributed("WorkerAndFPSet", &d.join("Records"), &["-deadlock"], &c);
    let t = &r.tc;
    assert!(t.recorded(ec::TLC_SUCCESS), "{}", r.summary());
    assert_eq!(
        t.recorder
            .get_records(ec::TLC_DISTRIBUTED_SERVER_FPSET_REGISTERED)
            .len(),
        2,
        "{}",
        r.summary()
    );
    let st = r.stats();
    assert_eq!((st[1].clone(), st[2].clone()), expected, "{}", r.summary());
    for w in &r.workers {
        assert!(w.contains("TLC Distributed FP Server"), "{}", w);
        assert!(w.contains("TLC Worker"), "{}", w);
        assert_eq!(w.matches("work completed at:").count(), 2, "{}", w);
        assert!(w.contains("work completed. Thank you!"), "{}", w);
    }
}

/// A test that fails while a server process runs doesn't leave it behind:
/// `Proc` kills its process when the panic unwinds past it.
#[test]
fn failing_test_kills_its_processes() {
    let d = spec_dir("orphan", &[("Slow.tla", SLOW), ("Slow.cfg", SLOW_CFG)]);
    let out = d.join("server.out");
    let slow = d.join("Slow").to_string_lossy().to_string();
    let port = free_port();
    let pid = std::sync::Mutex::new(None);
    // The in-process servers of other tests set TLC properties in the
    // environment, which a server spawned meanwhile would inherit.
    let _g = lock();
    let r = std::panic::catch_unwind(|| {
        // A server waits for workers forever.
        let p = spawn(&["TLCServer", "-deadlock", &slow], port, 1, &out);
        *pid.lock().unwrap() = Some(p.id());
        let read = || std::fs::read_to_string(&out).unwrap_or_default();
        let deadline = Instant::now() + timeout().max(Duration::from_secs(120));
        wait_until(deadline, || read().contains("is ready"));
        panic!("forced test failure");
    });
    assert!(r.is_err());
    let pid = pid.into_inner().unwrap().expect("server spawned");
    // `kill -0` fails once the process is gone (it was reaped by `Proc`).
    let alive = Command::new("kill")
        .args(["-0", &pid.to_string()])
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false);
    assert!(!alive, "server {} survived the failing test", pid);
}

//! `tlc2.tool.distributed.TLCWorker` (with `TLCWorkerRunnable` and the
//! worker's `TLCTimerTask`), `TLCWorkerRMI` and its server-side stub,
//! `TLCWorkerSmartProxy` and `NextStateResult`.

use crate::distributed::app::{App, AppError, TLCState, WorkerException};
use crate::distributed::fp::FpSetManager;
use crate::distributed::wire::{self, Conn, In, Out};
use crate::distributed::{hostname, now_millis, port, prop_int};
use crate::ec;
use crate::mp;
use std::collections::BTreeMap;
use std::io;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::Duration;

// ------------------------------------------------------------ NextStateResult

/// `NextStateResult`: the new successors (and their fingerprints) per
/// fingerprint set, the computation time and the number of successors
/// generated.
pub struct NextStateResult {
    pub next_states: Vec<Vec<TLCState>>,
    pub next_fps: Vec<Vec<u64>>,
    pub computation_time: i64,
    pub states_computed: i64,
}

impl NextStateResult {
    /// `getStatesComputedDelta()`: `statesComputed - nextStates.length`
    /// (the number of fingerprint sets, as in Java).
    pub fn states_computed_delta(&self) -> i64 {
        self.states_computed - self.next_states.len() as i64
    }
}

/// The exceptions of a `TLCWorkerRMI` call.
#[derive(Debug)]
pub enum CallError {
    /// `WorkerException`.
    Worker(WorkerException),
    /// `RemoteException`; `recoverable` (`TLCServerThread.isRecoverable`):
    /// the transfer failed (an `EOFException` without a message, or the
    /// worker ran out of memory), so fewer states might succeed.
    Remote { msg: String, recoverable: bool },
}

impl CallError {
    fn io(e: io::Error, reading: bool) -> CallError {
        // A connection that ends while the reply is read is Java's
        // UnmarshalException caused by an EOFException without a message.
        let eof = matches!(
            e.kind(),
            io::ErrorKind::UnexpectedEof | io::ErrorKind::ConnectionReset
        );
        CallError::Remote {
            msg: e.to_string(),
            recoverable: reading && eof,
        }
    }
}

/// `TLCWorkerRMI`.
pub trait TLCWorkerRmi: Send {
    fn get_next_states(&mut self, states: &[TLCState]) -> Result<NextStateResult, CallError>;
    fn is_alive(&mut self) -> Result<bool, CallError>;
    fn exit(&mut self) -> Result<(), CallError>;
    fn uri(&self) -> String;
    fn cache_rate_ratio(&mut self) -> Result<f64, CallError>;
}

/// `TLCWorkerSmartProxy`: measures the network overhead of `getNextStates`.
pub struct SmartProxy {
    worker: Box<dyn TLCWorkerRmi>,
    network_overhead: f64,
}

impl SmartProxy {
    pub fn new(worker: Box<dyn TLCWorkerRmi>) -> SmartProxy {
        SmartProxy {
            worker,
            network_overhead: f64::MAX,
        }
    }

    pub fn get_next_states(&mut self, states: &[TLCState]) -> Result<NextStateResult, CallError> {
        let start = now_millis();
        let r = self.worker.get_next_states(states)?;
        // At least one millisecond if below the clock's resolution.
        let rtt = (now_millis() - start) + 1;
        // sanitizeComputationTime: Math.max(Math.abs(t), 1).
        let ct = r.computation_time.wrapping_abs().max(1);
        let network = ((rtt.wrapping_sub(ct)) as f64).max(0.00001);
        let pct = network / rtt as f64;
        self.network_overhead = pct / states.len() as f64;
        Ok(r)
    }

    /// `getNetworkOverhead()`.
    pub fn network_overhead(&self) -> f64 {
        self.network_overhead
    }

    pub fn exit(&mut self) -> Result<(), CallError> {
        self.worker.exit()
    }
    pub fn uri(&self) -> String {
        self.worker.uri()
    }
    pub fn is_alive(&mut self) -> Result<bool, CallError> {
        self.worker.is_alive()
    }
    pub fn cache_rate_ratio(&mut self) -> Result<f64, CallError> {
        self.worker.cache_rate_ratio()
    }
}

/// The server's stub of a worker (one connection per worker thread).
pub struct RemoteWorker {
    conn: Conn,
    uri: String,
    nvars: usize,
    /// The connection failed: RMI would have to connect again, which fails
    /// for a worker that is gone (`ConnectException`).
    dead: bool,
}

impl RemoteWorker {
    pub fn new(conn: Conn, uri: String, nvars: usize) -> RemoteWorker {
        RemoteWorker {
            conn,
            uri,
            nvars,
            dead: false,
        }
    }

    fn call(&mut self, req: &Out) -> Result<Vec<u8>, CallError> {
        if self.dead {
            return Err(CallError::Remote {
                msg: format!(
                    "Connection refused to host: {}; nested exception is: \n\tjava.net.ConnectException: Connection refused",
                    self.uri
                ),
                recoverable: false,
            });
        }
        let r = self.call0(req);
        if r.is_err() {
            self.dead = true;
            self.conn.shutdown();
        }
        r
    }

    fn call0(&mut self, req: &Out) -> Result<Vec<u8>, CallError> {
        self.conn
            .send(&req.buf)
            .map_err(|e| CallError::io(e, false))?;
        let r = self.conn.recv().map_err(|e| CallError::io(e, true))?;
        match r.first() {
            Some(&wire::OK) => Ok(r[1..].to_vec()),
            _ => Err(CallError::Remote {
                msg: In::new(r.get(1..).unwrap_or(&[])).str().unwrap_or_default(),
                recoverable: false,
            }),
        }
    }
}

fn bad(e: io::Error) -> CallError {
    CallError::Remote {
        msg: e.to_string(),
        recoverable: false,
    }
}

impl TLCWorkerRmi for RemoteWorker {
    fn get_next_states(&mut self, states: &[TLCState]) -> Result<NextStateResult, CallError> {
        let mut o = Out::new(wire::W_NEXT_STATES);
        o.states(states).map_err(bad)?;
        let r = self.call(&o)?;
        let mut i = In::new(&r);
        match i.u8().map_err(bad)? {
            wire::R_RESULT => {
                let n = i.i32().map_err(bad)?;
                let mut next_states = vec![];
                let mut next_fps = vec![];
                for _ in 0..n {
                    next_states.push(i.states(self.nvars).map_err(bad)?);
                    next_fps.push(i.u64s().map_err(bad)?);
                }
                Ok(NextStateResult {
                    next_states,
                    next_fps,
                    computation_time: i.i64().map_err(bad)?,
                    states_computed: i.i64().map_err(bad)?,
                })
            }
            wire::R_WORKER_EXCEPTION => {
                let msg = i.str().map_err(bad)?;
                let s1 = i.states(self.nvars).map_err(bad)?.pop();
                let s2 = i.pstate().map_err(bad)?;
                Err(CallError::Worker(WorkerException {
                    msg,
                    state1: s1,
                    state2: s2,
                }))
            }
            _ => Err(CallError::Remote {
                msg: i.str().unwrap_or_default(),
                recoverable: i.bool().unwrap_or(false),
            }),
        }
    }
    fn is_alive(&mut self) -> Result<bool, CallError> {
        let r = self.call(&Out::new(wire::W_IS_ALIVE))?;
        In::new(&r).bool().map_err(bad)
    }
    fn exit(&mut self) -> Result<(), CallError> {
        self.call(&Out::new(wire::W_EXIT)).map(|_| ())
    }
    fn uri(&self) -> String {
        self.uri.clone()
    }
    fn cache_rate_ratio(&mut self) -> Result<f64, CallError> {
        let r = self.call(&Out::new(wire::W_CACHE_RATIO))?;
        In::new(&r).f64().map_err(bad)
    }
}

// ------------------------------------------------------------ the worker

/// `tlc2.util.SimpleCache`: a direct-mapped cache of recent fingerprints.
pub struct SimpleCache {
    hit: u64,
    miss: u64,
    mask: u64,
    cache: Vec<u64>,
}

impl Default for SimpleCache {
    fn default() -> Self {
        SimpleCache::new(10)
    }
}

impl SimpleCache {
    pub fn new(bits: u32) -> SimpleCache {
        SimpleCache {
            hit: 1,
            miss: 1,
            mask: (1u64 << bits) - 1,
            cache: vec![0; 1 << bits],
        }
    }

    /// `hit(fp)`: true if `fp` is the cached fingerprint of its slot (else
    /// it becomes the slot's fingerprint).
    pub fn hit(&mut self, fp: u64) -> bool {
        let i = (fp & self.mask) as usize;
        if self.cache[i] == fp {
            self.hit += 1;
            true
        } else {
            self.miss += 1;
            self.cache[i] = fp;
            false
        }
    }

    /// `getHitRatio()`.
    pub fn hit_ratio(&self) -> f64 {
        self.hit as f64 / self.miss as f64
    }
}

/// A `TLCWorker` (one per worker thread).
pub struct Worker {
    app: Arc<App>,
    fpm: Arc<dyn FpSetManager>,
    uri_host: String,
    cache: Mutex<SimpleCache>,
    computing: AtomicBool,
    last_invocation: AtomicI64,
    overall: AtomicU64,
    exited: AtomicBool,
    latch: Arc<Latch>,
}

/// `CountDownLatch`.
pub struct Latch {
    n: Mutex<usize>,
    cv: Condvar,
}

impl Latch {
    pub fn new(n: usize) -> Latch {
        Latch {
            n: Mutex::new(n),
            cv: Condvar::new(),
        }
    }
    pub fn count_down(&self) {
        let mut n = self.n.lock().unwrap();
        if *n > 0 {
            *n -= 1;
        }
        self.cv.notify_all();
    }
    pub fn count(&self) -> usize {
        *self.n.lock().unwrap()
    }
    pub fn wait(&self) {
        let mut n = self.n.lock().unwrap();
        while *n > 0 {
            n = self.cv.wait(n).unwrap();
        }
    }
}

impl Worker {
    /// `getNextStates(states)`.
    pub fn get_next_states(&self, states: &[TLCState]) -> Result<NextStateResult, WorkerException> {
        self.computing.store(true, Ordering::SeqCst);
        let r = self.get_next_states0(states);
        self.computing.store(false, Ordering::SeqCst);
        r
    }

    fn get_next_states0(&self, states: &[TLCState]) -> Result<NextStateResult, WorkerException> {
        let start = now_millis();
        self.last_invocation.store(start, Ordering::SeqCst);
        let mut computed: i64 = 0;
        let app = &self.app;
        // The successors not in the cache, ordered by fingerprint (TreeSet
        // of Holder, compared as signed longs; duplicates dropped).
        let mut tree: BTreeMap<i64, (TLCState, TLCState)> = BTreeMap::new();
        let wrap = |e: AppError, s1: &TLCState, s2: Option<&TLCState>| match e {
            AppError::Violation(w) => w,
            AppError::Eval(e) => WorkerException {
                msg: crate::checker::error_text(&e),
                state1: Some(s1.clone()),
                state2: s2.map(crate::distributed::app::PState::of),
            },
        };
        {
            let mut cache = self.cache.lock().unwrap();
            for s1 in states {
                let next = app.get_next_states(s1).map_err(|e| wrap(e, s1, None))?;
                computed += next.len() as i64;
                for s2 in next {
                    let fp = app
                        .fingerprint(&s2.vals)
                        .map_err(|e| wrap(AppError::Eval(e), s1, None))?;
                    if !cache.hit(fp) {
                        tree.entry(fp as i64).or_insert((s2, s1.clone()));
                    }
                }
            }
        }
        self.overall.fetch_add(computed as u64, Ordering::Relaxed);
        let n = self.fpm.num_of_servers();
        let mut pvv: Vec<Vec<TLCState>> = vec![vec![]; n];
        let mut nvv: Vec<Vec<TLCState>> = vec![vec![]; n];
        let mut fpvv: Vec<Vec<u64>> = vec![vec![]; n];
        for (fp, (s2, s1)) in tree {
            let fp = fp as u64;
            let i = self.fpm.get_fpset_index(fp);
            pvv[i].push(s1);
            nvv[i].push(s2);
            fpvv[i].push(fp);
        }
        let visited = self.fpm.contains_block_concurrent(&fpvv);
        let mut new_states: Vec<Vec<TLCState>> = vec![vec![]; n];
        let mut new_fps: Vec<Vec<u64>> = vec![vec![]; n];
        for i in 0..n {
            for idx in visited[i].iter() {
                let s1 = &pvv[i][idx];
                let s2 = &nvv[i][idx];
                app.check_state(Some(s1), s2)
                    .map_err(|e| wrap(e, s1, Some(s2)))?;
                let ok = app
                    .is_in_model(s2)
                    .and_then(|b| Ok(b && app.is_in_actions(s1, s2)?))
                    .map_err(|e| wrap(AppError::Eval(e), s1, Some(s2)))?;
                if ok {
                    let mut s2 = s2.clone();
                    s2.uid = s1.uid;
                    new_states[i].push(s2);
                    new_fps[i].push(fpvv[i][idx]);
                }
            }
        }
        Ok(NextStateResult {
            next_states: new_states,
            next_fps: new_fps,
            computation_time: now_millis() - start,
            states_computed: computed,
        })
    }

    /// `exit()`.
    pub fn exit(&self) {
        if self.exited.swap(true, Ordering::SeqCst) {
            return;
        }
        let ratio = self.cache.lock().unwrap().hit_ratio();
        mp::println(&format!(
            "{}, work completed at: {} Computed: {} and a cache hit ratio of {}, Thank you!",
            self.uri_host,
            mp::java_date(),
            self.overall.load(Ordering::Relaxed),
            crate::distributed::decimal_format(ratio)
        ));
        self.latch.count_down();
    }

    /// Serve the server's calls on this worker's connection.
    fn serve(&self, mut c: Conn) {
        let nvars = self.app.nvars();
        loop {
            let Ok(req) = c.recv() else {
                // The server is gone; the keep-alive timer exits the worker.
                return;
            };
            let mut i = In::new(&req);
            let r: io::Result<()> = (|| match i.u8()? {
                wire::W_NEXT_STATES => {
                    let states = i.states(nvars)?;
                    let mut o = Out::default();
                    match self.get_next_states(&states) {
                        Ok(res) => {
                            o.u8(wire::R_RESULT).i32(res.next_states.len() as i32);
                            for (s, f) in res.next_states.iter().zip(res.next_fps.iter()) {
                                o.states(s)?;
                                o.u64s(f);
                            }
                            o.i64(res.computation_time).i64(res.states_computed);
                        }
                        Err(we) => {
                            o.u8(wire::R_WORKER_EXCEPTION).str(&we.msg);
                            let s1: Vec<TLCState> = we.state1.iter().cloned().collect();
                            o.states(&s1)?;
                            o.pstate(we.state2.as_ref())?;
                        }
                    }
                    c.reply(Ok(o))
                }
                wire::W_IS_ALIVE => {
                    let mut o = Out::default();
                    o.bool(true);
                    c.reply(Ok(o))
                }
                wire::W_CACHE_RATIO => {
                    let mut o = Out::default();
                    o.f64(self.cache.lock().unwrap().hit_ratio());
                    c.reply(Ok(o))
                }
                wire::W_EXIT => {
                    // Reply before counting the process latch down: Java's
                    // `exit()` counts down inside the RMI call, but
                    // `awaitTermination()` then sleeps 10s before main()
                    // returns, so the reply always reaches the server. We
                    // don't sleep, so with several worker threads the last
                    // countdown could end the process before the reply is
                    // written and the server would report "Ignoring attempt
                    // to exit dead worker".
                    let r = c.reply(Ok(Out::default()));
                    self.exit();
                    r?;
                    Err(io::Error::other("exit"))
                }
                t => c.reply(Err(format!("unknown request {}", t))),
            })();
            if r.is_err() {
                return;
            }
        }
    }
}

// ------------------------------------------------------------ lookup

/// `Naming.lookup("//host:port/name")`, repeated until the server is up
/// (Java's sleeps: √i seconds, i doubling). With `ROLE_CONTROL` the
/// server answers "not bound" until its initial states are computed.
pub fn lookup(server: &str, role: u8, _fpset: bool) -> io::Result<Conn> {
    lookup_with(server, role, &[])
}

pub fn lookup_with(server: &str, role: u8, data: &[u8]) -> io::Result<Conn> {
    let mut i: u64 = 1;
    loop {
        let sleep = (i as f64).sqrt() as u64;
        match Conn::connect((server, port())) {
            Err(e) if e.kind() == io::ErrorKind::ConnectionRefused => {
                mp::println(&format!(
                    "Server {} unreachable, sleeping {}s for server to come online...",
                    server, sleep
                ));
            }
            Err(e) => return Err(e),
            Ok(mut c) => {
                let (st, msg) = c.hello(role, data)?;
                match st {
                    wire::HELLO_OK => return Ok(c),
                    wire::HELLO_NOT_BOUND => mp::println(&format!(
                        "Server {} reachable but not ready yet, sleeping {}s for server to come online...",
                        server, sleep
                    )),
                    _ => return Err(io::Error::other(msg)),
                }
            }
        }
        std::thread::sleep(Duration::from_secs(sleep));
        i *= 2;
    }
}

fn worker_usage(msg: &str) -> i32 {
    mp::println(msg);
    mp::println("Usage: java tlc2.tool.distributed.TLCWorker host");
    0
}

/// `TLCWorker.main`.
pub fn main(args: &[String]) -> i32 {
    mp::println(&format!("TLC Worker {}", crate::driver::VERSION));
    if args.len() != 1 {
        return worker_usage("Error: Missing hostname of the TLC server to be contacted.");
    }
    let server = args[0].clone();
    let cores = prop_int(
        "tlc2.tool.distributed.TLCWorker.threadCount",
        std::thread::available_parallelism().map_or(1, |n| n.get()) as i64,
    )
    .max(1) as usize;
    let latch = Arc::new(Latch::new(cores));
    match start(&server, cores, latch.clone()) {
        Ok(tmp) => {
            mp::flush();
            latch.wait();
            if let Some(d) = tmp {
                let _ = std::fs::remove_dir_all(d);
            }
        }
        Err(e) => {
            mp::print_error(
                ec::GENERAL,
                &[mp::ec_general_msg(
                    "",
                    "java.rmi.RemoteException",
                    Some(&e.to_string()),
                )],
            );
            mp::println(&format!(
                "Error: Failed to start worker  for server {}.\n{}",
                server, e
            ));
            mp::flush();
        }
    }
    0
}

/// Fetch the spec, start the worker threads and the keep-alive timer.
/// Returns the temporary directory holding the spec's files.
fn start(server: &str, cores: usize, latch: Arc<Latch>) -> io::Result<Option<std::path::PathBuf>> {
    let url = format!("//{}:{}/TLCServerWORKER", server, port());
    let control = lookup(server, wire::ROLE_CONTROL, false)?;
    let control = Arc::new(Mutex::new(control));
    // FP64.Init(server.getIrredPolyForFP())
    let fp_index = {
        let r = control
            .lock()
            .unwrap()
            .call_ok(&Out::new(wire::C_IRRED_POLY))?;
        In::new(&r).i32()? as usize
    };
    // UniqueString.setSource(server): "this call has to be made before the
    // first UniqueString gets created".
    {
        let c = control.clone();
        tla_front::intern::set_source(Some(Box::new(move |s: &str| {
            let mut o = Out::new(wire::C_INTERN);
            o.str(s);
            let r = c
                .lock()
                .unwrap()
                .call_ok(&o)
                .unwrap_or_else(|e| panic!("TLCServer intern({}) failed: {}", s, e));
            In::new(&r).i32().expect("intern token") as u32
        })));
    }
    // RMIFilenameToStreamResolver: the spec's files from the server.
    let (root, cfg, deadlock) = {
        let r = control.lock().unwrap().call_ok(&Out::new(wire::C_SPEC))?;
        let mut i = In::new(&r);
        (i.str()?, i.str()?, i.bool()?)
    };
    let tmp = std::env::temp_dir().join(format!("tlc-{}-{}", std::process::id(), now_millis()));
    std::fs::create_dir_all(&tmp)?;
    {
        let r = control.lock().unwrap().call_ok(&Out::new(wire::C_FILES))?;
        let mut i = In::new(&r);
        let n = i.i32()?;
        for _ in 0..n {
            let name = i.str()?;
            let bytes = i.bytes()?;
            // Strip the path: only file names (RMIFilenameToStreamResolver).
            let name = std::path::Path::new(&name)
                .file_name()
                .map(|f| f.to_string_lossy().to_string())
                .unwrap_or(name);
            std::fs::write(tmp.join(name), bytes)?;
        }
    }
    let mut opts = crate::driver::Options::new(tmp.join(format!("{}.tla", root)));
    opts.config = Some(tmp.join(&cfg));
    opts.check_deadlock = deadlock;
    opts.fp_index = fp_index;
    opts.te.generate = false;
    let app = match App::build(opts) {
        Ok(a) => Arc::new(a),
        Err(_) => return Err(io::Error::other("the specification could not be processed")),
    };
    let fpm = {
        let r = control
            .lock()
            .unwrap()
            .call_ok(&Out::new(wire::C_FPSET_MANAGER))?;
        crate::distributed::fp::manager_from_wire(&r, &format!("{}:{}", server, port()))?
    };
    let host = canonical_host();
    let mut workers: Vec<Arc<Worker>> = vec![];
    for j in 0..cores {
        let w = Arc::new(Worker {
            app: app.clone(),
            fpm: fpm.clone(),
            uri_host: host.clone(),
            cache: Mutex::new(SimpleCache::default()),
            computing: AtomicBool::new(false),
            last_invocation: AtomicI64::new(0),
            overall: AtomicU64::new(0),
            exited: AtomicBool::new(false),
            latch: latch.clone(),
        });
        workers.push(w.clone());
        let server = server.to_string();
        let host = host.clone();
        std::thread::Builder::new()
            .name(format!(
                "{}{:03}",
                crate::distributed::THREAD_NAME_PREFIX,
                j
            ))
            .stack_size(crate::distributed::EVAL_STACK)
            .spawn(move || {
                // TLCWorkerRunnable: create the worker and register it.
                let c = match Conn::connect((server.as_str(), port())) {
                    Ok(c) => c,
                    Err(e) => {
                        mp::println(&format!("Exception in thread: {}", e));
                        w.latch.count_down();
                        return;
                    }
                };
                let local = c.stream().local_addr().map(|a| a.port()).unwrap_or(0);
                let uri = format!("rmi://{}:{}/{}", host, local, j);
                let mut c = c;
                let mut o = Out::default();
                o.str(&uri);
                match c.hello(wire::ROLE_WORKER, &o.buf) {
                    Ok((wire::HELLO_OK, _)) => w.serve(c),
                    _ => w.latch.count_down(),
                }
            })?;
    }
    // The keep-alive timer (TLCTimerTask): exit the workers once the server
    // is gone or done.
    {
        let workers = workers.clone();
        let server = server.to_string();
        std::thread::Builder::new()
            .name("TLCWorker KeepAlive Timer".into())
            .spawn(move || keep_alive(&server, &url, &workers))?;
    }
    mp::println(&format!(
        "TLC worker with {} threads ready at: {}",
        cores,
        mp::java_date()
    ));
    Ok(Some(tmp))
}

/// `InetAddress.getLocalHost().getCanonicalHostName()`.
fn canonical_host() -> String {
    hostname()
}

/// `TLCTimerTask` (of the worker): every 60s (first after 10s), if no
/// worker thread was invoked within `tlc2.tool.distributed.TLCTimerTask.timeout`
/// seconds (default 60), ask the server whether it is still running.
fn keep_alive(server: &str, _url: &str, workers: &[Arc<Worker>]) {
    let timeout = prop_int("tlc2.tool.distributed.TLCTimerTask.timeout", 60) * 1000;
    std::thread::sleep(Duration::from_millis(10_000));
    loop {
        if workers.iter().all(|w| w.exited.load(Ordering::SeqCst)) {
            return;
        }
        let computing = workers.iter().any(|w| w.computing.load(Ordering::SeqCst));
        let last = workers
            .iter()
            .map(|w| w.last_invocation.load(Ordering::SeqCst))
            .max()
            .unwrap_or(0);
        if !computing && (last == 0 || now_millis() - last > timeout) {
            let r: io::Result<bool> = (|| {
                let mut c = Conn::connect((server, port()))?;
                let (st, msg) = c.hello(wire::ROLE_CONTROL, &[])?;
                if st == wire::HELLO_NOT_BOUND {
                    return Err(io::Error::other("TLCServerWORKER not bound"));
                }
                if st != wire::HELLO_OK {
                    return Err(io::Error::other(msg));
                }
                let r = c.call_ok(&Out::new(wire::C_IS_DONE))?;
                In::new(&r).bool()
            })();
            match r {
                Ok(false) => {}
                Ok(true) => {
                    mp::print_error(ec::TLC_DISTRIBUTED_SERVER_FINISHED, &[]);
                    for w in workers {
                        w.exit();
                    }
                    return;
                }
                Err(e) => {
                    mp::print_error(ec::TLC_DISTRIBUTED_SERVER_NOT_RUNNING, &[e.to_string()]);
                    for w in workers {
                        w.exit();
                    }
                    return;
                }
            }
        }
        std::thread::sleep(Duration::from_millis(60_000));
    }
}

/// `TLCWorkerAndFPSet.main`: a fingerprint-set server and a worker in one
/// process.
pub fn worker_and_fpset_main(args: &[String]) -> i32 {
    let a = args.to_vec();
    let fps = std::thread::Builder::new()
        .name("tlc2.tool.distributed.fp.DistributedFPSet".into())
        .spawn(move || crate::distributed::fp::distributed_fpset_main(&a))
        .ok();
    let a = args.to_vec();
    let w = std::thread::Builder::new()
        .name("tlc2.tool.distributed.TLCWorker".into())
        .stack_size(crate::distributed::EVAL_STACK)
        .spawn(move || main(&a))
        .ok();
    let code = w.and_then(|h| h.join().ok()).unwrap_or(0);
    if let Some(h) = fps {
        let _ = h.join();
    }
    code
}

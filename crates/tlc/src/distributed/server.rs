//! `tlc2.tool.distributed.TLCServer` (and `DistributedFPSetTLCServer`),
//! `TLCServerThread` with its keep-alive `TLCTimerTask`, the server's state
//! queue (`StateQueue`/`DiskStateQueue`) and trace (`TLCTrace`).

use crate::varc::VArc;
use crate::distributed::app::{App, AppArgs, AppError, PState, TLCState};
use crate::distributed::fp::{
    DynamicFpSetManager, FpSetManager, MemFpSet, NonDistributedFpSetManager, RemoteFpSet,
};
use crate::distributed::selector::BlockSelector;
use crate::distributed::wire::{self, Conn, In, Out};
use crate::distributed::worker::{CallError, RemoteWorker, SmartProxy};
use crate::distributed::{hostname, now_millis, prop_bool, prop_int};
use crate::ec;
use crate::mp;
use crate::value::EvalError;
use std::collections::VecDeque;
use std::io;
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::Duration;

const SERVER: &str = "tlc2.tool.distributed.TLCServer";

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

// ------------------------------------------------------------ StateQueue

struct QInner {
    q: VecDeque<TLCState>,
    waiting: usize,
    finish: bool,
    stop: bool,
}

/// `tlc2.tool.queue.StateQueue` (the server's `DiskStateQueue`, in
/// memory). The number of consumers is `TLCGlobals.getNumWorkers()`, which
/// changes as workers register and disconnect.
pub struct StateQueue {
    inner: Mutex<QInner>,
    cv: Condvar,
    mu: Condvar,
    workers: Arc<AtomicUsize>,
}

impl StateQueue {
    pub fn new(workers: Arc<AtomicUsize>) -> StateQueue {
        StateQueue {
            inner: Mutex::new(QInner {
                q: VecDeque::new(),
                waiting: 0,
                finish: false,
                stop: false,
            }),
            cv: Condvar::new(),
            mu: Condvar::new(),
            workers,
        }
    }

    pub fn size(&self) -> u64 {
        lock(&self.inner).q.len() as u64
    }

    pub fn is_empty(&self) -> bool {
        lock(&self.inner).q.is_empty()
    }

    /// `enqueue` / `sEnqueue`.
    pub fn s_enqueue(&self, states: Vec<TLCState>) {
        let mut g = lock(&self.inner);
        g.q.extend(states);
        if g.waiting > 0 && !g.stop {
            self.cv.notify_all();
        }
    }

    /// `sDequeue(cnt)`: up to `cnt` states; `None` when all work is done.
    pub fn s_dequeue(&self, cnt: usize) -> Option<Vec<TLCState>> {
        let mut g = lock(&self.inner);
        if g.finish {
            return None;
        }
        while g.q.is_empty() || g.stop {
            g.waiting += 1;
            // The last consumer to wait finds all others waiting: done.
            if g.waiting >= self.workers.load(Ordering::SeqCst) {
                if g.q.is_empty() {
                    g.waiting -= 1;
                    return None;
                }
                self.mu.notify_all();
            }
            g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner());
            g.waiting -= 1;
            if g.finish {
                return None;
            }
        }
        let n = cnt.min(g.q.len());
        Some(g.q.drain(..n).collect())
    }

    /// `finishAll()`.
    pub fn finish_all(&self) {
        let mut g = lock(&self.inner);
        g.finish = true;
        self.cv.notify_all();
        self.mu.notify_all();
    }

    /// `suspendAll()`: false if the search is already finished.
    pub fn suspend_all(&self) -> bool {
        let mut g = lock(&self.inner);
        if g.finish {
            return false;
        }
        g.stop = true;
        while g.waiting < self.workers.load(Ordering::SeqCst) {
            if g.finish {
                return false;
            }
            g = self
                .mu
                .wait_timeout(g, Duration::from_millis(100))
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
        !g.finish
    }

    /// `resumeAll()`.
    pub fn resume_all(&self) {
        let mut g = lock(&self.inner);
        g.stop = false;
        self.cv.notify_all();
    }

    /// `resumeAllStuck()`.
    pub fn resume_all_stuck(&self) {
        let g = lock(&self.inner);
        if g.stop {
            self.mu.notify_all();
        }
        if !g.stop && !g.q.is_empty() && g.waiting > 0 {
            self.cv.notify_all();
        }
    }

    /// `notifyAll()` on the queue (a consumer disappeared).
    pub fn notify_all(&self) {
        let _g = lock(&self.inner);
        self.cv.notify_all();
        self.mu.notify_all();
    }

    fn snapshot(&self) -> Vec<TLCState> {
        lock(&self.inner).q.iter().cloned().collect()
    }
}

// ------------------------------------------------------------ TLCTrace

/// `tlc2.tool.TLCTrace`: one record (predecessor location, fingerprint) per
/// distinct state; a state's `uid` is its record's location in Java's
/// `<spec>.st` file (`LongNat` predecessor, `long` fingerprint; 1 marks an
/// initial state).
#[derive(Default)]
pub struct Trace {
    recs: Vec<(u64, u64)>,
    offsets: Vec<u64>,
    len: u64,
    last_ptr: u64,
    previous_level: u32,
    /// Records already written to the `.st` file.
    written: usize,
}

impl Trace {
    fn new() -> Trace {
        Trace {
            last_ptr: 1,
            ..Default::default()
        }
    }

    /// `writeState(predecessorLoc, fp)`.
    fn write_state(&mut self, pred: u64, fp: u64) -> u64 {
        let loc = self.len;
        self.last_ptr = loc;
        self.recs.push((pred, fp));
        self.offsets.push(loc);
        self.len += crate::checkpoint::long_nat_len(pred as i64) + 8;
        loc
    }

    fn rec(&self, loc: u64) -> Option<(u64, u64)> {
        self.offsets.binary_search(&loc).ok().map(|i| self.recs[i])
    }

    /// `getLevel(startLoc)`.
    fn get_level(&self, start: u64) -> u32 {
        let mut level = 0;
        let mut loc = start;
        while loc != 1 {
            level += 1;
            match self.rec(loc) {
                Some((p, _)) => loc = p,
                None => break,
            }
        }
        level
    }

    /// `getLevelForReporting()` (monotonic).
    fn level_for_reporting(&mut self) -> u32 {
        let l = self.get_level(self.last_ptr);
        if l > self.previous_level {
            self.previous_level = l;
        }
        self.previous_level
    }

    /// The fingerprints of the path to `loc` (included), initial state first.
    fn path(&self, loc: u64) -> Vec<u64> {
        let mut fps = vec![];
        let mut l = loc;
        while l != 1 {
            match self.rec(l) {
                Some((p, fp)) => {
                    fps.push(fp);
                    l = p;
                }
                None => break,
            }
        }
        fps.reverse();
        fps
    }

    fn file(dir: &Path, root: &str) -> std::path::PathBuf {
        dir.join(format!("{}.st", root))
    }

    /// `beginChkpt()`: append the new records to `<root>.st`, write
    /// `<root>.st.tmp` (file position, last pointer).
    fn begin_chkpt(&mut self, dir: &Path, root: &str) -> io::Result<()> {
        use std::io::Write;
        let mut out = crate::checkpoint::DataOut::default();
        for &(p, fp) in &self.recs[self.written..] {
            out.write_long_nat(p as i64);
            out.write_long(fp as i64);
        }
        let mut f = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(Self::file(dir, root))?;
        f.write_all(&out.buf)?;
        self.written = self.recs.len();
        let mut t = crate::checkpoint::DataOut::default();
        t.write_long(self.len as i64);
        t.write_long(self.last_ptr as i64);
        std::fs::write(dir.join(format!("{}.st.tmp", root)), t.buf)
    }

    fn commit_chkpt(&self, dir: &Path, root: &str) -> io::Result<()> {
        let old = dir.join(format!("{}.st.chkpt", root));
        let new = dir.join(format!("{}.st.tmp", root));
        if (old.exists() && std::fs::remove_file(&old).is_err())
            || std::fs::rename(&new, &old).is_err()
        {
            return Err(io::Error::other(format!(
                "Trace.commitChkpt: cannot delete {}",
                old.display()
            )));
        }
        Ok(())
    }

    /// `recover()`: the records up to the checkpoint's file position.
    fn recover(&mut self, dir: &Path, root: &str) -> io::Result<()> {
        let c = crate::checkpoint::read_file(&dir.join(format!("{}.st.chkpt", root)))?;
        let mut i = crate::checkpoint::DataIn::new(&c);
        let pos = i.read_long()? as u64;
        let last = i.read_long()? as u64;
        let b = crate::checkpoint::read_file(&Self::file(dir, root))?;
        let b = &b[..(pos as usize).min(b.len())];
        let mut d = crate::checkpoint::DataIn::new(b);
        while !d.at_eof() {
            let p = d.read_long_nat()? as u64;
            let fp = d.read_long()? as u64;
            self.write_state(p, fp);
        }
        self.last_ptr = last;
        self.written = self.recs.len();
        Ok(())
    }
}

// ------------------------------------------------------------ the server

struct Status {
    done: bool,
    err_state: Option<TLCState>,
    keep_call_stack: bool,
}

/// `TLCServer` (with `DistributedFPSetTLCServer` when `expected_fpsets > 0`).
pub struct Server {
    app: Arc<App>,
    meta: Mutex<crate::checkpoint::MetaDir>,
    /// `TLCServer.filename`: the last component of the metadata directory.
    filename: String,
    pub queue: StateQueue,
    trace: Mutex<Trace>,
    fpm: Arc<dyn FpSetManager>,
    expected_fpsets: usize,
    fpsets_registered: Mutex<usize>,
    fpsets_cv: Condvar,
    status: Mutex<Status>,
    status_cv: Condvar,
    threads: Mutex<Vec<Arc<ServerThread>>>,
    thread_count: AtomicUsize,
    worker_states_generated: AtomicI64,
    selector: BlockSelector,
    /// `TLCGlobals.getNumWorkers()`.
    num_workers: Arc<AtomicUsize>,
    /// `SERVER_WORKER_NAME` is bound: workers may register.
    workers_bound: AtomicBool,
    /// The thread context of the server's main thread (output, recorders).
    ctx: mp::ThreadCtx,
    stop_listener: AtomicBool,
    queue_pools: Mutex<crate::checkpoint::QueuePools>,
    /// The workers were exited: the server takes no more workers (Java
    /// unbinds its names a moment later).
    closing: AtomicBool,
}

/// `TLCServer.main`.
pub fn main(args: &[String]) -> i32 {
    mp::print_message(
        ec::TLC_VERSION,
        &[format!("TLC Server {}", crate::driver::VERSION)],
    );
    // TLCGlobals.setNumWorkers(0)
    let Some(AppArgs { opts, fpbits }) = crate::distributed::app::create(args) else {
        return app_is_null();
    };
    crate::checkpoint::set_duration(
        opts.checkpoint
            .unwrap_or_else(crate::checkpoint::default_duration),
    );
    if let Some(d) = &opts.recover {
        // "We must recover the intern table as early as possible".
        if let Err(e) = crate::checkpoint::intern_recover(Path::new(d)) {
            crate::checker::report_io_error(&e);
            return server_is_null();
        }
    }
    let app = match App::build(opts) {
        Ok(a) => Arc::new(a),
        Err(_) => return server_is_null(),
    };
    let expected = prop_int(&format!("{}.expectedFPSetCount", SERVER), 0).max(0) as usize;
    let server = Server::new(app, fpbits, expected);
    let code = server.model_check();
    crate::modules::DISTRIBUTED.store(false, Ordering::Relaxed);
    code
}

/// `TLCApp.create` returned null: Java's `main` fails with a
/// NullPointerException (and again in its `finally` block).
fn app_is_null() -> i32 {
    mp::print_error(
        ec::GENERAL,
        &[mp::ec_general_msg(
            "",
            "java.lang.NullPointerException",
            Some("Cannot invoke \"tlc2.tool.distributed.TLCApp.getFileName()\" because \"app\" is null"),
        )],
    );
    server_is_null()
}

fn server_is_null() -> i32 {
    mp::flush();
    eprintln!("Exception in thread \"main\" java.lang.NullPointerException: Cannot read field \"es\" because \"server\" is null");
    eprintln!("\tat tlc2.tool.distributed.TLCServer.main(TLCServer.java:746)");
    1
}

/// TLCGet/TLCSet are not supported by distributed TLC: an `EvalException`
/// (`TLC_MODULE_TLCGET_UNDEFINED`) or the `TLCRuntimeException` of an
/// `@Evaluation` override.
fn tlcget_unsupported(e: &AppError) -> bool {
    match e {
        AppError::Eval(e) => {
            (e.eval_exception && e.code == Some(ec::TLC_MODULE_TLCGET_UNDEFINED) && {
                let m = crate::checker::error_text(e);
                m.contains("TLCSet") || m.contains("TLCGet")
            }) || (!e.eval_exception && e.code == Some(ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE))
        }
        AppError::Violation(_) => false,
    }
}

impl Server {
    fn new(app: Arc<App>, fpbits: u32, expected_fpsets: usize) -> Arc<Server> {
        let opts = &app.opts;
        let meta = match &opts.recover {
            Some(d) => crate::checkpoint::MetaDir::recovered(d.clone()),
            None => {
                let spec_dir = if opts.spec.is_absolute() {
                    crate::driver::spec_dir(&opts.spec)
                } else {
                    std::path::PathBuf::new()
                };
                crate::checkpoint::MetaDir::new(crate::checkpoint::meta_dir_name(
                    std::time::SystemTime::now(),
                    &spec_dir,
                    opts.metadir.as_deref(),
                ))
            }
        };
        let filename = meta
            .dir()
            .file_name()
            .map(|f| f.to_string_lossy().to_string())
            .unwrap_or_default();
        let fpm: Arc<dyn FpSetManager> = if expected_fpsets > 0 {
            Arc::new(DynamicFpSetManager::new(expected_fpsets as i32).expect("positive"))
        } else {
            Arc::new(NonDistributedFpSetManager::new(Arc::new(MemFpSet::new(
                fpbits, None,
            ))))
        };
        let num_workers = Arc::new(AtomicUsize::new(0));
        Arc::new(Server {
            app,
            meta: Mutex::new(meta),
            filename,
            queue: StateQueue::new(num_workers.clone()),
            trace: Mutex::new(Trace::new()),
            fpm,
            expected_fpsets,
            fpsets_registered: Mutex::new(0),
            fpsets_cv: Condvar::new(),
            status: Mutex::new(Status {
                done: false,
                err_state: None,
                keep_call_stack: false,
            }),
            status_cv: Condvar::new(),
            threads: Mutex::new(vec![]),
            thread_count: AtomicUsize::new(0),
            worker_states_generated: AtomicI64::new(0),
            selector: BlockSelector::from_properties(),
            num_workers,
            workers_bound: AtomicBool::new(false),
            ctx: mp::ThreadCtx::current(),
            stop_listener: AtomicBool::new(false),
            queue_pools: Mutex::new(Default::default()),
            closing: AtomicBool::new(false),
        })
    }

    fn metadir_string(&self) -> String {
        lock(&self.meta).path.clone()
    }

    /// `setErrState(s, keep)`: true for the first caller only.
    fn set_err_state(&self, s: Option<TLCState>, keep: bool) -> bool {
        let mut st = lock(&self.status);
        if st.done {
            return false;
        }
        st.done = true;
        st.err_state = s;
        st.keep_call_stack = keep;
        true
    }

    fn set_done_and_notify(&self) {
        let mut st = lock(&self.status);
        st.done = true;
        self.status_cv.notify_all();
    }

    fn notify(&self) {
        let _st = lock(&self.status);
        self.status_cv.notify_all();
    }

    fn is_done(&self) -> bool {
        lock(&self.status).done
    }

    fn has_no_errors(&self) -> bool {
        lock(&self.status).err_state.is_none()
    }

    /// `getStatesGenerated()`.
    fn states_generated(&self) -> i64 {
        self.worker_states_generated.load(Ordering::SeqCst) + self.fpm.states_seen() as i64
    }

    /// `getNewStates()`: the queue and the states the workers process.
    fn new_states(&self) -> u64 {
        let mut n = self.queue.size();
        for t in lock(&self.threads).iter() {
            n += t.current_size.load(Ordering::SeqCst) as u64;
        }
        n
    }

    fn worker_count(&self) -> usize {
        lock(&self.threads).len()
    }

    /// `removeTLCServerThread(thread)`: reports a disconnected worker once.
    fn remove_thread(&self, t: &ServerThread) -> bool {
        let mut ts = lock(&self.threads);
        match ts.iter().position(|x| std::ptr::eq(&**x, t)) {
            Some(i) => {
                ts.remove(i);
                drop(ts);
                mp::print_message(
                    ec::TLC_DISTRIBUTED_WORKER_DEREGISTERED,
                    std::slice::from_ref(&t.uri),
                );
                true
            }
            None => false,
        }
    }

    /// `DoInitFunctor` over the initial states: `Err((e, error state))`.
    fn do_init(&self) -> Result<(), AppError> {
        let app = &self.app;
        let mut failure: Option<AppError> = None;
        let r = app.get_init_states(&mut |mut s: TLCState| {
            if failure.is_some() {
                return true;
            }
            let r: Result<(), AppError> = (|| {
                let in_model = app.is_in_model(&s)?;
                let mut seen = false;
                if in_model {
                    let fp = app.fingerprint(&s.vals)?;
                    seen = self.fpm.put(fp);
                    if !seen {
                        s.uid = lock(&self.trace).write_state(1, fp);
                        self.queue.s_enqueue(vec![s.clone()]);
                    }
                }
                if !in_model || !seen {
                    app.check_state(None, &s)?;
                }
                Ok(())
            })();
            if let Err(e) = r {
                if self.set_err_state(Some(s.clone()), true) {
                    failure = Some(e);
                }
            }
            true
        });
        if let Err(e) = r {
            return Err(AppError::Eval(e));
        }
        match failure {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    /// `checkpoint()`.
    fn checkpoint(&self) {
        if !self.queue.suspend_all() {
            return;
        }
        mp::print_message(
            ec::TLC_CHECKPOINT_START,
            &[format!(
                "-- Checkpointing of run {} compl",
                self.metadir_string()
            )],
        );
        let r: io::Result<()> = (|| {
            let dir = {
                let mut m = lock(&self.meta);
                m.ensure()?;
                m.dir()
            };
            let root = self.app.root.clone();
            // stateQueue.beginChkpt
            let states = self.queue.snapshot();
            let prev = *lock(&self.queue_pools);
            let pools = crate::checkpoint::queue_begin_chkpt(
                &dir,
                states.len() as i64,
                states
                    .iter()
                    .map(|s| (&s.vals[..], 0, s.uid as i64, s.level as i32)),
                states.len(),
                prev,
            )?;
            lock(&self.trace).begin_chkpt(&dir, &root)?;
            self.fpm.checkpoint(&self.filename)?;
            self.queue.resume_all();
            crate::checkpoint::intern_begin_chkpt(&dir)?;
            crate::checkpoint::queue_commit_chkpt(&dir, prev)?;
            *lock(&self.queue_pools) = pools;
            lock(&self.trace).commit_chkpt(&dir, &root)?;
            crate::checkpoint::intern_commit_chkpt(&dir)?;
            self.fpm.commit_chkpt()?;
            Ok(())
        })();
        self.queue.resume_all();
        match r {
            Ok(()) => mp::print_message(ec::TLC_CHECKPOINT_END, &["eted.".into()]),
            Err(e) => {
                crate::checker::report_io_error(&e);
            }
        }
    }

    /// `recover()`.
    fn recover(&self) -> io::Result<()> {
        let dir = lock(&self.meta).dir();
        let root = self.app.root.clone();
        let mut tr = lock(&self.trace);
        tr.recover(&dir, &root)?;
        let (_, states, pools) = crate::checkpoint::queue_recover(&dir, self.app.nvars())?;
        *lock(&self.queue_pools) = pools;
        self.queue.s_enqueue(
            states
                .into_iter()
                .map(|q| TLCState {
                    vals: VArc::new(q.values),
                    level: q.level as u32,
                    uid: q.uid as u64,
                })
                .collect(),
        );
        let mut fps = tr.recs.iter().map(|r| r.1);
        self.fpm.recover(&self.filename, &mut fps)
    }

    /// `close(cleanup)`.
    fn close(&self, cleanup: bool) {
        self.fpm.close(cleanup);
        // The non-distributed set (DiskFPSet.exit) deletes the metadata
        // directory itself, and the process exits before TLCServer checks
        // vetoCleanup.
        let veto = self.expected_fpsets > 0 && prop_bool(&format!("{}.vetoCleanup", SERVER));
        if cleanup && !veto {
            lock(&self.meta).cleanup(true);
        }
    }

    /// `printSummary(level, generated, left, distinct, success)`.
    fn print_summary(level: u32, generated: i64, left: u64, distinct: u64, success: bool) {
        if mp::is_tool() {
            mp::print_message(
                ec::TLC_PROGRESS_STATS,
                &[
                    level.to_string(),
                    mp::format(generated),
                    mp::format(distinct as i64),
                    mp::format(left as i64),
                    "0".into(),
                    "0".into(),
                ],
            );
        }
        mp::print_message(
            ec::TLC_STATS,
            &[
                generated.to_string(),
                distinct.to_string(),
                left.to_string(),
            ],
        );
        if success {
            mp::print_message(ec::TLC_SEARCH_DEPTH, &[level.to_string()]);
        }
    }

    /// `TLCServer.modelCheck()`; returns the process's exit status.
    pub fn model_check(self: &Arc<Server>) -> i32 {
        let start = std::time::Instant::now();
        let finished = |start: std::time::Instant| {
            mp::print_message(
                ec::TLC_FINISHED,
                &[crate::driver::format_duration(
                    start.elapsed().as_millis() as i64
                )],
            );
        };
        let mut recovered = false;
        if self.app.opts.recover.is_some() {
            mp::print_message(ec::TLC_CHECKPOINT_RECOVER_START, &[self.metadir_string()]);
            if let Err(e) = self.recover() {
                crate::checker::report_io_error(&e);
                self.close(false);
                return 0;
            }
            mp::print_message(
                ec::TLC_CHECKPOINT_RECOVER_END,
                &[self.fpm.size().to_string(), self.queue.size().to_string()],
            );
            recovered = true;
        }
        // LocateRegistry.createRegistry(Port)
        let listener = match TcpListener::bind((
            crate::distributed::bind_addr().as_str(),
            crate::distributed::port(),
        )) {
            Ok(l) => l,
            Err(e) => {
                mp::print_error(
                    ec::GENERAL,
                    &[mp::ec_general_msg(
                        "",
                        "java.rmi.server.ExportException",
                        Some(&format!(
                            "Port already in use: {}; nested exception is: \n\tjava.net.BindException: {}",
                            crate::distributed::port(),
                            e
                        )),
                    )],
                );
                self.close(false);
                return 0;
            }
        };
        let local = listener.local_addr().ok();
        if let Some(a) = local {
            crate::distributed::BOUND_PORT.store(a.port(), Ordering::SeqCst);
        }
        let acceptor = {
            let me = self.clone();
            std::thread::Builder::new()
                .name("RMI TCP Accept".into())
                .spawn(move || me.accept_loop(listener))
                .ok()
        };
        let stop_listener = |me: &Arc<Server>| {
            me.stop_listener.store(true, Ordering::SeqCst);
            if let Some(a) = local {
                let host = if a.ip().is_unspecified() {
                    "127.0.0.1".to_string()
                } else {
                    a.ip().to_string()
                };
                let _ = TcpStream::connect((host.as_str(), a.port()));
            }
        };
        // DistributedFPSetTLCServer.waitForFPSetManager
        if self.expected_fpsets > 0 {
            mp::print_message(
                ec::TLC_DISTRIBUTED_SERVER_FPSET_WAITING,
                &[self.expected_fpsets.to_string()],
            );
            let mut n = lock(&self.fpsets_registered);
            while *n < self.expected_fpsets {
                n = self.fpsets_cv.wait(n).unwrap_or_else(|e| e.into_inner());
            }
        }
        if !recovered {
            mp::print_message(ec::TLC_COMPUTING_INIT, &[]);
            match self.do_init() {
                Ok(()) => mp::print_message(
                    ec::TLC_INIT_GENERATED1,
                    &[self.queue.size().to_string(), "(s)".into()],
                ),
                Err(e) => {
                    lock(&self.status).done = true;
                    if tlcget_unsupported(&e) {
                        mp::print_error(
                            ec::TLC_FEATURE_UNSUPPORTED,
                            &[
                                "TLCSet & TLCGet operators not supported by distributed TLC."
                                    .into(),
                            ],
                        );
                    } else {
                        let msg = e.message();
                        let err_state = lock(&self.status).err_state.clone();
                        match err_state {
                            Some(s) => mp::print_error(
                                ec::TLC_INITIAL_STATE,
                                &[msg, self.app.state_string(&s.vals)],
                            ),
                            None => mp::print_error(ec::GENERAL, &[msg]),
                        };
                        // Redo the work on the error state, recording the call stack.
                        crate::eval::callstack::start();
                        let failed = self.do_init().is_err();
                        let stack = crate::eval::callstack::take(&self.app.model.spec);
                        if failed {
                            mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
                        }
                    }
                }
            }
        }
        if self.is_done() {
            Self::print_summary(1, 0, self.queue.size(), self.fpm.size(), false);
            finished(start);
            self.close(false);
            stop_listener(self);
            return 0;
        }
        // rebind(SERVER_WORKER_NAME): workers may now register.
        self.workers_bound.store(true, Ordering::SeqCst);
        mp::print_message(ec::TLC_DISTRIBUTED_SERVER_RUNNING, &[hostname()]);
        let report = prop_int(&format!("{}.report", SERVER), 60_000).max(1) as u64;
        let (mut old_gen, mut old_fps) = (0i64, 0u64);
        self.wait_status(report);
        loop {
            if crate::checkpoint::do_checkpoint() {
                self.checkpoint();
            }
            if !self.is_done() {
                let gen = self.states_generated();
                let fps = self.fpm.size();
                let factor = report as f64 / 60000.0;
                let spm = ((gen - old_gen) as f64 / factor) as i64;
                let dspm = ((fps as i64 - old_fps as i64) as f64 / factor) as i64;
                let level = lock(&self.trace).level_for_reporting();
                mp::print_message(
                    ec::TLC_PROGRESS_STATS,
                    &[
                        level.to_string(),
                        mp::format(gen),
                        mp::format(fps as i64),
                        mp::format(self.new_states() as i64),
                        mp::format(spm),
                        mp::format(dspm),
                    ],
                );
                self.wait_status(report);
                old_fps = fps;
                old_gen = gen;
            }
            if self.is_done() {
                break;
            }
        }
        // Wait for all server threads to die; print the workers' statistics
        // and exit the workers.
        loop {
            let t = {
                let ts = lock(&self.threads);
                let t = ts.first().cloned();
                if t.is_none() {
                    self.closing.store(true, Ordering::SeqCst);
                }
                t
            };
            let Some(t) = t else { break };
            if let Some(h) = lock(&t.handle).take() {
                let _ = h.join();
            }
            let ratio = *lock(&t.cache_ratio);
            mp::print_message(
                ec::TLC_DISTRIBUTED_WORKER_STATS,
                &[
                    t.uri.clone(),
                    t.sent.load(Ordering::SeqCst).to_string(),
                    t.received.load(Ordering::SeqCst).to_string(),
                    if ratio < 0.0 {
                        "n/a".into()
                    } else {
                        crate::distributed::format_2f_grouped(ratio)
                    },
                ],
            );
            if lock(&t.worker).exit().is_err() {
                let _ = mp::print_warning(
                    ec::GENERAL,
                    &["Ignoring attempt to exit dead worker".into()],
                );
            }
            let mut ts = lock(&self.threads);
            if let Some(i) = ts.iter().position(|x| Arc::ptr_eq(x, &t)) {
                ts.remove(i);
            }
        }
        let distinct = self.fpm.size();
        let generated = self.states_generated();
        let left = self.new_states();
        let level = lock(&self.trace).level_for_reporting();
        let success = self.has_no_errors();
        if success {
            let actual = self.fpm.check_fps();
            let seen = self.fpm.states_seen();
            report_success(distinct, actual, seen);
        }
        Self::print_summary(level, generated, left, distinct, success);
        finished(start);
        mp::flush();
        self.close(success);
        stop_listener(self);
        if let Some(h) = acceptor {
            let _ = h.join();
        }
        0
    }

    fn wait_status(&self, ms: u64) {
        let st = lock(&self.status);
        if st.done {
            return;
        }
        let _ = self
            .status_cv
            .wait_timeout(st, Duration::from_millis(ms))
            .unwrap_or_else(|e| e.into_inner());
    }

    // -------------------------------------------------------- connections

    fn accept_loop(self: Arc<Server>, listener: TcpListener) {
        for s in listener.incoming() {
            if self.stop_listener.load(Ordering::SeqCst) {
                return;
            }
            let Ok(s) = s else { continue };
            let me = self.clone();
            let _ = std::thread::Builder::new()
                .name("RMI TCP Connection".into())
                .spawn(move || {
                    me.ctx.install();
                    if let Ok(c) = Conn::new(s) {
                        me.handle(c);
                    }
                });
        }
    }

    fn handle(self: Arc<Server>, mut c: Conn) {
        let Ok((role, data)) = c.accept_hello() else {
            return;
        };
        match role {
            wire::ROLE_CONTROL | wire::ROLE_WORKER if self.closing.load(Ordering::SeqCst) => {
                let _ = c.hello_reply(wire::HELLO_ERROR, "TLCServer has finished");
            }
            wire::ROLE_CONTROL => {
                if !self.workers_bound.load(Ordering::SeqCst) {
                    let _ = c.hello_reply(wire::HELLO_NOT_BOUND, "");
                    return;
                }
                if c.hello_reply(wire::HELLO_OK, "").is_ok() {
                    self.serve_control(c);
                }
            }
            wire::ROLE_WORKER => {
                let uri = In::new(&data).str().unwrap_or_default();
                if c.hello_reply(wire::HELLO_OK, "").is_ok() {
                    self.register_worker(c, uri);
                }
            }
            wire::ROLE_FPSET => {
                // The workers' stubs of the non-distributed fingerprint set.
                if self.expected_fpsets > 0 {
                    let _ = c.hello_reply(wire::HELLO_ERROR, "no fingerprint set on the server");
                    return;
                }
                if c.hello_reply(wire::HELLO_OK, "").is_ok() {
                    let set = self.local_fpset();
                    let _ = crate::distributed::fp::serve_fpset(c, &*set);
                }
            }
            wire::ROLE_FPSET_REGISTER => {
                if c.hello_reply(wire::HELLO_OK, "").is_err() {
                    return;
                }
                let Ok(req) = c.recv() else { return };
                let mut i = In::new(&req);
                let (Ok(host), Ok(addr)) = (i.str(), i.str()) else {
                    return;
                };
                let r = self.register_fpset(&host, &addr);
                let _ = c.reply(r.map(|_| Out::default()));
            }
            _ => {
                let _ = c.hello_reply(wire::HELLO_ERROR, "unknown role");
            }
        }
    }

    fn local_fpset(&self) -> Arc<dyn crate::distributed::fp::FpSetRmi> {
        struct Fwd(Arc<dyn FpSetManager>);
        // The non-distributed manager forwards to its set; serve its
        // operations through the manager (put/contains/blocks).
        impl crate::distributed::fp::FpSetRmi for Fwd {
            fn put(&self, fp: u64) -> io::Result<bool> {
                Ok(self.0.put(fp))
            }
            fn contains(&self, fp: u64) -> io::Result<bool> {
                Ok(self.0.contains(fp))
            }
            fn put_block(&self, fps: &[u64]) -> io::Result<crate::distributed::fp::BitVector> {
                Ok(self.0.put_block(&[fps.to_vec()]).remove(0))
            }
            fn contains_block(&self, fps: &[u64]) -> io::Result<crate::distributed::fp::BitVector> {
                Ok(self.0.contains_block(&[fps.to_vec()]).remove(0))
            }
            fn size(&self) -> io::Result<u64> {
                Ok(self.0.size())
            }
            fn states_seen(&self) -> io::Result<u64> {
                Ok(self.0.states_seen())
            }
            fn check_fps(&self) -> io::Result<i64> {
                Ok(self.0.check_fps())
            }
            fn check_invariant(&self) -> io::Result<bool> {
                Ok(self.0.check_invariant())
            }
            fn begin_chkpt(&self, _f: Option<&str>) -> io::Result<()> {
                Ok(())
            }
            fn commit_chkpt(&self, _f: Option<&str>) -> io::Result<()> {
                Ok(())
            }
            fn recover(&self, _f: &str) -> io::Result<()> {
                Ok(())
            }
            fn exit(&self, _cleanup: bool) -> io::Result<()> {
                Ok(())
            }
            fn name(&self) -> String {
                "TLCServer FPSet".into()
            }
        }
        Arc::new(Fwd(self.fpm.clone()))
    }

    /// `TLCServerRMI` / `InternRMI` calls of a worker process.
    fn serve_control(&self, mut c: Conn) {
        loop {
            let Ok(req) = c.recv() else { return };
            let mut i = In::new(&req);
            let Ok(tag) = i.u8() else { return };
            let mut o = Out::default();
            let r: Result<Out, String> = match tag {
                wire::C_IRRED_POLY => {
                    o.i32(self.app.opts.fp_index as i32);
                    Ok(o)
                }
                wire::C_SPEC => {
                    let cfg = self
                        .app
                        .opts
                        .config
                        .as_ref()
                        .and_then(|c| c.file_name())
                        .map(|f| f.to_string_lossy().to_string())
                        .unwrap_or_default();
                    o.str(&self.app.root)
                        .str(&cfg)
                        .bool(self.app.check_deadlock());
                    Ok(o)
                }
                wire::C_FILES => {
                    o.i32(self.app.files.len() as i32);
                    let mut err = None;
                    for (n, p) in &self.app.files {
                        match std::fs::read(p) {
                            Ok(b) => {
                                o.str(n).bytes(&b);
                            }
                            Err(e) => {
                                err = Some(format!(
                                    "Exception occured on reading file {}: {}",
                                    p.display(),
                                    e
                                ));
                                break;
                            }
                        }
                    }
                    match err {
                        Some(e) => Err(e),
                        None => Ok(o),
                    }
                }
                wire::C_INTERN => match i.str() {
                    Ok(s) => {
                        o.i32(crate::value::intern(&s).tok() as i32);
                        Ok(o)
                    }
                    Err(e) => Err(e.to_string()),
                },
                wire::C_FPSET_MANAGER => {
                    // DistributedFPSetTLCServer.getFPSetManager: once all
                    // fingerprint sets registered.
                    let mut n = lock(&self.fpsets_registered);
                    while *n < self.expected_fpsets {
                        n = self.fpsets_cv.wait(n).unwrap_or_else(|e| e.into_inner());
                    }
                    drop(n);
                    Ok(self.fpm.describe())
                }
                wire::C_IS_DONE => {
                    o.bool(self.is_done());
                    Ok(o)
                }
                t => Err(format!("unknown request {}", t)),
            };
            if c.reply(r).is_err() {
                return;
            }
        }
    }

    /// `registerFPSet(fpSet, hostname)`.
    fn register_fpset(&self, host: &str, addr: &str) -> Result<(), String> {
        if self.expected_fpsets == 0 {
            return Err("Not applicable for non-distributed TLCServer".into());
        }
        let mut n = lock(&self.fpsets_registered);
        self.fpm.register(Arc::new(RemoteFpSet::new(addr)), host)?;
        *n += 1;
        self.fpsets_cv.notify_all();
        mp::print_message(
            ec::TLC_DISTRIBUTED_SERVER_FPSET_REGISTERED,
            &[n.to_string(), self.expected_fpsets.to_string()],
        );
        Ok(())
    }

    /// `registerWorker(worker)`.
    fn register_worker(self: &Arc<Server>, c: Conn, uri: String) {
        let _g = lock(&self.fpsets_registered); // synchronized
        self.queue.resume_all_stuck();
        let id = self.thread_count.fetch_add(1, Ordering::SeqCst);
        let t = Arc::new(ServerThread {
            id,
            uri: uri.clone(),
            worker: Mutex::new(SmartProxy::new(Box::new(RemoteWorker::new(
                c,
                uri.clone(),
                self.app.nvars(),
            )))),
            current_size: AtomicUsize::new(0),
            in_flight: Mutex::new(vec![]),
            sent: AtomicI64::new(0),
            received: AtomicI64::new(0),
            cache_ratio: Mutex::new(-1.0),
            cleanup_globals: AtomicBool::new(true),
            last_invocation: AtomicI64::new(0),
            cancel: Arc::new((Mutex::new(false), Condvar::new())),
            handle: Mutex::new(None),
        });
        {
            let mut ts = lock(&self.threads);
            if self.closing.load(Ordering::SeqCst) {
                // Too late: the worker's connection is closed.
                return;
            }
            ts.push(t.clone());
        }
        let name = format!(
            "{}{:03}-[{}]",
            crate::distributed::THREAD_NAME_PREFIX,
            id,
            uri
        );
        {
            let me = self.clone();
            let t2 = t.clone();
            let h = std::thread::Builder::new()
                .name(name)
                .stack_size(crate::distributed::EVAL_STACK)
                .spawn(move || {
                    me.ctx.install();
                    t2.run(&me);
                })
                .ok();
            *lock(&t.handle) = h;
        }
        {
            let me = self.clone();
            let t2 = t.clone();
            let _ = std::thread::Builder::new()
                .name(format!("TLCWorker KeepAlive Timer [{}]", uri))
                .spawn(move || {
                    me.ctx.install();
                    t2.keep_alive(&me);
                });
        }
        mp::print_message(ec::TLC_DISTRIBUTED_WORKER_REGISTERED, &[uri]);
    }
}

/// `ModelChecker.reportSuccess(numOfDistinctStates, actualDistance,
/// numOfGenStates)`.
fn report_success(distinct: u64, actual: i64, generated: u64) {
    if distinct == generated && generated == 0 {
        mp::print_message(ec::TLC_SUCCESS, &["val = 0.0".into(), "val = 0.0".into()]);
        return;
    }
    let (n, g) = (distinct as f64, generated as f64);
    let optimistic = n * ((g - n) / 2f64.powi(64));
    // BigDecimal 1 / actualDistance with two significant digits.
    let actual = round_sig2(1.0 / actual as f64);
    mp::print_message(
        ec::TLC_SUCCESS,
        &[
            format!(
                "val = {}",
                crate::checker::probability_to_string(optimistic, 2)
            ),
            format!("val = {}", crate::checker::probability_to_string(actual, 2)),
        ],
    );
}

fn round_sig2(x: f64) -> f64 {
    if x == 0.0 || !x.is_finite() {
        return x;
    }
    let d = x.abs().log10().floor() as i32 + 1;
    let p = 10f64.powi(2 - d);
    (x * p).round() / p
}

// ------------------------------------------------------------ TLCServerThread

/// `TLCServerThread`: serves one worker.
pub struct ServerThread {
    id: usize,
    uri: String,
    worker: Mutex<SmartProxy>,
    /// `getCurrentSize()`.
    current_size: AtomicUsize,
    /// The states sent to the worker and not yet processed.
    in_flight: Mutex<Vec<TLCState>>,
    sent: AtomicI64,
    received: AtomicI64,
    cache_ratio: Mutex<f64>,
    cleanup_globals: AtomicBool,
    last_invocation: AtomicI64,
    cancel: Arc<(Mutex<bool>, Condvar)>,
    handle: Mutex<Option<std::thread::JoinHandle<()>>>,
}

impl ServerThread {
    fn cancel_timer(&self) {
        *lock(&self.cancel.0) = true;
        self.cancel.1.notify_all();
    }

    /// `run()`.
    fn run(&self, server: &Arc<Server>) {
        let _ = self.id;
        server.num_workers.fetch_add(1, Ordering::SeqCst);
        let q = &server.queue;
        let r: Result<(), (Option<TLCState>, Option<PState>, String)> = 'start: loop {
            let overhead = lock(&self.worker).network_overhead();
            let Some(states) = server
                .selector
                .get_blocks(q, server.worker_count(), overhead)
            else {
                server.set_done_and_notify();
                q.finish_all();
                break 'start Ok(());
            };
            if states.is_empty() {
                continue;
            }
            self.current_size.store(states.len(), Ordering::SeqCst);
            *lock(&self.in_flight) = states.clone();
            self.sent.fetch_add(states.len() as i64, Ordering::SeqCst);
            let r = lock(&self.worker).get_next_states(&states);
            let res = {
                match r {
                    Ok(res) => {
                        self.received.fetch_add(
                            res.next_states.first().map_or(0, |v| v.len()) as i64,
                            Ordering::SeqCst,
                        );
                        self.last_invocation.store(now_millis(), Ordering::SeqCst);
                        server
                            .worker_states_generated
                            .fetch_add(res.states_computed_delta(), Ordering::SeqCst);
                        res
                    }
                    Err(CallError::Remote { recoverable, .. }) => {
                        if recoverable && states.len() > 1 {
                            mp::print_message(
                                ec::TLC_DISTRIBUTED_EXCEED_BLOCKSIZE,
                                &[(states.len() / 2).to_string()],
                            );
                            lock(&self.in_flight).clear();
                            q.s_enqueue(states.clone());
                            server.selector.set_max_tx_size((states.len() / 2) as i64);
                            continue 'start;
                        }
                        mp::print_message(
                            ec::TLC_DISTRIBUTED_WORKER_LOST,
                            std::slice::from_ref(&self.uri),
                        );
                        self.handle_lost(server);
                        break 'start Ok(());
                    }
                    Err(CallError::Worker(we)) => {
                        break 'start Err((we.state1, we.state2, we.msg));
                    }
                }
            };
            // Add the fingerprints to the fingerprint set (atomically with
            // respect to a worker crash) and the new states to the queue.
            let visited = server.fpm.put_block_concurrent(&res.next_fps);
            let mut new = vec![];
            {
                let mut tr = lock(&server.trace);
                for (i, bv) in visited.iter().enumerate() {
                    for idx in bv.iter() {
                        let mut s = res.next_states[i][idx].clone();
                        let fp = res.next_fps[i][idx];
                        s.uid = tr.write_state(s.uid, fp);
                        new.push(s);
                    }
                }
            }
            lock(&self.in_flight).clear();
            q.s_enqueue(new);
        };
        if let Err((s1, s2, msg)) = r {
            if server.set_err_state(s1.clone(), true) {
                match &s1 {
                    Some(s1) => {
                        let fps = lock(&server.trace).path(s1.uid);
                        if let Err(e) = server.app.print_trace(&fps, s2.as_ref()) {
                            print_general(&e);
                        }
                    }
                    None => {
                        mp::print_error(ec::GENERAL, &[msg]);
                    }
                }
                q.finish_all();
                server.notify();
            }
        }
        // finally
        match lock(&self.worker).cache_rate_ratio() {
            Ok(r) => *lock(&self.cache_ratio) = r,
            Err(_) => {
                let _ = mp::print_warning(
                    ec::GENERAL,
                    &["Failed to read remote worker cache statistic (Expect to see a negative chache hit rate. Does not invalidate model checking results)".into()],
                );
            }
        }
        self.cancel_timer();
        self.current_size.store(0, Ordering::SeqCst);
    }

    /// `handleRemoteWorkerLost(stateQueue)`.
    fn handle_lost(&self, server: &Server) {
        self.cancel_timer();
        if self.cleanup_globals.swap(false, Ordering::SeqCst) {
            server.remove_thread(self);
            let states = std::mem::take(&mut *lock(&self.in_flight));
            server.queue.s_enqueue(states);
            self.current_size.store(0, Ordering::SeqCst);
            server.queue.notify_all();
            server.num_workers.fetch_sub(1, Ordering::SeqCst);
            server.queue.notify_all();
        }
    }

    /// The `TLCTimerTask` of the thread: every 60s (first after 10s), check
    /// a worker that was not invoked within the last minute.
    fn keep_alive(&self, server: &Server) {
        let (m, cv) = &*self.cancel;
        let mut wait = 10_000;
        loop {
            let g = lock(m);
            let (g, _) = cv
                .wait_timeout(g, Duration::from_millis(wait))
                .unwrap_or_else(|e| e.into_inner());
            if *g {
                return;
            }
            drop(g);
            wait = 60_000;
            let last = self.last_invocation.load(Ordering::SeqCst);
            if last == 0 || now_millis() - last > 60_000 {
                // A busy connection (a call in progress) means alive.
                let alive = match self.worker.try_lock() {
                    Ok(mut w) => w.is_alive(),
                    Err(_) => Ok(true),
                };
                if !matches!(alive, Ok(true)) {
                    self.handle_lost(server);
                }
            }
        }
    }
}

fn print_general(e: &EvalError) {
    crate::checker::report_failure(e);
}

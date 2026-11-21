//! Port of the TLC debugger (`tlc2.debug.*`) and of the evaluation hooks of
//! `tlc2.tool.impl.DebugTool`.
//!
//! `-debugger [nosuspend][,port=N][,nohalt]` creates a [`Debugger`]
//! (`TLCDebugger`/`AttachingDebugger`) that listens for one Debug Adapter
//! Protocol client at a time (`dap.rs`). While TLC evaluates, the hooks
//! below push and pop stack frames on the debugger's stack (like
//! `DebugTool`) on the thread of the first worker; the debugger halts the
//! worker there (step, breakpoints, exceptions, violations) until the
//! client resumes it.
//!
//! Requests of a client are handled on the client's thread while TLC runs
//! (Java: `synchronized` methods of `TLCDebugger`), and handed to the halted
//! TLC thread while TLC is halted, so that frames are evaluated in TLC's
//! own thread (thread-local evaluation state, the trace of the current
//! state).
//!
//! Gating: without `-debugger`, [`crate::eval::HOOKS`] is 0 and the
//! evaluator pays a single relaxed load and branch per evaluation.

pub mod dap;
pub mod expr;
pub mod frame;
pub mod var;

use crate::varc::VArc;
use crate::compile::Spec;
use crate::eval::{Ctx, Env, StateView};
use crate::ir::{IrKind, IrRef};
use crate::json::Json;
use crate::value::*;
use frame::*;
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use var::DebugVar;

pub use frame::{Frame, FrameKind, Snap};

// ------------------------------------------------------------------ random

/// `java.util.Random` for frame ids and variable references.
pub struct Rnd(crate::jrandom::JavaRandom);

impl Rnd {
    pub fn new() -> Rnd {
        let seed = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos() as i64)
            .unwrap_or(42);
        Rnd(crate::jrandom::JavaRandom::new(seed))
    }
    /// `rnd.nextInt(Integer.MAX_VALUE - 1) + 1`.
    pub fn next_ref(&mut self) -> i32 {
        self.0.next_int_bound(i32::MAX - 1) + 1
    }
}

impl Default for Rnd {
    fn default() -> Self {
        Rnd::new()
    }
}

// ------------------------------------------------------------------ types

/// `IDebugTarget.Step`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    In,
    Out,
    Over,
    Continue,
    Reset,
    ResetStart,
}

/// `IDebugTarget.Granularity`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Granularity {
    State,
    Formula,
}

/// `DebugTool.EvalMode`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Const,
    State,
    Action,
    Debugger,
}

/// `-debugger` options.
#[derive(Clone, Debug)]
pub struct Options {
    pub port: u32,
    pub suspend: bool,
    pub halt: bool,
}

/// `IDebugProtocolClient` (the events TLC sends).
pub trait Client: Send + Sync {
    fn event(&self, event: &str, body: Option<Json>);
}

/// `TLCSourceBreakpoint`.
#[derive(Clone, Debug)]
pub struct Breakpoint {
    pub line: i64,
    pub column: Option<i64>,
    pub hits: i64,
    pub hit_condition: Option<String>,
    pub condition: Option<String>,
    /// `Location.nullLoc` (exception-filter breakpoints): matches anything.
    pub null_loc: bool,
    pub cond_expr: Option<Arc<expr::DebugExpr>>,
    pub cond_error: Option<String>,
}

impl Breakpoint {
    /// `getColumnAsInt()`.
    fn column_as_int(&self) -> i64 {
        self.column.unwrap_or(-1)
    }
    /// `matchesLocation(loc)`.
    pub fn matches_location(&self, n: &Node) -> bool {
        if self.null_loc {
            return true;
        }
        self.line == n.span.line as i64 && self.column_as_int() <= n.span.col as i64
    }
}

/// A source breakpoint as sent by the client.
#[derive(Clone, Debug, Default)]
pub struct SourceBreakpoint {
    pub line: i64,
    pub column: Option<i64>,
    pub condition: Option<String>,
    pub hit_condition: Option<String>,
    pub log_message: Option<String>,
}

/// The response for one breakpoint of `setBreakpoints`.
#[derive(Clone, Debug)]
pub struct BreakpointResult {
    pub id: i64,
    pub verified: bool,
    pub message: Option<String>,
    pub line: i64,
    pub column: Option<i64>,
}

/// The result of `evaluate`.
#[derive(Clone, Debug, Default)]
pub struct EvalResult {
    pub result: Option<String>,
    pub type_: Option<String>,
    pub variables_reference: i32,
}

type Job = Box<dyn FnOnce(&Debugger, &mut Inner) + Send>;

/// The mutable state of `TLCDebugger` (guarded like its `synchronized`
/// methods).
pub struct Inner {
    /// The stack, bottom first (Java: a `LinkedList` with the top first).
    pub stack: Vec<Frame>,
    /// `TLCSyntheticStateStackFrame`s appended below the bottom of the stack
    /// while halted (the trace of the current state).
    pub synthetic: Vec<Frame>,
    source_frame: Option<u64>,
    /// The node of `sourceFrame` (which may have been popped already).
    source_node: Option<Node>,
    pub step: Step,
    pub granularity: Granularity,
    pub halt_exp: bool,
    pub halt_inv: bool,
    pub halt_spec: Option<Breakpoint>,
    pub halt_unsat: Option<Breakpoint>,
    /// `executionIsHalted`.
    pub halted: bool,
    /// Breakpoints per module (insertion ordered).
    pub breakpoints: Vec<(String, Vec<Breakpoint>)>,
    jobs: VecDeque<Job>,
    resume: bool,
    /// The TLC thread waits in `haltExecution` (and handles jobs).
    waiting: bool,
    next_uid: u64,
    pub rnd: Rnd,
}

/// What the debugger knows about the spec being checked.
#[derive(Clone)]
pub struct SpecInfo {
    pub spec: Arc<Spec>,
    /// `getInitStateSpec().firstElement().pred`.
    pub init: Option<Node>,
    /// `getNextStateSpec().pred`.
    pub next: Option<Node>,
    /// The location of the action of the initial states.
    pub init_action: Option<Node>,
    /// Absolute paths of the modules' files.
    pub paths: std::collections::HashMap<String, String>,
    /// `SpecProcessor.getConstantDefns()`: per module (its name, the value
    /// shown for it, and its (name, value) entries).
    pub constants: Vec<(String, String, Vec<(String, Value)>)>,
    /// The run's options (to compile debug expressions).
    pub opts: Option<crate::driver::Options>,
    pub simulate: bool,
    pub workers: usize,
}

/// `TLCDebugger` / `AttachingDebugger`.
pub struct Debugger {
    pub inner: Mutex<Inner>,
    cv: Condvar,
    client: Mutex<Option<Arc<dyn Client>>>,
    pub info: Mutex<Option<SpecInfo>>,
    /// Output printed before a client connected (`AttachingDebugger.buffer`).
    buffer: Mutex<String>,
    /// Is the TLC thread waiting in `haltExecution`?
    tlc_thread: Mutex<Option<std::thread::ThreadId>>,
    pub opts: Options,
    server: Mutex<Option<dap::Server>>,
    /// The spec's module names (shared by the frames' nodes).
    module_names: std::sync::RwLock<Vec<Arc<str>>>,
    /// Can the frames be looked at (a client is connected, or TLC may halt)?
    /// If not, frames do not copy the states they are evaluated in (an
    /// optimization: without a front-end nobody sees them).
    pub need_states: AtomicBool,
}

static INSTANCE: Mutex<Option<Arc<Debugger>>> = Mutex::new(None);
/// A debugger the next TLC run uses instead of creating one
/// (`TLCDebugger.Factory.OVERRIDE`; tests).
static OVERRIDE: Mutex<Option<Arc<Debugger>>> = Mutex::new(None);

/// The debugger of the current run.
pub fn instance() -> Option<Arc<Debugger>> {
    INSTANCE.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

/// `TLCDebugger.Factory.OVERRIDE = d`.
pub fn set_override(d: Option<Arc<Debugger>>) {
    *OVERRIDE.lock().unwrap_or_else(|e| e.into_inner()) = d;
}

/// Is TLC running with `-debugger`?
pub fn configured() -> bool {
    CONFIGURED.load(Relaxed)
}
static CONFIGURED: AtomicBool = AtomicBool::new(false);
/// Counts the runs with `-debugger` (keys per-run caches).
pub static RUN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

impl Debugger {
    /// `new TLCDebugger(step, halt)`.
    pub fn new(step: Step, halt: bool, opts: Options) -> Arc<Debugger> {
        Arc::new(Debugger {
            inner: Mutex::new(Inner {
                stack: vec![],
                synthetic: vec![],
                source_frame: None,
                source_node: None,
                step,
                granularity: Granularity::Formula,
                halt_exp: halt,
                halt_inv: halt,
                halt_spec: None,
                halt_unsat: None,
                halted: false,
                breakpoints: vec![],
                jobs: VecDeque::new(),
                resume: false,
                waiting: false,
                next_uid: 1,
                rnd: Rnd::new(),
            }),
            cv: Condvar::new(),
            client: Mutex::new(None),
            info: Mutex::new(None),
            buffer: Mutex::new(String::new()),
            tlc_thread: Mutex::new(None),
            opts,
            server: Mutex::new(None),
            module_names: std::sync::RwLock::new(vec![]),
            need_states: AtomicBool::new(true),
        })
    }

    /// The unit-test constructor `TLCDebugger(step, halt, executionIsHalted)`.
    pub fn new_halted(frames: Vec<Frame>, halted: bool) -> Arc<Debugger> {
        let d = Debugger::new(
            Step::In,
            true,
            Options {
                port: 0,
                suspend: true,
                halt: true,
            },
        );
        {
            let mut g = d.lock();
            g.halted = halted;
            g.stack = frames;
        }
        d
    }

    pub fn lock(&self) -> MutexGuard<'_, Inner> {
        self.inner.lock().unwrap_or_else(|e| e.into_inner())
    }

    pub fn set_client(&self, c: Option<Arc<dyn Client>>) {
        *self.client.lock().unwrap_or_else(|e| e.into_inner()) = c;
        let g = self.lock();
        self.refresh_need(&g);
    }

    /// Recompute [`Debugger::need_states`].
    fn refresh_need(&self, g: &Inner) {
        let quiet = self
            .client
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_none()
            && g.step == Step::Continue
            && !g.halt_exp
            && !g.halt_inv
            && g.halt_spec.is_none()
            && g.halt_unsat.is_none()
            && g.breakpoints.iter().all(|(_, b)| b.is_empty());
        self.need_states.store(!quiet, Relaxed);
    }

    pub fn client(&self) -> Option<Arc<dyn Client>> {
        self.client
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone()
    }

    pub fn spec_info(&self) -> Option<SpecInfo> {
        self.info.lock().unwrap_or_else(|e| e.into_inner()).clone()
    }

    fn send(&self, event: &str, body: Option<Json>) {
        if let Some(c) = self.client() {
            c.event(event, body);
        }
    }

    /// Run `f` with the debugger's state: on the TLC thread if TLC is
    /// halted (and this is another thread), else directly.
    pub fn call<R: Send + 'static>(
        self: &Arc<Self>,
        f: impl FnOnce(&Debugger, &mut Inner) -> R + Send + 'static,
    ) -> R {
        let mut g = self.lock();
        let on_tlc = *self.tlc_thread.lock().unwrap_or_else(|e| e.into_inner())
            == Some(std::thread::current().id());
        if g.halted && g.waiting && !on_tlc {
            let (tx, rx) = std::sync::mpsc::channel();
            g.jobs
                .push_back(Box::new(move |d: &Debugger, inner: &mut Inner| {
                    let _ = tx.send(f(d, inner));
                }));
            self.cv.notify_all();
            drop(g);
            return rx.recv().expect("debugger job dropped");
        }
        let r = f(self, &mut g);
        self.refresh_need(&g);
        r
    }

    /// `this.notify()`: resume the halted TLC thread.
    fn notify(&self, g: &mut Inner) {
        g.resume = true;
        self.cv.notify_all();
    }

    fn uid(g: &mut Inner) -> u64 {
        g.next_uid += 1;
        g.next_uid
    }
}

// ------------------------------------------------------------- setup/run

/// `-debugger` was given: record the debugger information while the spec
/// is compiled.
pub fn configure() {
    CONFIGURED.store(true, Relaxed);
    RUN.fetch_add(1, Relaxed);
    crate::compile::reset_debug_info();
}

/// Create the debugger for this run (`TLC.process`: `-debugger`), print
/// `Debugger is listening on ...` and start listening.
pub fn start(opts: &Options) {
    CONFIGURED.store(true, Relaxed);
    let over = OVERRIDE.lock().unwrap_or_else(|e| e.into_inner()).clone();
    let d = match over {
        Some(d) => d,
        None => {
            let d = Debugger::new(
                if opts.suspend {
                    Step::In
                } else {
                    Step::Continue
                },
                opts.halt,
                opts.clone(),
            );
            let server = dap::Server::start(&d, opts.port);
            *d.server.lock().unwrap_or_else(|e| e.into_inner()) = server;
            d
        }
    };
    {
        let g = d.lock();
        d.refresh_need(&g);
    }
    *INSTANCE.lock().unwrap_or_else(|e| e.into_inner()) = Some(d);
}

/// Do the frames need copies of the states (see [`Debugger::need_states`])?
pub fn need_states() -> bool {
    crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG != 0
        && TL.with(|t| {
            t.dbg
                .borrow()
                .as_ref()
                .is_some_and(|d| d.need_states.load(Relaxed))
        })
}

/// The end of a run: stop listening, deactivate the hooks.
pub fn shutdown() {
    let d = INSTANCE.lock().unwrap_or_else(|e| e.into_inner()).take();
    deactivate();
    crate::eval::HOOKS.fetch_and(!crate::eval::HOOK_DEBUG, Relaxed);
    CONFIGURED.store(false, Relaxed);
    if let Some(d) = d {
        if let Some(s) = d.server.lock().unwrap_or_else(|e| e.into_inner()).take() {
            s.stop();
        }
        d.set_client(None);
        let mut g = d.lock();
        g.stack.clear();
        g.synthetic.clear();
    }
}

/// `DebugTool` gets the spec (`setTool`): what the frames need.
pub fn set_spec(info: SpecInfo) {
    if let Some(d) = instance() {
        *d.module_names.write().unwrap_or_else(|e| e.into_inner()) = info
            .spec
            .module_names
            .iter()
            .map(|m| Arc::from(m.as_str()))
            .collect();
        *d.info.lock().unwrap_or_else(|e| e.into_inner()) = Some(info);
    }
}

/// Output of TLC (`ToolIO.out` wrapped by `AttachingDebugger`): sent to the
/// client as an `output` event, or buffered until a client launches.
pub fn output(s: &str) {
    if !CONFIGURED.load(Relaxed) {
        return;
    }
    if let Some(d) = instance() {
        if d.client().is_some() {
            d.send(
                "output",
                Some(Json::Obj(vec![("output".into(), Json::str(s))])),
            );
        } else {
            d.buffer
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .push_str(s);
        }
    }
}

// ------------------------------------------------------------ thread state

/// The `DebugTool` state of the thread being debugged.
struct Tl {
    dbg: RefCell<Option<Arc<Debugger>>>,
    mode: Cell<Mode>,
    /// > 0 while a subtree is evaluated by the "fast tool" (no frames).
    fast: Cell<u32>,
    /// `EvalControl.Init` / `EvalControl.Const` of the evaluation.
    init_ctl: Cell<bool>,
    const_ctl: Cell<bool>,
    /// The action of the successor being generated (`s1.getAction()`).
    action: RefCell<Option<Arc<ActInfo>>>,
    /// The state being explored, with its trace info (`s0`).
    cur: RefCell<Option<Arc<Snap>>>,
    /// The successor being checked (constraints, invariants), with its
    /// predecessor and action.
    succ: RefCell<Option<Arc<Snap>>>,
    /// Level of the states evaluated (if not the current state's).
    level: Cell<i64>,
    /// Target frame (uid) of a `ResetEvalException` being propagated.
    reset: Cell<u64>,
    /// Init/next-states frame collecting states (index in the stack).
    collect: Cell<Option<usize>>,
}

thread_local! {
    static TL: Tl = Tl {
        dbg: RefCell::new(None),
        mode: Cell::new(Mode::Const),
        fast: Cell::new(0),
        init_ctl: Cell::new(false),
        const_ctl: Cell::new(false),
        action: RefCell::new(None),
        cur: RefCell::new(None),
        succ: RefCell::new(None),
        level: Cell::new(0),
        reset: Cell::new(0),
        collect: Cell::new(None),
    };
}

/// Make the current thread the one the debugger is attached to (the first
/// worker; `DebugTool` once `mainChecker`/`simulator` exist).
pub fn activate() {
    if let Some(d) = instance() {
        *d.tlc_thread.lock().unwrap_or_else(|e| e.into_inner()) = Some(std::thread::current().id());
        TL.with(|t| {
            *t.dbg.borrow_mut() = Some(d);
            t.mode.set(Mode::Const);
            t.fast.set(0);
        });
        crate::eval::HOOKS.fetch_or(crate::eval::HOOK_DEBUG, Relaxed);
    }
}

pub fn deactivate() {
    TL.with(|t| {
        *t.dbg.borrow_mut() = None;
        *t.cur.borrow_mut() = None;
        *t.action.borrow_mut() = None;
    });
}

#[inline]
fn tl_debugger() -> Option<Arc<Debugger>> {
    TL.with(|t| {
        if t.fast.get() > 0 || t.mode.get() == Mode::Debugger {
            None
        } else {
            t.dbg.borrow().clone()
        }
    })
}

/// Is this thread debugged (and not evaluating for the debugger)?
pub fn active() -> bool {
    crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG != 0
        && TL.with(|t| {
            t.dbg.borrow().is_some() && t.fast.get() == 0 && t.mode.get() != Mode::Debugger
        })
}

/// Is this thread the debugged one (frames or not)?
pub fn attached() -> bool {
    crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG != 0
        && TL.with(|t| t.dbg.borrow().is_some())
}

/// Evaluate `f` without frames (`tool.noDebug()`, liveness, the debugger's
/// own evaluations).
pub fn without<R>(f: impl FnOnce() -> R) -> R {
    if crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG == 0 {
        return f();
    }
    TL.with(|t| t.fast.set(t.fast.get() + 1));
    struct G;
    impl Drop for G {
        fn drop(&mut self) {
            TL.with(|t| t.fast.set(t.fast.get() - 1));
        }
    }
    let _g = G;
    f()
}

thread_local! {
    static DYN_ARGS: Cell<Option<usize>> = const { Cell::new(None) };
}

/// The next frame is the body of an operator argument applied to `n`
/// arguments (`OpLambdaValue.eval`).
pub fn dynamic_call(n: Option<usize>) {
    DYN_ARGS.with(|d| d.set(n));
}

thread_local! {
    static ROOT_CTX: RefCell<Option<Arc<Vec<CtxEntry>>>> = const { RefCell::new(None) };
}

/// Evaluate `f` with the frames' context starting with `ctx` instead of
/// `Context.Empty` (`Tool.evalAlias` binds `TLCExt!Trace`).
pub fn with_root_ctx<R>(ctx: Vec<CtxEntry>, f: impl FnOnce() -> R) -> R {
    if !attached() {
        return f();
    }
    let old = ROOT_CTX.with(|r| r.replace(Some(Arc::new(ctx))));
    let r = f();
    ROOT_CTX.with(|r| *r.borrow_mut() = old);
    r
}

/// `DebugTool.mode = m`.
pub fn set_mode(m: Mode) {
    if crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG != 0 {
        TL.with(|t| t.mode.set(m));
    }
}

/// Evaluate with `EvalControl.Const` (assumptions: `isValid(ExprNode)`).
pub fn with_const<R>(f: impl FnOnce() -> R) -> R {
    if crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG == 0 {
        return f();
    }
    let old = TL.with(|t| {
        t.mode.set(Mode::Const);
        t.const_ctl.replace(true)
    });
    let r = f();
    TL.with(|t| t.const_ctl.set(old));
    r
}

/// Evaluate with `EvalControl.Init` (the initial predicate).
pub fn with_init<R>(f: impl FnOnce() -> R) -> R {
    if crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG == 0 {
        return f();
    }
    let old = TL.with(|t| t.init_ctl.replace(true));
    let r = f();
    TL.with(|t| t.init_ctl.set(old));
    r
}

/// Evaluate without `EvalControl.Init` (e.g. a constraint checked on an
/// initial state while the initial predicate is enumerated).
pub fn without_init<R>(f: impl FnOnce() -> R) -> R {
    if crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG == 0 {
        return f();
    }
    let old = TL.with(|t| t.init_ctl.replace(false));
    let r = f();
    TL.with(|t| t.init_ctl.set(old));
    r
}

/// The state being explored (`s0` of the next-state relation) with its
/// level, and the action of the successors generated (`setAction`).
pub fn set_current(cur: Option<Arc<Snap>>) {
    if crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG != 0 {
        TL.with(|t| *t.cur.borrow_mut() = cur);
    }
}

/// The successor whose constraints and invariants are checked.
pub fn set_successor(s: Option<Arc<Snap>>) {
    if crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG != 0 {
        TL.with(|t| *t.succ.borrow_mut() = s);
    }
}

pub fn current() -> Option<Arc<Snap>> {
    TL.with(|t| t.cur.borrow().clone())
}

pub fn set_action(a: Option<Arc<ActInfo>>) {
    if crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG != 0 {
        TL.with(|t| *t.action.borrow_mut() = a);
    }
}

pub fn action() -> Option<Arc<ActInfo>> {
    TL.with(|t| t.action.borrow().clone())
}

/// The level of the states evaluated (`TLCState.getLevel()`).
pub fn set_level(l: i64) {
    if crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_DEBUG != 0 {
        TL.with(|t| t.level.set(l));
    }
}

fn level() -> i64 {
    TL.with(|t| t.level.get())
}

/// A snapshot of a (partial) state (reusing the previous snapshot of this
/// thread if the state did not change).
pub fn snap_view(v: &StateView, level: i64) -> Arc<Snap> {
    let hit = SNAP.with(|c| {
        c.borrow()
            .as_ref()
            .filter(|s| s.level == level && same_view(&s.vals, v))
            .cloned()
    });
    if let Some(s) = hit {
        return s;
    }
    let vals: Vec<Option<Value>> = match v {
        StateView::None => vec![],
        StateView::Full(s) => s.iter().cloned().map(Some).collect(),
        StateView::Partial(s) => s.to_vec(),
    };
    let s = Arc::new(Snap {
        vals: Arc::new(vals),
        level,
        action: None,
        pred: None,
    });
    SNAP.with(|c| *c.borrow_mut() = Some(s.clone()));
    s
}

thread_local! {
    static SNAP: RefCell<Option<Arc<Snap>>> = const { RefCell::new(None) };
    static ASNAP: RefCell<Option<Arc<Snap>>> = const { RefCell::new(None) };
}

/// Are two values the same object (no deep comparison)?
fn same_value(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Model(x), Value::Model(y)) => x.name == y.name,
        (Value::Interval(a, b), Value::Interval(c, d)) => a == c && b == d,
        (Value::Set(x), Value::Set(y)) | (Value::Tuple(x), Value::Tuple(y)) => VArc::ptr_eq(x, y),
        (Value::Record(x), Value::Record(y)) => VArc::ptr_eq(x, y),
        (Value::Fcn(x), Value::Fcn(y)) => VArc::ptr_eq(x, y),
        (Value::Lazy(x), Value::Lazy(y)) => Arc::ptr_eq(x, y),
        (Value::FcnLambda(x), Value::FcnLambda(y)) => Arc::ptr_eq(x, y),
        (Value::Op(x), Value::Op(y)) => Arc::ptr_eq(x, y),
        _ => false,
    }
}

fn same_view(a: &[Option<Value>], v: &StateView) -> bool {
    match v {
        StateView::None => a.is_empty(),
        StateView::Full(s) => {
            a.len() == s.len()
                && a.iter()
                    .zip(s.iter())
                    .all(|(x, y)| x.as_ref().is_some_and(|x| same_value(x, y)))
        }
        StateView::Partial(s) => {
            a.len() == s.len()
                && a.iter().zip(s.iter()).all(|(x, y)| match (x, y) {
                    (None, None) => true,
                    (Some(x), Some(y)) => same_value(x, y),
                    _ => false,
                })
        }
    }
}

/// Are the (completely assigned) states equal (by value)?
fn equal_view(a: &[Option<Value>], v: &StateView) -> bool {
    match v {
        StateView::Full(s) => {
            a.len() == s.len()
                && a.iter()
                    .zip(s.iter())
                    .all(|(x, y)| x.as_ref().is_some_and(|x| x.equals(y).unwrap_or(false)))
        }
        StateView::Partial(s) => {
            a.len() == s.len()
                && a.iter().zip(s.iter()).all(|(x, y)| match (x, y) {
                    (Some(x), Some(y)) => x.equals(y).unwrap_or(false),
                    _ => false,
                })
        }
        StateView::None => false,
    }
}

fn view_none_assigned(v: &StateView) -> bool {
    match v {
        StateView::None => true,
        StateView::Full(s) => s.is_empty(),
        StateView::Partial(s) => s.iter().all(|x| x.is_none()),
    }
}

// --------------------------------------------------------------- reset

/// Is `e` a `ResetEvalException` targeting the frame of `ir`?
fn is_reset_target(e: &EvalError, d: &Debugger, key: usize) -> bool {
    if e.dbg != EVAL_RESET {
        return false;
    }
    let target = TL.with(|t| t.reset.get());
    let g = d.lock();
    let _ = &g;
    RESET_NODE.with(|r| r.get() == key && target != 0)
}

thread_local! {
    static RESET_NODE: Cell<usize> = const { Cell::new(0) };
}

pub const EVAL_KNOWN: u8 = 1;
pub const EVAL_RESET: u8 = 2;

fn reset_error(target: &Frame) -> EvalError {
    TL.with(|t| t.reset.set(target.uid));
    RESET_NODE.with(|r| r.set(target.node.key));
    let mut e = EvalError::new("ResetEvalException");
    e.dbg = EVAL_RESET;
    e
}

/// Is `e` a `ResetEvalException`?
pub fn is_reset(e: &EvalError) -> bool {
    e.dbg == EVAL_RESET
}

// ------------------------------------------------------------- the hooks

/// Compute the Java `Context` of the frames (lazily, when the debugger
/// needs it): the context of the nearest frame below whose environment a
/// frame's environment extends, plus the bindings it has in addition
/// (Java's `Context` is dynamically scoped).
pub fn fill_ctx(g: &mut Inner) {
    for i in 0..g.stack.len() {
        if g.stack[i].ctx_ready {
            continue;
        }
        let names: Vec<String> = match &g.stack[i].names {
            Some(n) => (**n).clone(),
            None => g.stack[i]
                .node
                .ir
                .as_ref()
                .and_then(crate::compile::scope_names)
                .map(|n| (*n).clone())
                .unwrap_or_default(),
        };
        let env = g.stack[i].env.clone();
        let root = g.stack[i].root_ctx.clone();
        let same_root = |a: &Option<Arc<Vec<CtxEntry>>>| match (a, &root) {
            (None, None) => true,
            (Some(x), Some(y)) => Arc::ptr_eq(x, y),
            _ => false,
        };
        let mut base: Option<usize> = None;
        let mut n_new = usize::MAX;
        if let (Some(n), true) = (g.stack[i].dyn_args, i > 0) {
            base = Some(i - 1);
            n_new = n;
        } else if g.stack[i].has_parent {
            for j in (0..i).rev() {
                if !same_root(&g.stack[j].root_ctx) {
                    continue;
                }
                if let Some(n) = env_extends(&env, &g.stack[j].env) {
                    base = Some(j);
                    n_new = n;
                    break;
                }
            }
            if base.is_none() && i > 0 && root.is_none() {
                base = Some(i - 1);
            }
        }
        // The first frame of an action: the action's context (`Action.con`).
        let mut act_base: Option<Vec<CtxEntry>> = None;
        if let Some(a) = &g.stack[i].act {
            if let Some(aenv) = &a.env {
                let below_extends = base.is_some_and(|b| {
                    env_extends(&env, &g.stack[b].env).is_some()
                        && g.stack[b].act.as_ref().is_some_and(|x| Arc::ptr_eq(x, a))
                });
                if !below_extends {
                    if let Some(n) = env_extends(&env, aenv) {
                        n_new = n;
                        act_base = Some(a.ctx.clone());
                    }
                }
            }
        }
        let slots = take_slots(&env, n_new, &names);
        let node_ir = g.stack[i].node.ir.clone();
        let mut ctx = ctx_of_slots(&env, &slots, node_ir.as_ref());
        if let Some(ab) = act_base {
            ctx.extend(ab);
        } else if let Some(b) = base {
            if let Some(c) = &g.stack[b].child_ctx {
                ctx.extend(c.iter().cloned());
            }
            ctx.extend(g.stack[b].ctx.iter().cloned());
        } else if let Some(r) = &root {
            ctx.extend(r.iter().cloned());
        }
        // The body of a LET definition (forcing its `LazyValue`): the
        // definition and the later ones of its LET are not in the context.
        if n_new != usize::MAX {
            for name in frame::let_body_cut(&env, node_ir.as_ref()) {
                if let Some(p) = ctx.iter().position(|e| e.name == name) {
                    ctx.remove(p);
                }
            }
        }
        let f = &mut g.stack[i];
        f.ctx = ctx;
        f.ctx_ready = true;
    }
}

/// If `env` is `base` with nodes pushed on top, the number of slots pushed.
fn env_extends(env: &Env, base: &Env) -> Option<usize> {
    let mut n = 0usize;
    let mut cur = env.0.as_ref();
    loop {
        match (cur, base.0.as_ref()) {
            (None, None) => return Some(n),
            (Some(c), Some(b)) if Arc::ptr_eq(c, b) => return Some(n),
            (Some(c), _) => {
                n += c.slots.len();
                cur = c.next.0.as_ref();
            }
            (None, Some(_)) => return None,
        }
    }
}

/// The first `n` slots of `env` (innermost first) with their names.
pub(crate) fn take_slots<'a>(
    env: &'a Env,
    n: usize,
    names: &[String],
) -> Vec<(&'a crate::eval::Slot, String, usize)> {
    let mut out = vec![];
    let hidden = ENUM_LETS.with(|e| e.borrow().clone());
    let mut k = 0usize;
    let mut cur = env.0.as_ref();
    'outer: while let Some(node) = cur {
        // Tool.getNextStates/getInitStates do not bind a LET's definitions
        // in the context (they are evaluated where they are referenced).
        let skip = hidden.contains(&(Arc::as_ptr(node) as *const u8 as usize));
        for s in node.slots.iter().rev() {
            if k >= n {
                break 'outer;
            }
            if !skip {
                let name = if k < names.len() {
                    names[names.len() - 1 - k].clone()
                } else {
                    String::new()
                };
                out.push((s, name, k));
            }
            k += 1;
        }
        cur = node.next.0.as_ref();
    }
    out
}

thread_local! {
    /// The environment nodes of the LETs the enumerator of the initial
    /// predicate / next-state relation is inside of.
    static ENUM_LETS: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
}

/// The enumerator pushed the definitions of a LET (`n` nodes on top of
/// `env`); dropped when it leaves the LET.
pub struct EnumLet(usize);

pub fn enum_let(env: &Env, n: usize) -> Option<EnumLet> {
    if !attached() {
        return None;
    }
    let mut k = 0;
    let mut pushed = 0;
    let mut cur = env.0.as_ref();
    ENUM_LETS.with(|e| {
        let mut e = e.borrow_mut();
        while let Some(node) = cur {
            if k >= n {
                break;
            }
            e.push(Arc::as_ptr(node) as *const u8 as usize);
            pushed += 1;
            k += node.slots.len();
            cur = node.next.0.as_ref();
        }
    });
    Some(EnumLet(pushed))
}

impl Drop for EnumLet {
    fn drop(&mut self) {
        ENUM_LETS.with(|e| {
            let mut e = e.borrow_mut();
            let l = e.len();
            e.truncate(l.saturating_sub(self.0));
        })
    }
}

/// Is `ir` a leaf TLC does not stop at (a numeral, decimal or string)?
/// `DebugTool.eval(expr, c, s0, s1, control, cm)` and `evalImpl`.
pub fn eval(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    let d = match tl_debugger() {
        Some(d) => d,
        None => return crate::eval::eval_nohook(ctx, ir, env),
    };
    let mode = TL.with(|t| t.mode.get());
    if mode == Mode::Action
        && matches!(ctx.s1, StateView::Partial(_) | StateView::Full(_))
        && TL.with(|t| t.action.borrow().is_none())
    {
        return without(|| crate::eval::eval_nohook(ctx, ir, env));
    }
    let (init_ctl, const_ctl) = TL.with(|t| (t.init_ctl.get(), t.const_ctl.get()));
    let mode = if init_ctl {
        Mode::State
    } else if const_ctl {
        Mode::Const
    } else if mode == Mode::State && view_none_assigned(&ctx.s1) {
        Mode::State
    } else if mode == Mode::Const && view_none_assigned(&ctx.s0) && view_none_assigned(&ctx.s1) {
        Mode::Const
    } else {
        Mode::Action
    };
    TL.with(|t| t.mode.set(mode));
    loop {
        let r = eval_impl(&d, mode, ctx, ir, env);
        match r {
            Err(e) if is_reset_target(&e, &d, Arc::as_ptr(ir) as usize) => continue,
            r => return r,
        }
    }
}

fn eval_impl(d: &Arc<Debugger>, mode: Mode, ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    let flags = crate::compile::debug_flags(ir);
    if matches!(ir.kind, IrKind::Lit(_))
        && (flags & crate::compile::DEBUG_LEAF != 0 || ir.span == Default::default())
    {
        return without(|| crate::eval::eval_nohook(ctx, ir, env));
    }
    if flags & crate::compile::DEBUG_TRANSPARENT != 0 || matches!(ir.kind, IrKind::Closed(..)) {
        return crate::eval::eval_nohook(ctx, ir, env);
    }
    let kind = match mode {
        Mode::Const => FrameKind::Plain,
        Mode::State => FrameKind::State,
        _ => FrameKind::Action,
    };
    let (s, t) = if d.need_states.load(Relaxed) {
        frame_states(kind, ctx)
    } else {
        (None, None)
    };
    if flags & crate::compile::DEBUG_LABELS == 0 {
        return eval_impl0(d, kind, ctx, ir, env, s, t);
    }
    let labels = d.push_label_frames(kind, ir, env, &t)?;
    let r = eval_impl0(d, kind, ctx, ir, env, s, t);
    d.pop_label_frames(labels, r.as_ref().err());
    r
}

fn eval_impl0(
    d: &Arc<Debugger>,
    kind: FrameKind,
    ctx: &Ctx,
    ir: &IrRef,
    env: &Env,
    s: Option<Arc<Snap>>,
    t: Option<Arc<Snap>>,
) -> VResult<Value> {
    let uid = d.push_eval_frame(kind, ir, env, s.clone(), t.clone())?;
    // The children of a primed expression and of ENABLED are evaluated by
    // the fast tool (EvalControl.Primed/Enabled).
    let fast = matches!(
        ir.kind,
        IrKind::Prime(_) | IrKind::SubstPrime(..) | IrKind::Enabled(_) | IrKind::PrimedVar(_)
    );
    let r = if fast {
        without(|| crate::eval::eval_nohook(ctx, ir, env))
    } else if let Some(body) = subst_body(ctx, ir) {
        // `c <- d`: Tool.evalAppl evaluates d's body (not its cached value).
        crate::eval::eval(ctx, &body, &Env::empty())
    } else if let Some((node, substs, nargs)) = inst_call(d, ctx, ir) {
        // A definition of an INSTANCE with substitutions applied from
        // outside the instance: its body is a SubstInNode (a frame whose
        // context the substitutions extend).
        let mut f = d.make_frame(kind, node, None, env, true, None);
        f.state = t.clone();
        f.child_ctx = Some(Arc::new(
            substs
                .iter()
                .map(|(n, e)| CtxEntry {
                    name: n.clone(),
                    val: CtxVal::Lazy(e.clone(), Env::empty()),
                })
                .collect(),
        ));
        match d.push_frame(f) {
            Ok(sub) => {
                dynamic_call(Some(nargs));
                let r = crate::eval::eval_nohook(ctx, ir, env);
                dynamic_call(None);
                if let Err(e) = d.pop_frame(sub, None) {
                    d.pop_frame(uid, None).ok();
                    return Err(e);
                }
                r
            }
            Err(e) => {
                d.pop_frame(uid, None).ok();
                return Err(e);
            }
        }
    } else if let (IrKind::SubstRef(..), Some(c)) = (&ir.kind, subst_caller_ctx(d)) {
        // The substitution's expression is a LazyValue in the context of
        // the INSTANCE's caller.
        with_root_ctx(c, || crate::eval::eval_nohook(ctx, ir, env))
    } else if let IrKind::Call(_, a) = &ir.kind {
        // Tool.getOpContext: the body's context is the caller's plus the
        // parameters.
        dynamic_call(Some(a.len()));
        let r = crate::eval::eval_nohook(ctx, ir, env);
        dynamic_call(None);
        r
    } else {
        crate::eval::eval_nohook(ctx, ir, env)
    };
    // DebugTool: a function constructor is converted to an explicit
    // function while its frame is on the stack (its body's frames are
    // the children of the constructor's).
    let r = match (r, &ir.kind) {
        // (With coverage, eval already converts like Java and counts it.)
        (Ok(v @ Value::FcnLambda(_)), IrKind::FunDef(..))
            if !crate::eval::in_lambda_apply() && !crate::coverage::on() =>
        {
            match crate::eval::lambda_memoized(&v) {
                Some(Ok(x)) => Ok(x),
                Some(Err(e)) if is_reset(&e) || e.dbg != 0 => Err(e),
                _ => Ok(v),
            }
        }
        (r, _) => r,
    };
    match r {
        Ok(v) => {
            d.pop_frame(uid, Some(&v))?;
            Ok(v)
        }
        Err(mut e) => {
            if e.dbg == 0 {
                e.dbg = EVAL_KNOWN;
                let exc = Exc {
                    msg: crate::checker::error_text(&e),
                    invariant: false,
                };
                let r = d.push_exception_frame(kind, ir, env, s, t, exc);
                d.pop_frame_any();
                if let Err(re) = r {
                    d.pop_frame(uid, None).ok();
                    return Err(re);
                }
            }
            if e.dbg != EVAL_RESET {
                d.pop_frame(uid, None)?;
            } else {
                d.pop_frame_any();
            }
            Err(e)
        }
    }
}

/// The context of the innermost SubstInNode frame (its caller's).
fn subst_caller_ctx(d: &Debugger) -> Option<Vec<CtxEntry>> {
    if !d.need_states.load(Relaxed) {
        return None;
    }
    let mut g = d.lock();
    let i = g.stack.iter().rposition(|f| f.child_ctx.is_some())?;
    fill_ctx(&mut g);
    Some(g.stack[i].ctx.clone())
}

/// A call of a definition of an INSTANCE with substitutions from outside
/// the instance: the SubstInNode's location, the substitutions and the
/// number of arguments.
fn inst_call(
    d: &Debugger,
    ctx: &Ctx,
    ir: &IrRef,
) -> Option<(Node, Arc<Vec<(String, IrRef)>>, usize)> {
    let (id, nargs) = match &ir.kind {
        IrKind::Call(id, a) => (*id, a.len()),
        _ => return None,
    };
    let op = ctx.spec.ops.get(id)?;
    let substs = op.inst_subst.clone()?;
    if ir.module == op.module {
        return None;
    }
    let (_, span, m) = op.inst_action.as_ref()?;
    let module = d
        .module_names
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .get(*m as usize)
        .cloned()
        .unwrap_or_else(|| Arc::from(""));
    Some((
        Node {
            key: (Arc::as_ptr(ir) as usize) ^ 0x5,
            ir: None,
            module,
            span: *span,
        },
        substs,
        nargs,
    ))
}

/// The body of the definition `d` a configuration substitution `c <- d`
/// refers to.
fn subst_body(ctx: &Ctx, ir: &IrRef) -> Option<IrRef> {
    if crate::compile::debug_flags(ir) & crate::compile::DEBUG_SUBST == 0 {
        return None;
    }
    match &ir.kind {
        // Only where the port would use the definition's cached value (and
        // not with coverage, whose accounting the call does).
        IrKind::Call(id, a) if a.is_empty() && !crate::coverage::on() => {
            let op = ctx.spec.ops.get(*id)?;
            op.cached.get()?;
            op.body.clone()
        }
        _ => None,
    }
}

/// The states of a frame of `kind` evaluated in `ctx`.
fn frame_states(kind: FrameKind, ctx: &Ctx) -> (Option<Arc<Snap>>, Option<Arc<Snap>>) {
    match kind {
        FrameKind::Plain => (None, None),
        FrameKind::State => {
            if let Some(sc) = TL.with(|t| t.succ.borrow().clone()) {
                // (A value evaluated without the states, e.g. a function's
                // body, belongs to the state checked.)
                if matches!(ctx.s0, StateView::None)
                    || same_view(&sc.vals, &ctx.s0)
                    || equal_view(&sc.vals, &ctx.s0)
                {
                    return (None, Some(sc));
                }
            }
            let cur = current();
            let s = snap_view(&ctx.s0, level_of_state());
            if let Some(c) = &cur {
                if same_vals(&s.vals, &c.vals) {
                    return (None, Some(c.clone()));
                }
            }
            (None, Some(s))
        }
        _ => {
            let cur = current();
            let s = match &cur {
                Some(c) if same_view(&c.vals, &ctx.s0) => c.clone(),
                Some(c) => {
                    // The ALIAS of a trace's last state t is evaluated on
                    // (t, t); the frame's predecessor is t's predecessor
                    // (TLCActionStackFrame.getS()), the state being explored.
                    let stutter = matches!((&ctx.s0, &ctx.s1), (StateView::Full(a), StateView::Full(b))
                        if a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| same_value(x, y)));
                    let l = level_of_state();
                    if stutter && c.level + 1 == l {
                        c.clone()
                    } else if l == 1 {
                        // A state of a trace (ALIAS): an initial state has the
                        // initial predicate's action.
                        let v = snap_view(&ctx.s0, l);
                        Arc::new(Snap {
                            vals: v.vals.clone(),
                            level: 1,
                            action: init_act_info(),
                            pred: None,
                        })
                    } else {
                        snap_view(&ctx.s0, l)
                    }
                }
                None => snap_view(&ctx.s0, level_of_state()),
            };
            let t_level = s.level + 1;
            let a = action();
            let hit = ASNAP.with(|c| {
                c.borrow()
                    .as_ref()
                    .filter(|t| {
                        t.level == t_level
                            && same_view(&t.vals, &ctx.s1)
                            && t.pred.as_ref().is_some_and(|p| Arc::ptr_eq(p, &s))
                            && match (&t.action, &a) {
                                (Some(x), Some(y)) => Arc::ptr_eq(x, y),
                                (None, None) => true,
                                _ => false,
                            }
                    })
                    .cloned()
            });
            if let Some(t) = hit {
                return (Some(s), Some(t));
            }
            let vals: Vec<Option<Value>> = match &ctx.s1 {
                StateView::None => vec![],
                StateView::Full(x) => x.iter().cloned().map(Some).collect(),
                StateView::Partial(x) => x.to_vec(),
            };
            let t = Arc::new(Snap {
                vals: Arc::new(vals),
                level: t_level,
                action: a,
                pred: Some(s.clone()),
            });
            ASNAP.with(|c| *c.borrow_mut() = Some(t.clone()));
            (Some(s), Some(t))
        }
    }
}

/// Do two (partial) states have the same values (the same objects)?
fn same_vals(a: &[Option<Value>], b: &[Option<Value>]) -> bool {
    same_view(a, &StateView::Partial(b))
}

fn level_of_state() -> i64 {
    let l = level();
    if l > 0 {
        l
    } else {
        crate::eval::runtime().level.load(Relaxed).max(1)
    }
}

impl Debugger {
    fn spec(&self) -> Option<Arc<Spec>> {
        self.info
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .as_ref()
            .map(|i| i.spec.clone())
    }

    fn node_of(&self, ir: &IrRef) -> Node {
        let module = self
            .module_names
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .get(ir.module as usize)
            .cloned()
            .unwrap_or_else(|| Arc::from(""));
        Node {
            key: Arc::as_ptr(ir) as usize,
            ir: Some(ir.clone()),
            module,
            span: ir.span,
        }
    }

    /// `pushFrame(tool, expr, c[, s[, a, t]])`.
    fn push_eval_frame(
        &self,
        kind: FrameKind,
        ir: &IrRef,
        env: &Env,
        _s: Option<Arc<Snap>>,
        t: Option<Arc<Snap>>,
    ) -> VResult<u64> {
        let node = self.node_of(ir);
        let mut g = self.lock();
        let uid = Self::uid(&mut g);
        let mut f = Frame::new(&mut g.rnd, uid, kind, node, true, vec![], env.clone(), None);
        f.ctx_ready = false;
        if kind == FrameKind::Action {
            f.act = action();
        }
        f.root_ctx = ROOT_CTX.with(|r| r.borrow().clone());
        f.dyn_args = DYN_ARGS.with(|d| d.take());
        f.state = t;
        g.stack.push(f);
        let n = g.stack.len();
        self.halt_execution_level(g, n - 1)?;
        Ok(uid)
    }

    /// The frames of the labels (`LabelNode`s) around `ir`.
    fn push_label_frames(
        &self,
        kind: FrameKind,
        ir: &IrRef,
        env: &Env,
        t: &Option<Arc<Snap>>,
    ) -> VResult<Vec<u64>> {
        let labels = crate::compile::labels_of(ir);
        let mut uids = vec![];
        for (span, module) in labels {
            let spec = self.spec();
            let node = Node {
                key: (Arc::as_ptr(ir) as usize) ^ (span.line as usize) << 1 ^ 1,
                ir: None,
                module: Arc::from(
                    spec.as_ref()
                        .and_then(|s| s.module_names.get(module as usize).cloned())
                        .unwrap_or_default()
                        .as_str(),
                ),
                span,
            };
            let mut f = self.make_frame(kind, node, Some(ir), env, true, None);
            f.state = t.clone();
            match self.push_frame(f) {
                Ok(u) => uids.push(u),
                Err(e) => {
                    self.pop_label_frames(uids, None);
                    return Err(e);
                }
            }
        }
        Ok(uids)
    }

    fn pop_label_frames(&self, uids: Vec<u64>, _err: Option<&EvalError>) {
        for uid in uids.into_iter().rev() {
            let _ = self.pop_frame(uid, None);
        }
    }

    /// Push a frame (any kind) and halt if a step or breakpoint matches.
    pub fn push_frame(&self, mut f: Frame) -> VResult<u64> {
        let mut g = self.lock();
        let uid = Self::uid(&mut g);
        f.uid = uid;
        g.stack.push(f);
        let n = g.stack.len();
        self.halt_execution_level(g, n - 1)?;
        Ok(uid)
    }

    /// Create a frame with fresh ids.
    pub fn make_frame(
        &self,
        kind: FrameKind,
        node: Node,
        ir: Option<&IrRef>,
        env: &Env,
        has_parent: bool,
        exc: Option<Exc>,
    ) -> Frame {
        let mut g = self.lock();
        let mut f = Frame::new(
            &mut g.rnd,
            0,
            kind,
            node,
            has_parent,
            vec![],
            env.clone(),
            exc,
        );
        f.names = ir.and_then(crate::compile::scope_names);
        f.root_ctx = ROOT_CTX.with(|r| r.borrow().clone());
        if !has_parent {
            let names: Vec<String> = f.names.as_ref().map(|n| (**n).clone()).unwrap_or_default();
            f.ctx = ctx_of_slots(
                env,
                &take_slots(env, usize::MAX, &names),
                f.node.ir.as_ref(),
            );
        }
        f.ctx_ready = !has_parent;
        f
    }

    /// `popFrame(tool, expr, c[, v])`.
    fn pop_frame(&self, uid: u64, v: Option<&Value>) -> VResult<()> {
        let mut g = self.lock();
        let top = match g.stack.last() {
            Some(f) => f.uid,
            None => return Ok(()),
        };
        if top != uid {
            // Frames pushed above were not popped (an error unwound them).
            while let Some(f) = g.stack.last() {
                if f.uid == uid {
                    break;
                }
                g.stack.pop();
            }
            if g.stack.is_empty() {
                return Ok(());
            }
        }
        if g.source_frame == Some(uid) {
            g.source_frame = None;
            g.step = Step::In;
            let i = g.stack.len() - 1;
            {
                let f = &mut g.stack[i];
                f.name = Some(format!("Exit: {}", f.name()));
                f.hint = Some("subtle");
            }
            let r = self.halt_execution(g, i);
            g = self.lock();
            if let Some(f) = g.stack.last_mut() {
                if f.uid == uid {
                    f.name = Some(format!("Exit: {}", f.name().replace("Exit: ", "")));
                    f.hint = Some("normal");
                }
            }
            if let Err(e) = r {
                g.stack.pop();
                return Err(e);
            }
        }
        let popped = g.stack.pop();
        if let (Some(p), Some(v)) = (popped, v) {
            if let Some(top) = g.stack.last_mut() {
                if top.node.key == p.node.key && top.node.key != 0 {
                    top.value = Some(v.clone());
                }
            }
        }
        Ok(())
    }

    /// Pop the top frame unconditionally (`popExceptionFrame`).
    fn pop_frame_any(&self) {
        self.lock().stack.pop();
    }

    /// `pushExceptionFrame(..)`: push a copy of the failing frame with the
    /// exception, tell the client, and halt if `haltExp`.
    fn push_exception_frame(
        &self,
        kind: FrameKind,
        ir: &IrRef,
        env: &Env,
        _s: Option<Arc<Snap>>,
        t: Option<Arc<Snap>>,
        exc: Exc,
    ) -> VResult<()> {
        let node = self.node_of(ir);
        let mut f = self.make_frame(kind, node, Some(ir), env, true, Some(exc.clone()));
        f.state = t;
        let halt = self.lock().halt_exp;
        self.push_frame_and_halt(halt, f, &exc.msg)
    }

    /// `pushFrameAndHalt(halt, frame, e)`.
    pub fn push_frame_and_halt(&self, halt: bool, mut f: Frame, msg: &str) -> VResult<()> {
        let mut g = self.lock();
        let uid = Self::uid(&mut g);
        f.uid = uid;
        if self.client().is_some() {
            let mut o = vec![("category".to_string(), Json::str("stderr"))];
            o.push(("output".into(), Json::str(msg)));
            o.push(("source".into(), self.source_json(&f.node)));
            o.push(("line".into(), Json::int(f.line())));
            o.push(("column".into(), Json::int(f.column())));
            self.send("output", Some(Json::Obj(o)));
        }
        g.stack.push(f);
        if halt {
            let i = g.stack.len() - 1;
            self.halt_execution(g, i)?;
        }
        Ok(())
    }

    fn source_json(&self, n: &Node) -> Json {
        Json::Obj(vec![
            ("name".into(), Json::str(&*n.module)),
            ("path".into(), Json::str(self.source_path(&n.module))),
        ])
    }

    /// The absolute path of a module's file (`PATH_CACHE`).
    pub fn source_path(&self, module: &str) -> String {
        self.info
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .as_ref()
            .and_then(|i| i.paths.get(module).cloned())
            .unwrap_or_default()
    }

    /// `haltExecution(frame, level)`.
    fn halt_execution_level(&self, mut g: MutexGuard<'_, Inner>, i: usize) -> VResult<()> {
        if g.step == Step::Continue && g.breakpoints.iter().all(|(_, b)| b.is_empty()) {
            return Ok(());
        }
        if g.breakpoints
            .iter()
            .any(|(_, b)| b.iter().any(|b| b.cond_expr.is_some()))
        {
            fill_ctx(&mut g);
        }
        if matches_step(&g, i) || self.matches_bp(&g, i) {
            return self.halt_execution(g, i);
        }
        Ok(())
    }

    /// `haltExecution(frame)`: tell the client, then wait until resumed
    /// (processing the client's requests on this thread meanwhile).
    fn halt_execution(&self, mut g: MutexGuard<'_, Inner>, i: usize) -> VResult<()> {
        let kind = g.stack[i].kind;
        // preHalt
        if matches!(kind, FrameKind::InitStates | FrameKind::NextStates) {
            self.send_capabilities(false);
            g.granularity = Granularity::State;
        }
        let stopped = stopped_event(&g.stack[i]);
        self.send("stopped", Some(stopped));
        g.halted = true;
        g.resume = false;
        g.waiting = true;
        let me = std::thread::current().id();
        let prev = self
            .tlc_thread
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .replace(me);
        loop {
            while let Some(job) = g.jobs.pop_front() {
                let old = TL.with(|t| t.mode.replace(Mode::Debugger));
                job(self, &mut g);
                TL.with(|t| t.mode.set(old));
                self.refresh_need(&g);
            }
            if g.resume {
                break;
            }
            g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner());
        }
        *self.tlc_thread.lock().unwrap_or_else(|e| e.into_inner()) = prev;
        g.waiting = false;
        g.halted = false;
        g.resume = false;
        g.synthetic.clear();
        let frame = g.stack.get(i).cloned();
        match g.step {
            Step::Reset => {
                g.step = Step::In;
                if let Some(f) = &frame {
                    if f.has_parent && i > 0 {
                        let target = g.stack[i - 1].clone();
                        return Err(reset_error(&target));
                    }
                }
            }
            Step::ResetStart => {
                g.step = Step::In;
                if let Some(target) = g.stack.first().cloned() {
                    return Err(reset_error(&target));
                }
            }
            _ => {}
        }
        // postHalt
        if matches!(kind, FrameKind::InitStates | FrameKind::NextStates) {
            self.send_capabilities(true);
            g.granularity = Granularity::Formula;
        }
        Ok(())
    }

    /// `sendCapabilities(TLCCapabilities.STEP_BACK / NO_STEP_BACK)`.
    fn send_capabilities(&self, step_back: bool) {
        if self.client().is_some() {
            self.send(
                "capabilities",
                Some(Json::Obj(vec![(
                    "capabilities".into(),
                    Json::Obj(vec![("supportsStepBack".into(), Json::Bool(step_back))]),
                )])),
            );
        }
    }

    /// `matches(frame)`: a breakpoint of the frame's module matches the frame
    /// but none of its ancestors.
    fn matches_bp(&self, g: &Inner, i: usize) -> bool {
        let f = &g.stack[i];
        let bps = match g.breakpoints.iter().find(|(m, _)| **m == *f.node.module) {
            Some((_, b)) if !b.is_empty() => b.clone(),
            _ => return false,
        };
        bps.iter().any(|b| {
            if !self.frame_matches(g, i, b) {
                return false;
            }
            let mut j = i;
            while g.stack[j].has_parent && j > 0 {
                j -= 1;
                if self.frame_matches(g, j, b) {
                    return false;
                }
            }
            true
        })
    }

    /// `frame.matches(bp)`.
    fn frame_matches(&self, g: &Inner, i: usize, bp: &Breakpoint) -> bool {
        let f = &g.stack[i];
        if !bp.matches_location(&f.node) {
            return false;
        }
        match f.kind {
            FrameKind::Plain => true,
            // bp.matchesExpression(tool, t, TLCState.Empty, ...)
            FrameKind::InitStates => f
                .states
                .iter()
                .any(|t| self.matches_expression(bp, f, Some(t), None, true)),
            FrameKind::NextStates => {
                let mut fire = true;
                if bp.hits > 0 {
                    fire = f.t().map(|t| t.level).unwrap_or(0) >= bp.hits;
                }
                let s = f.s();
                if f.states.is_empty() {
                    let empty = Arc::new(Snap {
                        vals: Arc::new(vec![]),
                        level: 0,
                        action: None,
                        pred: None,
                    });
                    self.matches_expression(bp, f, s.as_ref(), Some(&empty), fire)
                } else {
                    f.states
                        .iter()
                        .any(|t| self.matches_expression(bp, f, s.as_ref(), Some(t), fire))
                }
            }
            _ => {
                let mut fire = true;
                if bp.hits > 0 {
                    fire = f.t().map(|t| t.level).unwrap_or(0) >= bp.hits;
                }
                let (s, t) = (f.s(), f.t());
                self.matches_expression(bp, f, s.as_ref(), t.as_ref(), fire)
            }
        }
    }

    /// `TLCSourceBreakpoint.matchesExpression(tool, s, t, c, fire)`.
    fn matches_expression(
        &self,
        bp: &Breakpoint,
        f: &Frame,
        s: Option<&Arc<Snap>>,
        t: Option<&Arc<Snap>>,
        mut fire: bool,
    ) -> bool {
        if let Some(c) = &bp.cond_expr {
            if let Some(spec) = self.spec() {
                let r = without(|| c.eval(&spec, f, s, t));
                if let Ok(Value::Bool(b)) = r {
                    fire &= b;
                }
            }
        }
        fire
    }
}

/// `matches(step, sourceFrame, frame)`.
fn matches_step(g: &Inner, i: usize) -> bool {
    match g.step {
        Step::In => true,
        Step::Over | Step::Out => match (&g.source_frame, &g.source_node) {
            (Some(_), Some(n)) => same_syntax_level(n, &g.stack[i].node),
            _ => false,
        },
        _ => false,
    }
}

/// `TLCStackFrame.matches(TLCStackFrame)`: same syntax-tree level and same
/// enclosing operator definition.
fn same_syntax_level(a: &Node, b: &Node) -> bool {
    let la = expr::syntax_level(a);
    let lb = expr::syntax_level(b);
    match (la, lb) {
        (Some((da, oa)), Some((db, ob))) => da == db && oa == ob,
        _ => false,
    }
}

/// `frame.getStoppedEventArgument()` with `threadId` 0.
fn stopped_event(f: &Frame) -> Json {
    match &f.exception {
        Some(e) => {
            let text = strip_markers(&e.msg);
            Json::Obj(vec![
                ("reason".into(), Json::str("exception")),
                ("threadId".into(), Json::int(0)),
                ("text".into(), Json::str(text)),
            ])
        }
        None => Json::Obj(vec![
            ("reason".into(), Json::str("")),
            ("threadId".into(), Json::int(0)),
        ]),
    }
}

/// `msg.replaceAll("(?m)^@!@!@.*", "")`.
fn strip_markers(s: &str) -> String {
    let mut out = String::new();
    for (i, line) in s.split('\n').enumerate() {
        if i > 0 {
            out.push('\n');
        }
        if !line.starts_with("@!@!@") {
            out.push_str(line);
        }
    }
    out
}

// ------------------------------------------------ init / next state hooks

/// `pushInitStatesFrame` / `popInitStatesFrame` around the generation of
/// the initial states.
pub fn init_states<R>(f: impl FnOnce() -> R) -> R {
    let d = match tl_debugger() {
        Some(d) => d,
        None => return f(),
    };
    let info = d.spec_info();
    let node = info
        .as_ref()
        .and_then(|i| i.init.clone())
        .unwrap_or_else(|| Node::at("", Default::default()));
    let frame = d.make_frame(FrameKind::InitStates, node, None, &Env::empty(), true, None);
    let uid = {
        let mut g = d.lock();
        let uid = Debugger::uid(&mut g);
        let mut frame = frame;
        frame.uid = uid;
        g.stack.push(frame);
        uid
    };
    let old = TL.with(|t| t.collect.replace(Some(uid as usize)));
    let r = f();
    TL.with(|t| t.collect.set(old));
    // popInitStatesFrame: halt on the spec breakpoint after all initial states.
    let mut g = d.lock();
    if let Some(i) = g.stack.iter().rposition(|f| f.uid == uid) {
        let halt = g.halt_spec.is_some() && !g.stack[i].states.is_empty() && {
            let bp = g.halt_spec.clone().unwrap();
            if bp.cond_expr.is_some() {
                fill_ctx(&mut g);
            }
            d.frame_matches(&g, i, &bp)
        };
        if halt {
            let _ = d.halt_execution(g, i);
        } else {
            drop(g);
        }
        let mut g = d.lock();
        if let Some(i) = g.stack.iter().rposition(|f| f.uid == uid) {
            g.stack.truncate(i);
        }
    }
    r
}

/// A state was added to the functor of the init/next-states frame
/// (`functor.getStates()`).
pub fn state_added(s: Arc<Snap>) {
    if !need_states() {
        return;
    }
    let d = match TL.with(|t| t.dbg.borrow().clone()) {
        Some(d) => d,
        None => return,
    };
    let uid = match TL.with(|t| t.collect.get()) {
        Some(u) => u as u64,
        None => return,
    };
    let mut g = d.lock();
    if let Some(f) = g.stack.iter_mut().rev().find(|f| f.uid == uid) {
        f.states.push(s);
    }
}

/// A frame pushed by [`gen_begin`].
pub struct GenTok {
    d: Arc<Debugger>,
    uid: u64,
    kind: FrameKind,
    env: Env,
    t: Option<Arc<Snap>>,
}

/// `DebugTool.getInitStatesAppl` / `getNextStatesAppl`: push a frame for an
/// operator application of the initial predicate (`s0` = None) or the
/// next-state relation, before it is enumerated.
pub fn gen_begin(
    spec: &Arc<Spec>,
    ir: &IrRef,
    env: &Env,
    next: bool,
    s0: Option<&[Value]>,
    st: &[Option<Value>],
) -> VResult<Option<GenTok>> {
    let d = match tl_debugger() {
        Some(d) => d,
        None => return Ok(None),
    };
    let mode = if next { Mode::Action } else { Mode::State };
    TL.with(|t| t.mode.set(mode));
    if !crate::compile::is_appl_node(ir) || crate::compile::is_transparent(ir) {
        return Ok(None);
    }
    let ctx = match s0 {
        Some(s0) => Ctx::new(spec, StateView::Full(s0), StateView::Partial(st)),
        None => Ctx::new(spec, StateView::Partial(st), StateView::None),
    };
    let kind = if next {
        FrameKind::Action
    } else {
        FrameKind::State
    };
    let (s, t) = if d.need_states.load(Relaxed) {
        frame_states(kind, &ctx)
    } else {
        (None, None)
    };
    let _ = s;
    let uid = d.push_eval_frame(kind, ir, env, None, t.clone())?;
    TL.with(|tl| tl.mode.set(mode));
    Ok(Some(GenTok {
        d,
        uid,
        kind,
        env: env.clone(),
        t,
    }))
}

/// Pop the frame of [`gen_begin`]. `None`: a `ResetEvalException` targets
/// this node, enumerate it again.
pub fn gen_end(tok: GenTok, r: VResult<()>, ir: &IrRef) -> Option<VResult<()>> {
    let d = tok.d;
    match r {
        Ok(()) => Some(d.pop_frame(tok.uid, None)),
        Err(mut e) => {
            if e.dbg == 0 {
                e.dbg = EVAL_KNOWN;
                let exc = Exc {
                    msg: crate::checker::error_text(&e),
                    invariant: false,
                };
                let r = d.push_exception_frame(tok.kind, ir, &tok.env, None, tok.t.clone(), exc);
                d.pop_frame_any();
                if let Err(re) = r {
                    d.pop_frame(tok.uid, None).ok();
                    return Some(Err(re));
                }
            }
            if e.dbg == EVAL_RESET {
                d.pop_frame_any();
                if is_reset_target(&e, &d, Arc::as_ptr(ir) as usize) {
                    return None;
                }
                return Some(Err(e));
            }
            if let Err(re) = d.pop_frame(tok.uid, None) {
                return Some(Err(re));
            }
            Some(Err(e))
        }
    }
}

/// An invariant violation found while generating successors in simulation
/// (`markInvariantViolatedFrame` for a `SimulationWorkerError`): a copy of
/// the top frame marked `(Invariant)` with the exception's message; halts if
/// `haltInv`.
pub fn violated_with(msg: &str) {
    let d = match tl_debugger() {
        Some(d) => d,
        None => return,
    };
    let top = d.lock().stack.last().cloned();
    let top = match top {
        Some(t) if t.kind == FrameKind::Action || t.kind == FrameKind::State => t,
        _ => return,
    };
    // Inside UNCHANGED, Tool.processUnchanged handles the exception at the
    // (last) variable.
    let mut node = top.node.clone();
    if let Some(ir) = &top.node.ir {
        if let IrKind::Unchanged(e) = &ir.kind {
            let spec = d.spec();
            let mut cur = e.clone();
            for _ in 0..16 {
                let next = match &cur.kind {
                    IrKind::Tuple(items) if !items.is_empty() => items[items.len() - 1].clone(),
                    IrKind::Call(id, a) if a.is_empty() => {
                        match spec.as_ref().and_then(|s| s.ops[*id].body.clone()) {
                            Some(b) => b,
                            None => break,
                        }
                    }
                    _ => break,
                };
                cur = next;
            }
            node = d.node_of(&cur);
        }
    }
    let mut f = d.make_frame(
        top.kind,
        node,
        top.node.ir.as_ref(),
        &top.env,
        true,
        Some(Exc {
            msg: msg.to_string(),
            invariant: true,
        }),
    );
    f.state = match TL.with(|t| t.succ.borrow().clone()) {
        Some(s) if top.kind == FrameKind::Action => Some(s),
        _ => top.state.clone(),
    };
    f.act = top.act.clone();
    let halt = d.lock().halt_inv;
    let _ = d.push_frame_and_halt(halt, f, msg);
    d.pop_frame_any();
}

/// The next-states frame of [`next_states_begin`].
pub struct NextStatesGuard {
    d: Option<Arc<Debugger>>,
    uid: u64,
    old: Option<usize>,
}

/// `pushNextStatesFrame`: before the successors of `cur` are generated.
pub fn next_states_begin(cur: &Arc<Snap>) -> NextStatesGuard {
    let d = match tl_debugger() {
        Some(d) => d,
        None => {
            return NextStatesGuard {
                d: None,
                uid: 0,
                old: None,
            }
        }
    };
    let info = d.spec_info();
    let node = info
        .as_ref()
        .and_then(|i| i.next.clone())
        .unwrap_or_else(|| Node::at("", Default::default()));
    let mut frame = d.make_frame(
        FrameKind::NextStates,
        node.clone(),
        None,
        &Env::empty(),
        true,
        None,
    );
    // TLCNextStatesStackFrame: setName(node.toString()).
    frame.name = Some(node.location());
    frame.state = Some(cur.clone());
    let uid = {
        let mut g = d.lock();
        let uid = Debugger::uid(&mut g);
        frame.uid = uid;
        g.stack.push(frame);
        uid
    };
    let old = TL.with(|t| t.collect.replace(Some(uid as usize)));
    NextStatesGuard {
        d: Some(d),
        uid,
        old,
    }
}

impl Drop for NextStatesGuard {
    /// `popNextStatesFrame`: halt on the spec breakpoint (after Next).
    fn drop(&mut self) {
        let d = match self.d.take() {
            Some(d) => d,
            None => return,
        };
        TL.with(|t| t.collect.set(self.old));
        let uid = self.uid;
        let mut g = d.lock();
        if let Some(i) = g.stack.iter().rposition(|f| f.uid == uid) {
            let halt = g.halt_spec.is_some() && {
                let bp = g.halt_spec.clone().unwrap();
                if bp.cond_expr.is_some() {
                    fill_ctx(&mut g);
                }
                d.frame_matches(&g, i, &bp)
            };
            if halt {
                let _ = d.halt_execution(g, i);
            } else {
                drop(g);
            }
            let mut g = d.lock();
            if let Some(i) = g.stack.iter().rposition(|f| f.uid == uid) {
                g.stack.truncate(i);
            }
        }
    }
}

/// `WrapperStateFunctor.addElement`: a frame for the completed initial
/// state (the top frame's node), then `f`.
pub fn init_state_frame<R>(st: &[Option<Value>], f: impl FnOnce() -> R) -> R {
    let d = match tl_debugger() {
        Some(d) => d,
        None => return f(),
    };
    let top = d.lock().stack.last().cloned();
    let top = match top {
        Some(t) => t,
        None => return f(),
    };
    let mut frame = d.make_frame(
        FrameKind::State,
        top.node.clone(),
        top.node.ir.as_ref(),
        &top.env,
        true,
        None,
    );
    // The completed initial state is a copy with the initial predicate's
    // action (`ps.copy().setAction(acts.getAction())`); the invariants and
    // constraints are checked on it.
    let mut succ = None;
    if d.need_states.load(Relaxed) {
        let action = init_act_info();
        let snap = Arc::new(Snap {
            vals: Arc::new(st.to_vec()),
            level: 1,
            action,
            pred: None,
        });
        frame.state = Some(snap.clone());
        succ = Some(snap);
    }
    let uid = d.push_frame(frame).ok();
    let old = succ
        .is_some()
        .then(|| TL.with(|t| t.succ.replace(succ.clone())));
    let r = f();
    if let Some(old) = old {
        TL.with(|t| *t.succ.borrow_mut() = old);
    }
    if let Some(uid) = uid {
        let _ = d.pop_frame(uid, None);
    }
    r
}

/// The action of the initial states (the last initial predicate).
pub fn init_act_info() -> Option<Arc<ActInfo>> {
    let node = instance()?.spec_info()?.init_action?;
    Some(Arc::new(ActInfo {
        label: crate::checker::init_label(),
        node,
        env: None,
        ctx: vec![],
    }))
}

/// `markAssumptionViolatedFrame`: halt (if `haltInv`) on a false ASSUME.
pub fn assumption_violated(ir: &IrRef) {
    let d = match tl_debugger() {
        Some(d) => d,
        None => return,
    };
    let node = d.node_of(ir);
    let f = d.make_frame(FrameKind::Plain, node, Some(ir), &Env::empty(), false, None);
    let mut g = d.lock();
    let uid = Debugger::uid(&mut g);
    let mut f = f;
    f.uid = uid;
    g.stack.push(f);
    if g.halt_inv {
        let i = g.stack.len() - 1;
        let _ = d.halt_execution(g, i);
        g = d.lock();
    }
    if let Some(i) = g.stack.iter().rposition(|f| f.uid == uid) {
        g.stack.truncate(i);
    }
}

/// `markInvariantViolatedFrame`: a successor violates an invariant
/// (simulation, which halts on violations).
pub fn invariant_violated(ir: &IrRef, s: Option<Arc<Snap>>, t: Arc<Snap>, msg: &str) {
    let d = match tl_debugger() {
        Some(d) => d,
        None => return,
    };
    let node = d.node_of(ir);
    let mut f = d.make_frame(
        FrameKind::Action,
        node,
        Some(ir),
        &Env::empty(),
        true,
        Some(Exc {
            msg: msg.to_string(),
            invariant: true,
        }),
    );
    let mut t = (*t).clone();
    if t.pred.is_none() {
        t.pred = s;
    }
    f.state = Some(Arc::new(t));
    let halt = d.lock().halt_inv;
    let _ = d.push_frame_and_halt(halt, f, msg);
    d.pop_frame_any();
}

// ------------------------------------------------------------- requests

/// `getExceptionBreakpointFilters()`.
fn exception_filters(g: &Inner, info: Option<&SpecInfo>) -> Json {
    let mut v = vec![];
    let workers = info.map(|i| i.workers).unwrap_or(1);
    if workers > 1 {
        v.push(Json::Obj(vec![
            ("filter".into(), Json::str("MultiWorkerWarningFilter")),
            ("label".into(), Json::str("\u{26a0}\u{fe0f}  MULTIPLE WORKER WARNING: Breakpoints only fire for one worker (use -workers 1)")),
            ("description".into(), Json::str("The debugger only attaches to one worker thread. With multiple workers, the breakpoints in this list will only fire if they occur in the attached worker. Breakpoint triggers in other workers will be missed. To consistently catch all breakpoint triggers, restart TLC with -workers 1.")),
            ("default".into(), Json::Bool(false)),
            ("supportsCondition".into(), Json::Bool(false)),
        ]));
    }
    v.push(Json::Obj(vec![
        ("filter".into(), Json::str("ExceptionBreakpointsFilter")),
        ("label".into(), Json::str("Halt (break) on exceptions")),
        (
            "description".into(),
            Json::str("TLC will halt when it encounters a silly expression"),
        ),
        ("default".into(), Json::Bool(g.halt_exp)),
    ]));
    v.push(Json::Obj(vec![
        ("filter".into(), Json::str("UnsatisfiedBreakpointsFilter")),
        ("label".into(), Json::str("Halt (break) on unsatisfied")),
        (
            "description".into(),
            Json::str(
                "TLC will halt when a successor state does not satisfy the next-state relation.",
            ),
        ),
        ("default".into(), Json::Bool(g.halt_unsat.is_some())),
        ("supportsCondition".into(), Json::Bool(true)),
        (
            "conditionDescription".into(),
            Json::str("A constant, state, or action level formula"),
        ),
    ]));
    v.push(Json::Obj(vec![
        ("filter".into(), Json::str("SpecBreakpointsFilter")),
        (
            "label".into(),
            Json::str("Halt (break) after Init and Next"),
        ),
        (
            "description".into(),
            Json::str("TLC will halt after initial- and next-states have been generated."),
        ),
        ("default".into(), Json::Bool(g.halt_spec.is_some())),
        ("supportsCondition".into(), Json::Bool(true)),
        (
            "conditionDescription".into(),
            Json::str(
                "Init: constant or state formula. Next: constant, state, or action-level formula.",
            ),
        ),
    ]));
    if info.map(|i| i.simulate).unwrap_or(false) {
        v.push(Json::Obj(vec![
            ("filter".into(), Json::str("InvariantBreakpointsFilter")),
            ("label".into(), Json::str("Halt (break) on violations")),
            (
                "description".into(),
                Json::str("TLC will halt when an invariant is violated."),
            ),
            ("default".into(), Json::Bool(g.halt_inv)),
        ]));
    }
    Json::Arr(v)
}

impl Debugger {
    /// `initialize`: the capabilities (`TLCCapabilities`).
    pub fn initialize(self: &Arc<Self>) -> Json {
        let info = self.spec_info();
        let g = self.lock();
        let sim = info.as_ref().map(|i| i.simulate).unwrap_or(false);
        let f = exception_filters(&g, info.as_ref());
        let b = |x: bool| Json::Bool(x);
        Json::Obj(vec![
            ("supportsGotoState".into(), b(sim)),
            ("supportsFunctionBreakpoints".into(), b(false)),
            ("supportsConditionalBreakpoints".into(), b(true)),
            ("supportsHitConditionalBreakpoints".into(), b(true)),
            ("supportsEvaluateForHovers".into(), b(true)),
            ("exceptionBreakpointFilters".into(), f),
            ("supportsStepBack".into(), b(true)),
            ("supportsGotoTargetsRequest".into(), b(false)),
            ("supportsValueFormattingOptions".into(), b(false)),
            ("supportsExceptionInfoRequest".into(), b(false)),
            ("supportsLogPoints".into(), b(false)),
            ("supportsTerminateRequest".into(), b(true)),
            ("supportsDataBreakpoints".into(), b(false)),
            ("supportsDisassembleRequest".into(), b(false)),
            ("supportsClipboardContext".into(), b(true)),
            ("supportsSteppingGranularity".into(), b(false)),
            ("supportsInstructionBreakpoints".into(), b(false)),
            ("supportsExceptionFilterOptions".into(), b(true)),
        ])
    }

    /// `launch` (`AttachingDebugger`): `initialized`, the buffered output, the
    /// multi-worker warning and a `stopped` event.
    pub fn launch(self: &Arc<Self>) {
        self.send("initialized", None);
        let buf = std::mem::take(&mut *self.buffer.lock().unwrap_or_else(|e| e.into_inner()));
        if !buf.is_empty() {
            self.send(
                "output",
                Some(Json::Obj(vec![("output".into(), Json::str(buf))])),
            );
        }
        let workers = self.spec_info().map(|i| i.workers).unwrap_or(1);
        if workers > 1 {
            self.send(
                "output",
                Some(Json::Obj(vec![
                    ("category".into(), Json::str("console")),
                    ("output".into(), Json::str(format!("Warning: TLC is running with {} workers, but the debugger only attaches to one worker. Breakpoints will only fire if they occur in the attached worker. Breakpoint triggers in other workers will be missed. Consider using -workers 1 for debugging.\n", workers))),
                ])),
            );
        }
        self.send(
            "stopped",
            Some(Json::Obj(vec![
                ("reason".into(), Json::str("")),
                ("threadId".into(), Json::int(0)),
            ])),
        );
    }

    /// `setExceptionBreakpoints(filterOptions)`.
    pub fn set_exception_breakpoints(self: &Arc<Self>, filters: Vec<(String, Option<String>)>) {
        let spec_bp = filters
            .iter()
            .find(|(f, _)| f == "SpecBreakpointsFilter")
            .map(|(_, c)| self.null_loc_breakpoint(c.as_deref()));
        let unsat_bp = filters
            .iter()
            .find(|(f, _)| f == "UnsatisfiedBreakpointsFilter")
            .map(|(_, c)| self.null_loc_breakpoint(c.as_deref()));
        self.call(move |_, g| {
            g.halt_exp = filters
                .iter()
                .any(|(f, _)| f == "ExceptionBreakpointsFilter");
            g.halt_inv = filters
                .iter()
                .any(|(f, _)| f == "InvariantBreakpointsFilter");
            g.halt_spec = spec_bp;
            g.halt_unsat = unsat_bp;
        })
    }

    /// `new TLCSourceBreakpoint(processor, condition or "TRUE")`.
    fn null_loc_breakpoint(&self, cond: Option<&str>) -> Breakpoint {
        let c = match cond {
            Some(c) if !c.trim().is_empty() => c.to_string(),
            _ => "TRUE".to_string(),
        };
        let (cond_expr, cond_error) = match self.compile_expr(&c, None) {
            Ok(e) => (Some(e), None),
            Err(m) => (None, Some(m)),
        };
        Breakpoint {
            line: 0,
            column: None,
            hits: 0,
            hit_condition: None,
            condition: Some(c),
            null_loc: true,
            cond_expr,
            cond_error,
        }
    }

    fn compile_expr(&self, text: &str, at: Option<&Node>) -> Result<Arc<expr::DebugExpr>, String> {
        let info = self.spec_info().ok_or_else(|| "no spec".to_string())?;
        expr::compile(&info, text, at).map(Arc::new)
    }

    /// `setBreakpoints(source, breakpoints)`.
    pub fn set_breakpoints(
        self: &Arc<Self>,
        source_name: &str,
        bps: Option<Vec<SourceBreakpoint>>,
    ) -> Option<Vec<BreakpointResult>> {
        let module = source_name
            .strip_suffix(".tla")
            .unwrap_or(source_name)
            .to_string();
        let bps = match bps {
            Some(b) if !b.is_empty() => b,
            _ => {
                self.call(move |_, g| {
                    if let Some((_, v)) = g.breakpoints.iter_mut().find(|(m, _)| *m == module) {
                        v.clear();
                    }
                });
                return None;
            }
        };
        let info = self.spec_info();
        let mut out = vec![];
        let mut list = vec![];
        for (j, sbp) in bps.iter().enumerate() {
            let column = sbp.column;
            let col = column.unwrap_or(1);
            // new Location(module, line + 1, column, line, column + 1)
            let loc_node = Node::at(
                &module,
                tla_front::ast::Span {
                    line: (sbp.line + 1) as u32,
                    col: col as u32,
                    end_line: sbp.line as u32,
                    end_col: (col + 2) as u32,
                },
            );
            let hits = sbp
                .hit_condition
                .as_deref()
                .and_then(|h| h.parse::<i32>().ok())
                .unwrap_or(0) as i64;
            let (cond_expr, cond_error) = match &sbp.condition {
                Some(c) if !c.trim().is_empty() => match self.compile_expr(c, Some(&loc_node)) {
                    Ok(e) => (Some(e), None),
                    Err(m) => (None, Some(m)),
                },
                _ => (None, None),
            };
            let bp = Breakpoint {
                line: sbp.line,
                column,
                hits,
                hit_condition: sbp.hit_condition.clone(),
                condition: sbp.condition.clone(),
                null_loc: false,
                cond_expr,
                cond_error: cond_error.clone(),
            };
            let module_known = info
                .as_ref()
                .map(|i| i.spec.module_names.iter().any(|m| *m == module))
                .unwrap_or(false);
            let mut verified = !module_known || expr::verify_line(info.as_ref(), &module, sbp.line);
            let mut message = None;
            let in_next = info
                .as_ref()
                .and_then(|i| i.next.as_ref())
                .is_some_and(|n| *n.module == *module && location_includes(n, sbp.line, col));
            if in_next && hits > 0 {
                verified = false;
                message = Some("A Next breakpoint does not support a hit condition.".to_string());
            }
            if module_known && sbp.condition.as_deref().is_some_and(|c| !c.is_empty()) {
                if let Some(m) = &cond_error {
                    verified = false;
                    message = Some(m.clone());
                }
            }
            out.push(BreakpointResult {
                id: j as i64,
                verified,
                message,
                line: sbp.line,
                column,
            });
            list.push(bp);
        }
        self.call(
            move |_, g| match g.breakpoints.iter_mut().find(|(m, _)| *m == module) {
                Some((_, v)) => *v = list,
                None => g.breakpoints.push((module, list)),
            },
        );
        Some(out)
    }

    /// Remove every breakpoint (tests: `unsetBreakpoints`).
    pub fn breakpoint_modules(self: &Arc<Self>) -> Vec<String> {
        self.call(|_, g| g.breakpoints.iter().map(|(m, _)| m.clone()).collect())
    }

    /// `stackTrace(startFrame, levels)`: the frames (top first) and the
    /// total number of frames.
    pub fn stack_trace(
        self: &Arc<Self>,
        start: Option<i64>,
        levels: Option<i64>,
    ) -> (Vec<Frame>, i64) {
        self.call(move |d, g| d.stack_trace_inner(g, start, levels))
    }

    fn stack_trace_inner(
        &self,
        g: &mut Inner,
        start: Option<i64>,
        levels: Option<i64>,
    ) -> (Vec<Frame>, i64) {
        if !g.halted {
            return (vec![], 0);
        }
        if g.synthetic.is_empty() {
            if let Some(top) = g.stack.last() {
                if top.kind.is_state() {
                    let top = top.clone();
                    g.synthetic = self.trace_frames(g, &top);
                }
            }
        }
        let mut all: Vec<Frame> = g.stack.iter().rev().cloned().collect();
        all.extend(g.synthetic.iter().cloned());
        let total = all.len() as i64;
        let mut from = 0i64;
        if let Some(req) = start {
            if req < 0 || total - 1 < req {
                return (vec![], 0);
            }
            from = req;
        }
        let mut to = total;
        if let Some(req) = levels {
            if req > 0 && from + req < to {
                to = from + req;
            }
        }
        (all[from as usize..to as usize].to_vec(), total)
    }

    /// `TLCStateStackFrame.getTraceAsStackFrames()`.
    fn trace_frames(&self, g: &mut Inner, top: &Frame) -> Vec<Frame> {
        let spec = match self.spec() {
            Some(s) => s,
            None => return vec![],
        };
        let s = match top.s() {
            Some(s) => s,
            None => return vec![],
        };
        let mut trace = match self.trace_of(&spec, &s, true) {
            Some(t) => t,
            None => return vec![],
        };
        let simulate = self.spec_info().map(|i| i.simulate).unwrap_or(false);
        if !simulate && !s.is_initial() {
            // getTraceAsStackFrames: the states up to s; s itself only for
            // the next-states frame (addT).
            trace.truncate(s.level.max(0) as usize);
            if top.kind != FrameKind::NextStates && trace.len() as i64 == s.level {
                trace.pop();
            }
        }
        let width = trace.len().to_string().len();
        let mut frames = vec![];
        let mut successor = s.clone();
        for ts in trace.iter().rev() {
            let snap = Arc::new(Snap {
                vals: Arc::new(ts.vals.clone()),
                level: ts.level,
                action: None,
                pred: None,
            });
            let uid = Self::uid(g);
            let mut f = Frame::new(
                &mut g.rnd,
                uid,
                FrameKind::Synthetic,
                ts.node.clone(),
                false,
                vec![],
                Env::empty(),
                None,
            );
            f.name = Some(format!("{:0width$}: {}", ts.level, ts.info, width = width));
            f.ctx = ts.ctx.clone();
            f.state = Some(snap.clone());
            f.successor = Some(successor.clone());
            successor = snap;
            frames.push(f);
        }
        frames
    }

    /// The trace from an initial state to `s` (incl. `s` if it is
    /// completely assigned).
    pub fn trace_of(
        &self,
        spec: &Arc<Spec>,
        s: &Arc<Snap>,
        include_partial_self: bool,
    ) -> Option<Vec<TraceState>> {
        let _ = include_partial_self;
        let simulate = self.spec_info().map(|i| i.simulate).unwrap_or(false);
        if simulate {
            // Simulator.getUncompressedTrace(s): s and its predecessors.
            let mut tr = crate::simulate::debug_trace(spec, s).unwrap_or_default();
            // A copy of a state of the behavior without its action (e.g. the
            // states of the error trace the ALIAS is evaluated on).
            let known = if s.action.is_none() && s.level >= 1 {
                tr.get((s.level - 1) as usize)
                    .filter(|ts| {
                        ts.vals.len() == s.vals.len()
                            && ts
                                .vals
                                .iter()
                                .zip(s.vals.iter())
                                .all(|(a, b)| match (a, b) {
                                    (Some(a), Some(b)) => a.equals(b).unwrap_or(false),
                                    _ => false,
                                })
                    })
                    .cloned()
            } else {
                None
            };
            tr.truncate((s.level - 1).max(0) as usize);
            if let Some(k) = known {
                tr.push(k);
                return Some(tr);
            }
            {
                // A state without an action: TLCStateInfo "<Initial predicate>"
                // and Action.UNKNOWN's location.
                let (info, node) = match &s.action {
                    Some(a) => (a.label.clone(), a.node.clone()),
                    None => ("<Initial predicate>".to_string(), unknown_node()),
                };
                tr.push(TraceState {
                    vals: s.vals.to_vec(),
                    level: s.level,
                    info,
                    node,
                    ctx: s.action.as_ref().map(|a| a.ctx.clone()).unwrap_or_default(),
                });
            }
            return Some(tr);
        }
        if s.is_initial() {
            if s.all_assigned() {
                // new TLCStateInfo(t): a state without an action (one being
                // generated) has Action.UNKNOWN's location.
                let (info, node) = match &s.action {
                    Some(a) => (a.label.clone(), a.node.clone()),
                    None => ("<Initial predicate>".to_string(), unknown_node()),
                };
                return Some(vec![TraceState {
                    vals: s.vals.to_vec(),
                    level: 1,
                    info,
                    node,
                    ctx: vec![],
                }]);
            }
            return Some(vec![]);
        }
        crate::checker::debug_trace(s)
    }

    /// `scopes(frameId)`.
    pub fn scopes(self: &Arc<Self>, frame_id: i64) -> Option<Vec<Scope>> {
        self.call(move |d, g| {
            fill_ctx(g);
            let i = g.stack.iter().rposition(|f| f.id as i64 == frame_id);
            match i {
                Some(i) => Some(d.frame_scopes(g, i, false)),
                None => g
                    .synthetic
                    .iter()
                    .position(|f| f.id as i64 == frame_id)
                    .map(|i| d.frame_scopes(g, i, true)),
            }
        })
    }

    fn frame_scopes(&self, g: &Inner, i: usize, synthetic: bool) -> Vec<Scope> {
        let f = if synthetic {
            &g.synthetic[i]
        } else {
            &g.stack[i]
        };
        let info = self.spec_info();
        let mut scopes = vec![];
        if !f.ctx.is_empty() {
            scopes.push(Scope {
                name: SCOPE_CONTEXT.into(),
                hint: None,
                variables_reference: f.ctxt_id,
            });
        }
        if info.as_ref().is_some_and(|i| !i.constants.is_empty()) {
            scopes.push(Scope {
                name: SCOPE_CONSTANTS.into(),
                hint: Some("registers"),
                variables_reference: f.constants_id(),
            });
        }
        // hasStackVariables: this frame or an ancestor has a value.
        let has_stack = if synthetic {
            f.value.is_some()
        } else {
            let mut j = i;
            let mut found = g.stack[j].value.is_some();
            while !found && g.stack[j].has_parent && j > 0 {
                j -= 1;
                found = g.stack[j].value.is_some();
            }
            found
        };
        if has_stack {
            scopes.push(Scope {
                name: SCOPE_STACK.into(),
                hint: None,
                variables_reference: f.stack_id(),
            });
        }
        match f.kind {
            FrameKind::InitStates => scopes.push(Scope {
                name: SCOPE_INITIALS.into(),
                hint: None,
                variables_reference: f.state_id,
            }),
            k if k.is_state() => {
                let has_scope = k != FrameKind::NextStates || !f.states.is_empty();
                if has_scope {
                    scopes.push(Scope {
                        name: match k {
                            FrameKind::Action => SCOPE_ACTION,
                            FrameKind::NextStates => SCOPE_SUCCESSORS,
                            _ => SCOPE_STATE,
                        }
                        .into(),
                        hint: None,
                        variables_reference: f.state_id,
                    });
                }
                scopes.push(Scope {
                    name: SCOPE_TRACE.into(),
                    hint: None,
                    variables_reference: f.state_id.wrapping_add(1),
                });
            }
            _ => {}
        }
        scopes
    }

    /// `variables(variablesReference)`: the variables of every frame.
    pub fn variables(self: &Arc<Self>, vr: i64) -> Vec<DebugVar> {
        self.call(move |d, g| {
            fill_ctx(g);
            let mut out = vec![];
            for i in (0..g.stack.len()).rev() {
                out.extend(d.frame_variables(g, i, false, vr as i32));
            }
            for i in 0..g.synthetic.len() {
                out.extend(d.frame_variables(g, i, true, vr as i32));
            }
            out
        })
    }

    /// The variables of frame `i` for `vr` (`TLCStackFrame.getVariables`).
    pub fn frame_variables(
        &self,
        g: &mut Inner,
        i: usize,
        synthetic: bool,
        vr: i32,
    ) -> Vec<DebugVar> {
        let spec = match self.spec() {
            Some(s) => s,
            None => return vec![],
        };
        let info = self.spec_info();
        let mut rnd = std::mem::take(&mut g.rnd);
        let r =
            without(|| self.frame_variables0(g, &spec, info.as_ref(), i, synthetic, vr, &mut rnd));
        g.rnd = rnd;
        r
    }

    #[allow(clippy::too_many_arguments)]
    fn frame_variables0(
        &self,
        g: &mut Inner,
        spec: &Arc<Spec>,
        info: Option<&SpecInfo>,
        i: usize,
        synthetic: bool,
        vr: i32,
        rnd: &mut Rnd,
    ) -> Vec<DebugVar> {
        // Stack variables need the ancestors.
        let stack_vars = {
            let f = if synthetic {
                &g.synthetic[i]
            } else {
                &g.stack[i]
            };
            if f.stack_id() == vr {
                let mut chain = vec![];
                if synthetic {
                    chain.push(f.clone());
                } else {
                    let mut j = i;
                    chain.push(g.stack[j].clone());
                    while g.stack[j].has_parent && j > 0 {
                        j -= 1;
                        chain.push(g.stack[j].clone());
                    }
                }
                Some(chain)
            } else {
                None
            }
        };
        let f: &mut Frame = if synthetic {
            &mut g.synthetic[i]
        } else {
            &mut g.stack[i]
        };
        // State-ish scopes first (TLCStateStackFrame & co. override).
        if f.kind.is_state() || f.kind == FrameKind::InitStates {
            if vr == f.state_id {
                return state_scope_vars(spec, f, rnd);
            }
            if vr == f.state_id.wrapping_add(1) && f.kind.is_state() {
                return self.trace_vars(spec, f, rnd);
            }
        }
        let mut vars = vec![];
        if let Some(n) = f.nested.get(&vr).cloned() {
            for d in n.nested(rnd) {
                f.nested.insert(d.variables_reference, d.clone());
                vars.push(d);
            }
        }
        if let Some(cs) = f.nested_consts.get(&vr).cloned() {
            for c in &cs {
                f.nested.insert(c.variables_reference, c.clone());
                for d in c.nested(rnd) {
                    f.nested.insert(d.variables_reference, d);
                }
            }
            vars.extend(cs);
        }
        if f.ctxt_id == vr {
            let entries = f.ctx.clone();
            let fc = f.clone();
            for e in entries {
                match frame::unlazy(spec, &fc, &e.val) {
                    // An operator argument (a SemanticNode in Java's
                    // context): its human-readable image.
                    Ok(Value::Op(o)) if o.source().is_some() => {
                        let (lambda, m, sp) = o.source().unwrap();
                        let module = spec
                            .module_names
                            .get(m as usize)
                            .cloned()
                            .unwrap_or_default();
                        let img = if lambda {
                            Some(Node::at(&module, sp).location())
                        } else {
                            expr::def_image(&module, sp)
                        };
                        vars.push(DebugVar::plain(e.name.clone(), img.unwrap_or_default()));
                    }
                    Ok(v) => {
                        let dv = DebugVar::new(e.name.clone()).with_value(&v, rnd);
                        f.nested.insert(dv.variables_reference, dv.clone());
                        vars.push(dv);
                    }
                    Err(m) => {
                        if let CtxVal::Node(loc) = &e.val {
                            vars.push(DebugVar::plain(e.name.clone(), loc.clone()));
                        } else {
                            let mut v = DebugVar::plain(e.name.clone(), "");
                            v.type_ = Some(m);
                            vars.push(v);
                        }
                    }
                }
            }
        } else if f.constants_id() == vr {
            if let Some(info) = info {
                if info.constants.len() == 1 {
                    for (n, v) in &info.constants[0].2 {
                        let dv = DebugVar::new(n.clone()).with_value(v, rnd);
                        f.nested.insert(dv.variables_reference, dv.clone());
                        vars.push(dv);
                    }
                } else {
                    for (m, label, cs) in &info.constants {
                        let mut v = DebugVar::plain(m.clone(), label.clone());
                        v.variables_reference = rnd.next_ref();
                        let l: Vec<DebugVar> = cs
                            .iter()
                            .map(|(n, val)| DebugVar::new(n.clone()).with_value(val, rnd))
                            .collect();
                        f.nested_consts.insert(v.variables_reference, l);
                        vars.push(v);
                    }
                }
            }
        } else if let Some(chain) = stack_vars {
            let mut out: Vec<DebugVar> = vec![];
            for fr in chain {
                if let Some(v) = &fr.value {
                    // getHumanReadableImage() of the node's syntax tree.
                    let name = expr::human_image(&fr.node.module, fr.node.span)
                        .unwrap_or_else(|| fr.node.location());
                    let dv = DebugVar::new(name).with_value(v, rnd);
                    if !out.iter().any(|o| o.name == dv.name && o.value == dv.value) {
                        f.nested.insert(dv.variables_reference, dv.clone());
                        out.push(dv);
                    }
                }
            }
            return out;
        }
        var::sorted_distinct(vars)
    }

    /// `TLCStateStackFrame.getVariables(stateId + 1)`: the trace.
    fn trace_vars(&self, spec: &Arc<Spec>, f: &mut Frame, rnd: &mut Rnd) -> Vec<DebugVar> {
        let t = match f.t() {
            Some(t) => t,
            None => return vec![],
        };
        let not_eval = var::not_eval();
        let label = |s: &Snap| -> String {
            match &s.action {
                Some(a) => a.label.clone(),
                None => "<???>".to_string(),
            }
        };
        if t.is_initial() {
            let name = format!(
                "1: {}",
                match &t.action {
                    Some(a) => a.label.clone(),
                    None => "<Initial predicate>".into(),
                }
            );
            let v = state_var(
                spec,
                f,
                &frame::state_record(spec, &t, Some(&not_eval)),
                name,
                rnd,
            );
            return vec![v];
        }
        let mut out = vec![];
        let add_t = f.kind == FrameKind::NextStates;
        let simulate = self.spec_info().map(|i| i.simulate).unwrap_or(false);
        if add_t && !(simulate && f.kind == FrameKind::NextStates) {
            let r = frame::state_record(spec, &t, Some(&not_eval));
            out.push(state_var(
                spec,
                f,
                &r,
                format!("{}: {}", t.level, label(&t)),
                rnd,
            ));
        }
        // Walk the predecessors kept in the snapshots.
        let mut last = t.clone();
        let mut s = t.pred.clone();
        let prefix_from: Option<Arc<Snap>>;
        if simulate {
            prefix_from = Some(t.clone());
        } else {
            while let Some(cur) = s {
                if cur.is_initial() {
                    let name = format!(
                        "1: {}",
                        match &cur.action {
                            Some(a) => a.label.clone(),
                            None => "<Initial predicate>".into(),
                        }
                    );
                    let r = frame::state_record(spec, &cur, Some(&not_eval));
                    out.push(state_var(spec, f, &r, name, rnd));
                    return out;
                }
                let r = frame::state_record(spec, &cur, Some(&not_eval));
                out.push(state_var(
                    spec,
                    f,
                    &r,
                    format!("{}: {}", cur.level, label(&cur)),
                    rnd,
                ));
                last = cur.clone();
                s = cur.pred.clone();
            }
            prefix_from = Some(last);
        }
        let from = prefix_from.unwrap();
        let prefix: Vec<TraceState> = if simulate {
            crate::simulate::debug_trace(spec, &from)
                .unwrap_or_default()
                .into_iter()
                .collect()
        } else {
            // getTraceInfo(last): the states before `last`.
            // getTraceInfo(last): the states before `last`.
            let mut tr = crate::checker::debug_trace(&from).unwrap_or_default();
            tr.truncate((from.level - 1).max(0) as usize);
            tr
        };
        let width = prefix.len().to_string().len();
        for ts in prefix.iter().rev() {
            let snap = Snap {
                vals: Arc::new(ts.vals.clone()),
                level: ts.level,
                action: None,
                pred: None,
            };
            let r = frame::state_record(spec, &snap, None);
            let name = if simulate && f.kind == FrameKind::NextStates {
                format!("{:0width$}: {}", ts.level, ts.info, width = width)
            } else {
                format!("{}: {}", ts.level, ts.info)
            };
            let v = state_var(spec, f, &r, name, rnd);
            if simulate && f.kind == FrameKind::NextStates {
                f.id_to_state.insert(v.variables_reference, Arc::new(snap));
            }
            out.push(v);
        }
        out
    }

    /// `evaluate(args)`.
    pub fn evaluate(
        self: &Arc<Self>,
        frame_id: i64,
        expression: String,
        context: Option<String>,
    ) -> EvalResult {
        self.call(move |d, g| {
            fill_ctx(g);
            d.evaluate_inner(g, frame_id, &expression, context.as_deref())
        })
    }

    fn evaluate_inner(
        &self,
        g: &mut Inner,
        frame_id: i64,
        expression: &str,
        context: Option<&str>,
    ) -> EvalResult {
        let find = |g: &Inner| -> Option<(usize, bool)> {
            g.stack
                .iter()
                .position(|f| f.id as i64 == frame_id)
                .map(|i| (i, false))
                .or_else(|| {
                    g.synthetic
                        .iter()
                        .position(|f| f.id as i64 == frame_id)
                        .map(|i| (i, true))
                })
        };
        match context {
            Some("hover") if expression.starts_with("tlaplus://") => match find(g) {
                Some((i, syn)) => self.hover(g, i, syn, expression),
                None => EvalResult::default(),
            },
            Some("repl") | Some("clipboard") | Some("watch") => match find(g) {
                Some((i, syn)) => self.repl(g, i, syn, expression),
                None => EvalResult::default(),
            },
            Some("variables") => EvalResult {
                result: Some(expression.to_string()),
                ..Default::default()
            },
            _ => EvalResult::default(),
        }
    }

    /// `TLCStackFrame.evaluate(expression)`.
    fn repl(&self, g: &mut Inner, i: usize, syn: bool, expression: &str) -> EvalResult {
        let spec = match self.spec() {
            Some(s) => s,
            None => return EvalResult::default(),
        };
        let f = if syn {
            g.synthetic[i].clone()
        } else {
            g.stack[i].clone()
        };
        let mut rnd = std::mem::take(&mut g.rnd);
        let r = match self.compile_expr(expression, Some(&f.node)) {
            Ok(e) => {
                let v = without(|| e.eval_repl(&spec, &f));
                match v {
                    Ok(v) => {
                        let dv = DebugVar::new(e.name.clone()).with_value(&v, &mut rnd);
                        // getVariable(..) registers the variable with the frame
                        // (its nested values can be expanded).
                        let fr = if syn {
                            &mut g.synthetic[i]
                        } else {
                            &mut g.stack[i]
                        };
                        fr.nested.insert(dv.variables_reference, dv.clone());
                        EvalResult {
                            result: dv.value.clone(),
                            type_: None,
                            variables_reference: dv.variables_reference,
                        }
                    }
                    Err(m) => {
                        let dv = DebugVar::new(expression).with_value(&Value::str(&m), &mut rnd);
                        EvalResult {
                            result: dv.value.clone(),
                            type_: None,
                            variables_reference: dv.variables_reference,
                        }
                    }
                }
            }
            Err(m) => {
                let dv = DebugVar::new(expression).with_value(&Value::str(&m), &mut rnd);
                EvalResult {
                    result: dv.value.clone(),
                    type_: None,
                    variables_reference: dv.variables_reference,
                }
            }
        };
        g.rnd = rnd;
        r
    }

    /// `TLCStackFrame.get(EvaluateArguments)` (hover).
    fn hover(&self, g: &mut Inner, i: usize, syn: bool, uri: &str) -> EvalResult {
        let spec = match self.spec() {
            Some(s) => s,
            None => return EvalResult::default(),
        };
        let info = self.spec_info();
        let f = if syn {
            g.synthetic[i].clone()
        } else {
            g.stack[i].clone()
        };
        let mut rnd = std::mem::take(&mut g.rnd);
        let r = without(|| expr::hover(&spec, info.as_ref(), &f, uri, &mut rnd));
        g.rnd = rnd;
        r
    }

    pub fn threads(&self) -> Json {
        Json::Obj(vec![(
            "threads".into(),
            Json::Arr(vec![Json::Obj(vec![
                ("id".into(), Json::int(0)),
                ("name".into(), Json::str("worker")),
            ])]),
        )])
    }

    /// `continue_`.
    pub fn continue_(self: &Arc<Self>) {
        self.call(|d, g| {
            if let Some(top) = g.stack.last() {
                if handles(g, top) {
                    d.notify(g);
                    g.granularity = Granularity::Formula;
                    return;
                }
            }
            g.source_frame = None;
            g.step = Step::Continue;
            d.notify(g);
        })
    }

    /// `next` (step over).
    pub fn next(self: &Arc<Self>) {
        self.call(|d, g| {
            if let Some(top) = g.stack.last() {
                if handles(g, top) {
                    d.frame_step(g, StepKind::Over);
                    return;
                }
            }
            g.source_frame = g.stack.last().map(|f| f.uid);
            g.source_node = g.stack.last().map(|f| f.node.clone());
            g.step = Step::Over;
            d.notify(g);
        })
    }

    /// `stepIn`.
    pub fn step_in(self: &Arc<Self>) {
        self.call(|d, g| {
            if let Some(top) = g.stack.last() {
                if handles(g, top) {
                    d.frame_step(g, StepKind::In);
                    return;
                }
            }
            g.step = Step::In;
            d.notify(g);
        })
    }

    /// `stepOut`.
    pub fn step_out(self: &Arc<Self>) {
        self.call(|d, g| {
            if let Some(top) = g.stack.last() {
                if handles(g, top) {
                    d.frame_step(g, StepKind::Out);
                    return;
                }
                let n = g.stack.len();
                g.source_frame = if top.has_parent && n > 1 {
                    Some(g.stack[n - 2].uid)
                } else {
                    None
                };
                g.source_node = if top.has_parent && n > 1 {
                    Some(g.stack[n - 2].node.clone())
                } else {
                    None
                };
                g.step = Step::Out;
            }
            d.notify(g);
        })
    }

    /// `stepBack`.
    pub fn step_back(self: &Arc<Self>) {
        self.call(|d, g| {
            if let Some(top) = g.stack.last() {
                if handles(g, top) {
                    g.granularity = Granularity::Formula;
                    d.notify(g);
                    return;
                }
            }
            g.step = Step::Reset;
            d.notify(g);
        })
    }

    /// `reverseContinue`.
    pub fn reverse_continue(self: &Arc<Self>) {
        self.call(|d, g| {
            if let Some(top) = g.stack.last() {
                if handles(g, top) {
                    g.granularity = Granularity::Formula;
                    d.notify(g);
                    return;
                }
            }
            g.step = Step::ResetStart;
            d.notify(g);
        })
    }

    /// `pause`: only tells the client it stopped.
    pub fn pause(self: &Arc<Self>) {
        self.send(
            "stopped",
            Some(Json::Obj(vec![
                ("reason".into(), Json::str("pause")),
                ("threadId".into(), Json::int(0)),
            ])),
        );
    }

    /// `gotoState(variablesReference)`.
    pub fn goto_state(self: &Arc<Self>, vr: i64) {
        self.call(move |d, g| {
            if let Some(top) = g.stack.last() {
                if handles(g, top) {
                    let st = top.id_to_state.get(&(vr as i32)).cloned();
                    if let Some(st) = st {
                        crate::simulate::debug_set_element(st);
                    }
                    g.granularity = Granularity::Formula;
                    d.notify(g);
                    return;
                }
            }
            d.notify(g);
        })
    }

    /// The step requests of `TLCNextStatesStackFrame` /
    /// `TLCInitStatesStackFrame` (which select a state).
    fn frame_step(&self, g: &mut Inner, k: StepKind) {
        let top = g.stack.last().cloned().unwrap();
        if top.kind == FrameKind::NextStates {
            let spec = self.spec();
            let s = top.s();
            match k {
                StepKind::In | StepKind::Over => {
                    if let (Some(spec), Some(s)) = (spec, s) {
                        let base = s.to_tlc_string(&spec);
                        let dist = |t: &Arc<Snap>| hamming(&base, &t.to_tlc_string(&spec));
                        let pick = if k == StepKind::In {
                            top.states.iter().min_by_key(|t| dist(t))
                        } else {
                            top.states.iter().max_by_key(|t| dist(t))
                        };
                        if let Some(t) = pick {
                            crate::simulate::debug_set_element(t.clone());
                        }
                    }
                }
                StepKind::Out => match s.and_then(|s| s.pred.clone()) {
                    None => crate::simulate::debug_halt(),
                    Some(p) => crate::simulate::debug_set_element(p),
                },
            }
        }
        g.granularity = Granularity::Formula;
        self.notify(g);
    }

    /// `terminate`.
    pub fn terminate(self: &Arc<Self>) {
        crate::modules::request_stop();
        if self.client().is_some() {
            self.send("terminated", Some(Json::Obj(vec![])));
        }
        self.disconnect();
    }

    /// `disconnect`: clear all breakpoints and let TLC run to completion.
    pub fn disconnect(self: &Arc<Self>) {
        self.call(|d, g| {
            g.breakpoints.clear();
            g.source_frame = None;
            g.step = Step::Continue;
            g.halt_exp = false;
            g.halt_inv = false;
            g.halt_spec = None;
            g.halt_unsat = None;
            d.notify(g);
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StepKind {
    In,
    Over,
    Out,
}

/// `frame.handle(debugger)`.
fn handles(g: &Inner, f: &Frame) -> bool {
    match f.kind {
        FrameKind::NextStates => true,
        FrameKind::InitStates => g.stack.len() == 1,
        _ => false,
    }
}

// ------------------------------------------------------------- test API

impl Debugger {
    /// The frame with DAP id `id` (with its context).
    pub fn frame(self: &Arc<Self>, id: i64) -> Option<Frame> {
        self.call(move |_, g| {
            fill_ctx(g);
            g.stack
                .iter()
                .rev()
                .chain(g.synthetic.iter())
                .find(|f| f.id as i64 == id)
                .cloned()
        })
    }

    /// `TLCStackFrame.evaluate(expression)` of the frame with DAP id `id`.
    pub fn frame_evaluate(self: &Arc<Self>, id: i64, expression: Option<String>) -> EvalResult {
        let e = match expression {
            Some(e) => e,
            None => return EvalResult::default(),
        };
        self.evaluate(id, e, Some("repl".into()))
    }

    /// The top of the stack (`stack.peek()`).
    pub fn top(self: &Arc<Self>) -> Option<Frame> {
        self.call(|_, g| {
            fill_ctx(g);
            g.stack.last().cloned()
        })
    }

    /// `frame.getVariables(vr)` of the frame with DAP id `id`.
    pub fn frame_vars(self: &Arc<Self>, id: i64, vr: i32) -> Vec<DebugVar> {
        self.call(move |d, g| {
            fill_ctx(g);
            if let Some(i) = g.stack.iter().position(|f| f.id as i64 == id) {
                return d.frame_variables(g, i, false, vr);
            }
            if let Some(i) = g.synthetic.iter().position(|f| f.id as i64 == id) {
                return d.frame_variables(g, i, true, vr);
            }
            vec![]
        })
    }

    /// The scopes of the frame with DAP id `id`.
    pub fn frame_scopes_by_id(self: &Arc<Self>, id: i64) -> Vec<Scope> {
        self.scopes(id).unwrap_or_default()
    }

    /// The values of the frame's context (newest first), forced.
    pub fn ctx_values(self: &Arc<Self>, id: i64) -> Option<Vec<Result<Value, String>>> {
        let f = self.frame(id)?;
        let spec = self.spec()?;
        Some(without(|| {
            f.ctx
                .iter()
                .map(|e| frame::unlazy(&spec, &f, &e.val))
                .collect()
        }))
    }

    /// The spec's variables (`TLCState.Empty.getVars()`).
    pub fn vars(&self) -> Vec<String> {
        self.spec()
            .map(|s| s.vars.iter().map(|v| v.to_string()).collect())
            .unwrap_or_default()
    }

    pub fn spec_arc(&self) -> Option<Arc<Spec>> {
        self.spec()
    }
}

/// `hammingDistance(s1, s2)` on the states' string representations.
fn hamming(a: &str, b: &str) -> usize {
    let a: Vec<u16> = a.encode_utf16().collect();
    let b: Vec<u16> = b.encode_utf16().collect();
    let min = a.len().min(b.len());
    let mut d = a.len().abs_diff(b.len());
    for i in 0..min {
        if a[i] != b[i] {
            d += 1;
        }
    }
    d
}

/// Does `n`'s location include (line, col)?
fn location_includes(n: &Node, line: i64, col: i64) -> bool {
    let (l, c) = (line as u32, col as u32);
    let sp = n.span;
    (sp.line < l || (sp.line == l && sp.col <= c))
        && (l < sp.end_line || (l == sp.end_line && c <= sp.end_col))
}

/// The variables of the `State`/`Action`/`Initials`/`Successors` scope.
fn state_scope_vars(spec: &Arc<Spec>, f: &mut Frame, rnd: &mut Rnd) -> Vec<DebugVar> {
    let not_eval = var::not_eval();
    match f.kind {
        FrameKind::InitStates | FrameKind::NextStates => {
            let mut states = f.states.clone();
            // Sorted by (action location,) state string; distinct.
            let key = |s: &Arc<Snap>| -> (String, String) {
                let a = if f.kind == FrameKind::NextStates {
                    s.action
                        .as_ref()
                        .map(|a| a.label.clone())
                        .unwrap_or_else(|| "<???>".into())
                } else {
                    String::new()
                };
                (a, s.to_tlc_string(spec))
            };
            states.sort_by(|a, b| {
                let (ka, kb) = (key(a), key(b));
                var::java_cmp(&ka.0, &kb.0).then_with(|| var::java_cmp(&ka.1, &kb.1))
            });
            states.dedup_by(|a, b| key(a) == key(b));
            let width = states.len().to_string().len();
            let mut out = vec![];
            for (i, t) in states.iter().enumerate() {
                let r = frame::state_record(spec, t, None);
                let label = t
                    .action
                    .as_ref()
                    .map(|a| a.label.clone())
                    .unwrap_or_else(|| "<???>".into());
                let name = format!("{}.{:0width$}: {}", t.level, i + 1, label, width = width);
                let v = state_var(spec, f, &r, name, rnd);
                f.id_to_state.insert(v.variables_reference, t.clone());
                out.push(v);
            }
            out
        }
        FrameKind::Action => {
            let (s, t) = (f.s(), f.t());
            match (s, t) {
                (Some(s), Some(t)) => {
                    let r = frame::action_record(spec, &s, &t, &not_eval);
                    let name = format!(
                        "{}: {}",
                        t.level,
                        t.action
                            .as_ref()
                            .map(|a| a.label.clone())
                            .unwrap_or_else(|| "<???>".into())
                    );
                    vec![state_var(spec, f, &r, name, rnd)]
                }
                _ => vec![],
            }
        }
        _ => match f.t() {
            Some(t) => {
                let r = frame::state_record(spec, &t, Some(&not_eval));
                let name = format!(
                    "{}: {}",
                    t.level,
                    t.action
                        .as_ref()
                        .map(|a| a.label.clone())
                        .unwrap_or_else(|| "<???>".into())
                );
                vec![state_var(spec, f, &r, name, rnd)]
            }
            None => vec![],
        },
    }
}

/// `getStateAsVariable(value, name)`.
fn state_var(spec: &Arc<Spec>, f: &mut Frame, r: &Value, name: String, rnd: &mut Rnd) -> DebugVar {
    let mut v = DebugVar::new(name).with_value(r, rnd);
    v.menu_context = Some("state".into());
    let t = f.t();
    let fp = t.as_ref().filter(|t| t.all_assigned()).and_then(|t| {
        let full = t.full()?;
        let fp64 = crate::fp64::Fp64::new(crate::modules::fp_index());
        crate::checker::state_fingerprint(spec, &fp64, &full).ok()
    });
    v.type_ = Some(match fp {
        Some(fp) => format!("FP64: {}", fp as i64),
        None => "State".into(),
    });
    f.nested.insert(v.variables_reference, v.clone());
    v
}

/// The location of `Action.UNKNOWN`.
fn unknown_node() -> Node {
    Node::at(
        "--TLA+ BUILTINS--",
        tla_front::ast::Span {
            line: 0,
            col: 0,
            end_line: 0,
            end_col: 1,
        },
    )
}

/// The `Client` that discards events (no front-end connected).
pub struct NullClient;
impl Client for NullClient {
    fn event(&self, _: &str, _: Option<Json>) {}
}

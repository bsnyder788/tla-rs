//! Random simulation (port of `tlc2.tool.Simulator` and `SimulationWorker`).
//!
//! Workers run sequentially (Java runs them as threads); each one derives its
//! random choices from its own `RandomGenerator` seeded with `rng.nextLong()`
//! of the main generator, exactly like Java, so a single-worker run with a
//! given `-seed` reproduces Java's behaviors.

use crate::checker::{error_text, eval_alias, location, print_shown, Action, Model, Shown};
use crate::compile::Spec;
use crate::ec;
use crate::enumerate::{init_states, next_states};
use crate::eval::{runtime, Ctx, Env, StateView};
use crate::ir::{IrKind, IrRef};
use crate::jrandom::RandomGenerator;
use crate::livecheck1::{self, Live1Result, TracePrinter, TraceState};
use crate::liveness::LiveCheck;
use crate::mp;
use crate::value::{intern, EvalError, VResult, Value};
use crate::varc::VArc;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering::Relaxed};
use std::sync::{Arc, Mutex};

/// Simulation parameters (`TLC` command line).
#[derive(Clone, Debug)]
pub struct SimConfig {
    /// `-depth` (-1: unbounded).
    pub depth: i32,
    /// `num=` (traces per worker).
    pub num: i64,
    /// `file=`.
    pub file: Option<String>,
    pub seed: i64,
    pub aril: i64,
    pub workers: usize,
    pub check_deadlock: bool,
    /// `-generate` (Tool.isProbabilistic).
    pub generate: bool,
    /// `-continue` (`TLCGlobals.continuation`).
    pub cont: bool,
}

// ------------------------------------------------------------ TLCGet hook

struct Shared {
    depth: i32,
    traces_cfg: i32,
    deadlock: bool,
    seed: i64,
    aril: i64,
    workers: i32,
    generate: bool,
    start: std::time::Instant,
    gen_traces: AtomicI64,
    gen_states: AtomicI64,
    welford: AtomicI64,
    /// Set when any worker hits a stopping error in multi-worker mode.
    stop: AtomicBool,
    action_recs: Vec<Value>,
    action_names: Vec<crate::value::IStr>,
    vars: Vec<crate::value::IStr>,
}

/// Per-worker thread-local state (zero mutex contention on hot simulation steps).
struct WorkerTl {
    in_worker: bool,
    worker_id: i32,
    trace_cnt: i64,
    /// Generated states buffered locally; flushed to `Shared::gen_states` once per trace
    /// (and before reading `TLCGet("stats")`).
    local_gen_states: i64,
    /// Index into `Shared::action_recs` (`0` = init, `ai + 1` = action `ai`, `usize::MAX` = none).
    action: usize,
    /// Action indices (`0` = init, `ai + 1` = action `ai`) of the current behavior
    /// for `TLCGet("stats")`.
    behavior: Vec<usize>,
    /// The behavior up to s0 (states and indices into `action_recs`) for
    /// `TLCExt!Trace` and the debugger.
    trace: Vec<(VArc<Vec<Value>>, usize)>,
}

impl Default for WorkerTl {
    fn default() -> Self {
        WorkerTl {
            in_worker: false,
            worker_id: 0,
            trace_cnt: 0,
            local_gen_states: 0,
            action: usize::MAX,
            behavior: Vec::new(),
            trace: Vec::new(),
        }
    }
}

static SIMULATING: AtomicBool = AtomicBool::new(false);
static SHARED: Mutex<Option<Arc<Shared>>> = Mutex::new(None);

thread_local! {
    static WORKER_TL: std::cell::RefCell<WorkerTl> = std::cell::RefCell::new(WorkerTl::default());
    /// Index of the action that generated the successor whose action
    /// constraints are being evaluated (`s1.getAction()`).
    static SUCC_ACTION: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

fn shared_arc() -> Option<Arc<Shared>> {
    SHARED.lock().unwrap().clone()
}

#[inline]
fn flush_local_gen_states(shared: &Shared) {
    let delta = WORKER_TL.with(|w| {
        let mut w = w.borrow_mut();
        std::mem::take(&mut w.local_gen_states)
    });
    if delta != 0 {
        shared.gen_states.fetch_add(delta, Relaxed);
    }
}

/// `TLCExt!Trace` in simulation mode (`Simulator.getTrace(s0)`): the current
/// behavior without finite stuttering; each state as a record with its
/// `_action`. None if not simulating.
pub fn sim_trace(ctx: &Ctx) -> Option<VResult<Value>> {
    if !SIMULATING.load(Relaxed) {
        return None;
    }
    let s = shared_arc()?;
    let s0: Vec<Value> = match &ctx.s0 {
        StateView::Full(x) => x.to_vec(),
        StateView::Partial(x) => {
            let unassigned: Vec<String> = x
                .iter()
                .enumerate()
                .filter(|(_, v)| v.is_none())
                .map(|(i, _)| s.vars[i].to_string())
                .collect();
            if !unassigned.is_empty() {
                return Some(Err(EvalError::new(format!(
                    "In evaluating TLCExt!Trace, the state is not completely specified yet (variable{} {} undefined).",
                    if unassigned.len() > 1 { "s" } else { "" },
                    unassigned.join(", ")
                ))));
            }
            x.iter().map(|v| v.clone().unwrap()).collect()
        }
        StateView::None => vec![],
    };
    let mk = |st: &[Value], a: usize| -> Value {
        let mut f = vec![(intern("_action"), s.action_recs[a].clone())];
        for (n, v) in s.vars.iter().zip(st.iter()) {
            f.push((*n, v.clone()));
        }
        Value::record(f)
    };
    WORKER_TL.with(|w| {
        let w = w.borrow();
        if w.trace.is_empty() {
            return Some(Ok(Value::tuple(vec![mk(&s0, 0)])));
        }
        let mut out: Vec<Value> = vec![];
        for (i, (st, a)) in w.trace.iter().enumerate() {
            if i > 0 && states_equal(&w.trace[i - 1].0, st) {
                continue;
            }
            out.push(mk(st, *a));
        }
        Some(Ok(Value::tuple(out)))
    })
}

/// For `TLCExt!PickSuccessor` in simulation: `s1.getAction()` as its name and
/// `Action.toString()`.
pub fn pick_successor_action() -> Option<(String, String)> {
    let ai = SUCC_ACTION.with(|a| a.get())?;
    let s = shared_arc()?;
    let r = s.action_recs.get(ai + 1)?.clone();
    let field = |v: &Value, f: &str| -> Option<Value> {
        match v {
            Value::Record(r) => r
                .names
                .iter()
                .position(|n| n.as_str() == f)
                .map(|i| r.values[i].clone()),
            _ => None,
        }
    };
    let name = match field(&r, "name")? {
        Value::Str(s) => s.as_str().to_string(),
        _ => return None,
    };
    let loc = field(&r, "location")?;
    let n = |f: &str| field(&loc, f).map(|v| v.to_string()).unwrap_or_default();
    let module = match field(&loc, "module")? {
        Value::Str(s) => s.as_str().to_string(),
        _ => return None,
    };
    Some((
        name,
        format!(
            "<Action line {}, col {} to line {}, col {} of module {}>",
            n("beginLine"),
            n("beginColumn"),
            n("endLine"),
            n("endColumn"),
            module
        ),
    ))
}

/// True while the simulator runs (`TLCGlobals.simulator != null`).
#[inline]
pub fn is_simulating() -> bool {
    SIMULATING.load(Relaxed)
}

// ------------------------------------------------------------ debugger

/// What the debugger needs to describe the current behavior
/// (`Simulator.getUncompressedTrace`): per trace-entry action (0: the
/// initial predicate) its `TLCStateInfo.info` and location.
struct DbgSim {
    labels: Vec<String>,
    nodes: Vec<crate::debug::frame::Node>,
    ctxs: Vec<Vec<crate::debug::frame::CtxEntry>>,
    /// `RecordValue(Action)` per action (0: the initial predicate).
    ce_actions: Vec<Value>,
}

thread_local! {
    static DBG_SIM: std::cell::RefCell<Option<DbgSim>> = const { std::cell::RefCell::new(None) };
    /// `functor.setElement(state)` by the debugger (`gotoState`, stepping
    /// in a next-states frame).
    static SET_ELEMENT: std::cell::RefCell<Option<Arc<crate::debug::Snap>>> = const { std::cell::RefCell::new(None) };
    /// `functor.halt()` (stepping out of the first next-states frame).
    static HALTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `Simulator.getUncompressedTrace(s)`: the behavior up to the current state.
pub fn debug_trace(
    _spec: &Arc<Spec>,
    _s: &Arc<crate::debug::Snap>,
) -> Option<Vec<crate::debug::frame::TraceState>> {
    if !SIMULATING.load(Relaxed) {
        return None;
    }
    let trace = WORKER_TL.with(|w| w.borrow().trace.clone());
    DBG_SIM.with(|d| {
        let d = d.borrow();
        let d = d.as_ref()?;
        Some(
            trace
                .iter()
                .enumerate()
                .map(|(i, (st, a))| crate::debug::frame::TraceState {
                    vals: st.iter().cloned().map(Some).collect(),
                    level: i as i64 + 1,
                    info: d.labels.get(*a).cloned().unwrap_or_default(),
                    node: d
                        .nodes
                        .get(*a)
                        .cloned()
                        .unwrap_or_else(|| crate::debug::frame::Node::at("", Default::default())),
                    ctx: d.ctxs.get(*a).cloned().unwrap_or_default(),
                })
                .collect(),
        )
    })
}

/// `new CounterExample(simulator.getUncompressedTrace(s))` for a debug
/// expression evaluated in a frame whose state has level `level`.
pub fn debug_counter_example(spec: &Spec, level: i64) -> Option<Value> {
    if !SIMULATING.load(Relaxed) {
        return None;
    }
    let trace = WORKER_TL.with(|w| w.borrow().trace.clone());
    DBG_SIM.with(|d| {
        let d = d.borrow();
        let d = d.as_ref()?;
        let steps: Vec<crate::ce::Step> = trace
            .iter()
            .take(level.max(0) as usize)
            .enumerate()
            .map(|(i, (st, a))| crate::ce::Step {
                num: i + 1,
                state: crate::ce::state_record(spec, st),
                action: d
                    .ce_actions
                    .get(*a)
                    .cloned()
                    .unwrap_or_else(crate::ce::unknown_action),
            })
            .collect();
        Some(crate::ce::build(&steps, None, true))
    })
}

/// `INextStateFunctor.setElement(state)` (`ExplorationWorker`).
pub fn debug_set_element(s: Arc<crate::debug::Snap>) {
    SET_ELEMENT.with(|e| *e.borrow_mut() = Some(s));
}

/// `ExplorationWorker.halt()`.
pub fn debug_halt() {
    HALTED.with(|h| h.set(true));
}

fn int(n: i64) -> Value {
    Value::Int(n.clamp(i32::MIN as i64, i32::MAX as i64) as i32)
}

fn rec(fields: Vec<(&str, Value)>) -> Value {
    Value::record(fields.into_iter().map(|(n, v)| (intern(n), v)).collect())
}

fn sim_tlcget(key: &str) -> Option<VResult<Value>> {
    if !SIMULATING.load(Relaxed) {
        return None;
    }
    let s = shared_arc()?;
    Some(match key {
        "diameter" => Ok(WORKER_TL.with(|w| {
            let w = w.borrow();
            if w.in_worker {
                int(w.trace_cnt)
            } else {
                Value::Int(0)
            }
        })),
        // mainChecker is null: Java's NPE surfaces through MethodValue.
        "generated" | "distinct" | "queue" => {
            let mut e = EvalError::code(ec::TLC_MODULE_TLCGET_UNDEFINED, vec![key.to_string()]);
            e.eval_exception = false;
            Err(e)
        }
        "action" => Ok(WORKER_TL.with(|w| {
            let idx = w.borrow().action;
            s.action_recs.get(idx).cloned().unwrap_or_else(|| {
                let spec_less = rec(vec![
                    ("beginLine", Value::Int(0)),
                    ("beginColumn", Value::Int(0)),
                    ("endLine", Value::Int(0)),
                    ("endColumn", Value::Int(0)),
                    ("module", Value::str("null")),
                ]);
                rec(vec![
                    ("name", Value::str("UnnamedAction")),
                    ("location", spec_less),
                ])
            })
        })),
        "config" => Ok(rec(vec![
            (
                "mode",
                Value::str(if s.generate { "generate" } else { "simulate" }),
            ),
            ("depth", Value::Int(s.depth)),
            ("traces", Value::Int(s.traces_cfg)),
            ("deadlock", Value::Bool(s.deadlock)),
            ("seed", Value::str(&s.seed.to_string())),
            ("aril", Value::str(&s.aril.to_string())),
            ("worker", Value::Int(s.workers)),
            ("install", Value::str(&crate::driver::install_location())),
            ("sched", Value::str("random")),
        ])),
        "stats" => {
            flush_local_gen_states(&s);
            let (actions, in_worker, worker_id) = WORKER_TL.with(|w| {
                let w = w.borrow();
                let mut counts: Vec<(crate::value::IStr, i64)> = vec![];
                for &idx in &w.behavior {
                    let n = s.action_names[idx];
                    match counts.iter_mut().find(|(k, _)| *k == n) {
                        Some(e) => e.1 += 1,
                        None => counts.push((n, 1)),
                    }
                }
                let actions = Value::record(counts.into_iter().map(|(n, c)| (n, int(c))).collect());
                (actions, w.in_worker, w.worker_id)
            });
            let welford = s.welford.load(Relaxed);
            let gen_traces = s.gen_traces.load(Relaxed);
            let gen_states = s.gen_states.load(Relaxed);
            let mean = welford & 0xFFFF_FFFF;
            let m2 = ((welford as u64) >> 32) as i64;
            Ok(rec(vec![
                ("traces", int(gen_traces)),
                ("duration", int(s.start.elapsed().as_secs() as i64)),
                ("generated", int(gen_states)),
                (
                    "behavior",
                    rec(vec![("actions", actions), ("id", int(gen_traces))]),
                ),
                ("worker", Value::Int(if in_worker { worker_id } else { 0 })),
                ("distinct", Value::Int(-1)),
                ("distinctvalues", Value::Int(-1)),
                ("retries", Value::Int(-1)),
                ("actions", rec(vec![])),
                ("levelmean", int(mean)),
                (
                    "levelvariance",
                    int(java_round(m2 as f64 / (gen_traces as f64 + 1.0))),
                ),
            ]))
        }
        _ => return None,
    })
}

struct HookGuard;
impl Drop for HookGuard {
    fn drop(&mut self) {
        SIMULATING.store(false, Relaxed);
        *crate::modules::TLCGET_HOOK.write().unwrap() = None;
        *SHARED.lock().unwrap() = None;
        WORKER_TL.with(|w| *w.borrow_mut() = WorkerTl::default());
    }
}

fn java_round(x: f64) -> i64 {
    (x + 0.5).floor() as i64
}

// ------------------------------------------------------------ states

/// A state of the behavior being generated (`TLCStateMutExt` with its
/// predecessor link flattened into the path vector).
#[derive(Clone)]
struct Node {
    state: VArc<Vec<Value>>,
    level: i32,
    /// Index into `Model.actions`; None for initial states.
    action: Option<usize>,
}

impl Node {
    fn clone_node(&self) -> Node {
        Node {
            state: self.state.clone(),
            level: self.level,
            action: self.action,
        }
    }
}

pub(crate) struct Sim<'m> {
    m: &'m Model,
    spec: Arc<Spec>,
    init_info: (Option<String>, String, IrRef),
    /// `TLCGet("action")` records: initial predicate, then the subactions.
    action_recs: Vec<Value>,
    /// Interned action names (0 = init, ai + 1 = action ai).
    action_names: Vec<crate::value::IStr>,
    /// True when `TLCExt` or debugger may read `WORKER_TL.trace`.
    has_trace: bool,
}

/// Name and location of the action attached to initial states
/// (`Tool.getInitStates`: the last init conjunct; one inside an INSTANCE
/// with substitutions is a SubstInNode located at the INSTANCE).
pub(crate) fn init_action_info(m: &Model) -> (Option<String>, String, IrRef) {
    let spec = &m.spec;
    let init = &m.init;
    let mut ir = init.clone();
    if let IrKind::And(items) = &init.kind {
        if let Some(l) = items.last() {
            ir = l.clone();
        }
    }
    if let IrKind::Closed(i, _) = &ir.kind {
        ir = i.clone();
    }
    if let IrKind::Call(id, _) = &ir.kind {
        let op = &spec.ops[*id];
        if let Some(b) = &op.body {
            return (Some(op.name.clone()), location(spec, b), b.clone());
        }
    }
    if let Some((span, module)) = m.init_subst_loc {
        let sub = crate::ir::Ir::new(IrKind::Lit(Value::Bool(true)), span, module);
        return (None, location(spec, &sub), sub);
    }
    (None, location(spec, &ir), ir)
}

/// `RecordValue(Action)`: [name |-> .., location |-> [beginLine |-> .., ...]].
pub(crate) fn action_record(spec: &Spec, name: Option<&str>, ir: Option<&IrRef>) -> Value {
    let loc = match ir {
        Some(ir) => {
            let sp = ir.span;
            let i = |n: u32| Value::Int(n as i32);
            rec(vec![
                ("beginLine", i(sp.line)),
                ("beginColumn", i(sp.col)),
                ("endLine", i(sp.end_line)),
                ("endColumn", i(sp.end_col.saturating_sub(1))),
                (
                    "module",
                    Value::str(
                        spec.module_names
                            .get(ir.module as usize)
                            .map(|s| s.as_str())
                            .unwrap_or("?"),
                    ),
                ),
            ])
        }
        None => rec(vec![
            ("beginLine", Value::Int(0)),
            ("beginColumn", Value::Int(0)),
            ("endLine", Value::Int(0)),
            ("endColumn", Value::Int(0)),
            ("module", Value::str("null")),
        ]),
    };
    rec(vec![
        ("name", Value::str(name.unwrap_or("UnnamedAction"))),
        ("location", loc),
    ])
}

impl<'m> Sim<'m> {
    pub(crate) fn new(m: &'m Model) -> Self {
        let spec = m.spec.clone();
        let init_info = init_action_info(m);
        let mut action_recs = vec![action_record(
            &spec,
            init_info.0.as_deref(),
            Some(&init_info.2),
        )];
        let mut action_names = vec![intern(init_info.0.as_deref().unwrap_or("UnnamedAction"))];
        for a in &m.actions {
            action_recs.push(action_record(&spec, a.name.as_deref(), Some(&a.ir)));
            action_names.push(intern(a.name.as_deref().unwrap_or("UnnamedAction")));
        }
        for r in &action_recs {
            r.make_immortal();
        }
        let has_trace =
            spec.module_names.iter().any(|m| m == "TLCExt") || crate::debug::configured();
        Sim {
            m,
            spec,
            init_info,
            action_recs,
            action_names,
            has_trace,
        }
    }

    /// Make `node`'s action the one `TLCGet("action")` reports.
    #[inline]
    fn set_action(&self, n: &Node) {
        let idx = n.action.map(|a| a + 1).unwrap_or(0);
        WORKER_TL.with(|w| w.borrow_mut().action = idx);
    }

    fn fingerprint(&self, s: &[Value]) -> VResult<u64> {
        crate::checker::state_fingerprint(&self.spec, &self.m.fp, s)
    }

    /// `Tool.isValid` (invariants, implied actions): a non-boolean value is
    /// EC.TLC_EXPECTED_VALUE with the predicate's location, as in the model
    /// checker (`checker::eval_pred`).
    fn holds(&self, ir: &IrRef, env: &Env, s0: &[Value], s1: Option<&[Value]>) -> VResult<bool> {
        crate::coverage::with_cur(crate::coverage::NONE, || {
            crate::checker::eval_pred(&self.spec, ir, env, s0, s1)
        })
    }

    /// `Tool.isInModel` / `Tool.isInActions` (CONSTRAINT, ACTION_CONSTRAINT):
    /// a non-boolean value is EC.TLC_EXPECTED_VALUE with the definition's
    /// location, as in the model checker (`checker::eval_pred`).
    fn in_model(&self, ir: &IrRef, s0: &[Value], s1: Option<&[Value]>) -> VResult<bool> {
        crate::coverage::with_cur(crate::coverage::NONE, || {
            let ir = crate::checker::constraint_body(&self.spec, ir);
            crate::checker::eval_pred(&self.spec, ir, &Env::empty(), s0, s1)
        })
    }

    /// `TLCStateInfo.info` of a trace state.
    fn info(&self, n: &Node) -> String {
        match n.action {
            None => match &self.init_info.0 {
                Some(name) => format!("<{} {}>", name, self.init_info.1),
                None => format!("<Initial predicate {}>", self.init_info.1),
            },
            Some(a) => self.m.actions[a].location(&self.spec),
        }
    }

    /// `Tool.evalAlias(current, successor)`.
    fn shown(&self, s: &VArc<Vec<Value>>, level: i32, succ: Option<&[Value]>) -> Shown {
        if crate::checker::features().alias.is_none() {
            return Shown::plain(s.clone());
        }
        eval_alias(&self.spec, s, succ.unwrap_or(&s[..]), level.max(0) as usize)
    }

    /// Print `nodes` as an error trace (TLC_STATE_PRINT2 per state); the
    /// successor handed to ALIAS is `succ(i)`.
    fn print_nodes(&self, nodes: &[&Node], succ: &dyn Fn(usize) -> Option<usize>) -> Vec<Shown> {
        let mut out = Vec::with_capacity(nodes.len());
        let mut last: Option<Shown> = None;
        for (i, n) in nodes.iter().enumerate() {
            let su = succ(i).map(|k| nodes[k].state.clone());
            self.set_action(n);
            // Trace in the ALIAS: the behavior up to the printed state.
            let prefix: Vec<(VArc<Vec<Value>>, usize)> = nodes[..=i]
                .iter()
                .map(|x| (x.state.clone(), x.action.map(|a| a + 1).unwrap_or(0)))
                .collect();
            WORKER_TL.with(|w| w.borrow_mut().trace = prefix);
            let sh = self.shown(&n.state, n.level, su.as_deref().map(|v| &v[..]));
            print_shown(&self.spec, i + 1, &self.info(n), &sh, last.as_ref());
            out.push(sh.clone());
            last = Some(sh);
        }
        out
    }

    /// `RecordValue(TLCState.getAction())` of a trace node.
    fn action_record_of(&self, n: &Node) -> Value {
        match n.action {
            Some(a) => crate::ce::action_record(&self.spec, &self.m.actions[a]),
            None => self.action_recs[0].clone(),
        }
    }

    /// `SimulationWorkerError.getTrace()`: the behavior with its ALIAS (the
    /// ALIAS of a state is evaluated on the step to its successor).
    fn ce_of(&self, nodes: &[Node]) -> Value {
        let steps: Vec<crate::ce::Step> = nodes
            .iter()
            .enumerate()
            .map(|(i, n)| {
                let succ = nodes.get(i + 1).map(|x| &x.state[..]);
                self.set_action(n);
                crate::ce::Step {
                    num: n.level.max(0) as usize,
                    state: crate::ce::shown_record(
                        &self.spec,
                        &self.shown(&n.state, n.level, succ),
                    ),
                    action: self.action_record_of(n),
                }
            })
            .collect();
        crate::ce::build(&steps, None, true)
    }
}

/// `SimulationWorker.getTrace(t)`: drop finite stuttering steps and renumber.
/// Each state is compared with its predecessor, from the last state back
/// (`TLCStateMutExt.equals`), which throws for incomparable values (e.g. a
/// boolean and an integer).
fn try_compress(path: &[Node]) -> VResult<Vec<Node>> {
    let mut keep = vec![true; path.len()];
    for i in (1..path.len()).rev() {
        if try_states_equal(&path[i].state, &path[i - 1].state)? {
            keep[i] = false;
        }
    }
    Ok(path
        .iter()
        .zip(keep)
        .filter(|(_, k)| *k)
        .enumerate()
        .map(|(k, (n, _))| {
            let mut c = n.clone();
            c.level = k as i32 + 1;
            c
        })
        .collect())
}

/// The behavior reported with an exception that ends it
/// (`SimulationWorker.simulateAndReport`: `getTrace(curState)`). If that
/// throws as well, Java's worker thread dies with the exception (and the
/// simulator waits forever); the port reports the exception without a
/// behavior.
fn compress(path: &[Node]) -> Vec<Node> {
    try_compress(path).unwrap_or_default()
}

/// An exception ending the behavior `path`.
fn runtime_err(path: &[Node], e: EvalError) -> SimErr {
    SimErr {
        kind: ErrKind::Runtime(e),
        trace: compress(path),
        partial: None,
    }
}

/// `new SimulationWorkerError(code, params, getTrace(..))` for the behavior
/// `path`: if `getTrace` throws, that exception ends the behavior instead
/// (its trace is `getTrace(curState)`, the behavior without `extra`).
fn error_with_trace(path: &[Node], extra: Option<Node>, code: i32, params: Vec<String>) -> SimErr {
    let r = match extra {
        Some(t) => {
            let mut p = path.to_vec();
            p.push(t);
            try_compress(&p)
        }
        None => try_compress(path),
    };
    match r {
        Ok(trace) => SimErr {
            kind: ErrKind::Normal(code, params),
            trace,
            partial: None,
        },
        Err(e) => runtime_err(path, e),
    }
}

fn try_states_equal(a: &[Value], b: &[Value]) -> VResult<bool> {
    for (x, y) in a.iter().zip(b) {
        if !x.equals(y)? {
            return Ok(false);
        }
    }
    Ok(a.len() == b.len())
}

fn states_equal(a: &[Value], b: &[Value]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.equals(y).unwrap_or(false))
}

enum ErrKind {
    /// MP.printError(code, params) followed by the behavior.
    Normal(i32, Vec<String>),
    /// Liveness counterexample (already printed), with its
    /// `TLCExt!CounterExample`.
    Live(Value),
    /// Evaluation error (TLCRuntimeException).
    Runtime(EvalError),
}

struct SimErr {
    kind: ErrKind,
    trace: Vec<Node>,
    /// `TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT`: the incompletely specified
    /// successor (and the index of its action), the last state of Java's
    /// `getTrace(t)`.
    partial: Option<(Vec<Option<Value>>, usize)>,
}

impl SimErr {
    fn code(&self) -> i32 {
        match &self.kind {
            ErrKind::Normal(c, _) => *c,
            ErrKind::Live(_) => ec::TLC_TEMPORAL_PROPERTY_VIOLATED,
            ErrKind::Runtime(e) if e.eval_exception || !e.is_stateful() => ec::GENERAL,
            ErrKind::Runtime(e) => e.code.unwrap_or(ec::GENERAL),
        }
    }
}

enum TraceOutcome {
    Done,
    Stopped,
    Error(SimErr),
}

struct LivePrinter<'a, 'm> {
    sim: &'a Sim<'m>,
    trace: &'a [Node],
}

impl<'a, 'm> TracePrinter for LivePrinter<'a, 'm> {
    fn print_states(&self, idxs: &[usize]) -> Vec<Value> {
        let nodes: Vec<&Node> = idxs.iter().map(|&i| &self.trace[i]).collect();
        // LiveCheck1 hands the *previous* printed state to evalAlias.
        self.sim
            .print_nodes(&nodes, &|i| if i == 0 { None } else { Some(i - 1) })
            .iter()
            .map(|s| crate::ce::shown_record(&self.sim.spec, s))
            .collect()
    }
    fn info(&self, idx: usize) -> String {
        self.sim.info(&self.trace[idx])
    }
    fn action(&self, idx: usize) -> Value {
        self.sim.action_record_of(&self.trace[idx])
    }
}

struct Worker<'a, 'm> {
    sim: &'a Sim<'m>,
    shared: &'a Shared,
    id: usize,
    rng: RandomGenerator,
    cfg: &'a SimConfig,
    max_depth: i32,
    live: Option<&'a LiveCheck>,
    /// `Simulator.EXPERIMENTAL_LIVENESS_SIMULATION`: the worker's own
    /// `LiveCheck` (behavior graph per trace) instead of `LiveCheck1`.
    exp_live: Option<LiveCheck>,
    trace_cnt: i64,
    last_progress: std::time::Instant,
    /// After an error: when the main thread would have interrupted the worker.
    drain_deadline: Option<std::time::Instant>,
}

fn progress_message(shared: &Shared) {
    let gs = shared.gen_states.load(Relaxed);
    let gt = shared.gen_traces.load(Relaxed);
    let w = shared.welford.load(Relaxed);
    let mean = w & 0xFFFF_FFFF;
    let m2 = ((w as u64) >> 32) as i64;
    let var = m2 as f64 / (gt as f64 + 1.0);
    mp::print_message(
        ec::TLC_PROGRESS_SIMU,
        &[
            gs.to_string(),
            gt.to_string(),
            mean.to_string(),
            java_round(var).to_string(),
            java_round(var.sqrt()).to_string(),
        ],
    );
}

fn exit_requested() -> bool {
    crate::modules::EXIT_REQUESTED.load(Relaxed)
}

impl<'a, 'm> Worker<'a, 'm> {
    fn random_index(&mut self, len: usize) -> usize {
        (self.rng.next_double() * len as f64).floor() as usize
    }

    /// `SimulationWorker.addElement` for one successor `t` of `cur`.
    fn add_element(
        &self,
        path: &[Node],
        st: &[Option<Value>],
        ai: usize,
        next: &mut Vec<Node>,
    ) -> Result<(), SimErr> {
        let sim = self.sim;
        let cur = path.last().unwrap();
        let tlevel = cur.level + 1;
        // SimulationWorker.addElement: the action's cost model.
        let action_root = if crate::coverage::on() {
            crate::coverage::with_model(|m| m.actions.get(ai).copied()).flatten()
        } else {
            None
        };
        if let Some(r) = action_root {
            crate::coverage::inc(r);
        }
        let t: Vec<Value> = match st.iter().cloned().collect::<Option<Vec<Value>>>() {
            Some(t) => t,
            None => {
                let missing: Vec<String> = st
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| v.is_none())
                    .map(|(i, _)| sim.spec.vars[i].to_string())
                    .collect();
                let plural = if missing.len() > 1 { "s are" } else { " is" };
                let params = if sim.m.actions.len() == 1 {
                    vec![plural.to_string(), missing.join(", ")]
                } else {
                    vec![
                        sim.m.actions[ai]
                            .name
                            .clone()
                            .unwrap_or_else(|| "UnnamedAction".into()),
                        plural.to_string(),
                        missing.join(", "),
                    ]
                };
                // getTrace(t): t (incompletely specified) is compared with
                // its predecessor up to its first unassigned variable.
                for (x, y) in st.iter().zip(cur.state.iter()) {
                    match x {
                        None => break,
                        Some(x) => match x.equals(y) {
                            Ok(true) => {}
                            Ok(false) => break,
                            Err(e) => return Err(runtime_err(path, e)),
                        },
                    }
                }
                let trace = try_compress(path).map_err(|e| runtime_err(path, e))?;
                return Err(SimErr {
                    kind: ErrKind::Normal(ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT, params),
                    trace,
                    partial: Some((st.to_vec(), ai)),
                });
            }
        };
        let t = VArc::new(t);
        let tnode = Node {
            state: t.clone(),
            level: tlevel,
            action: Some(ai),
        };
        WORKER_TL.with(|w| w.borrow_mut().local_gen_states += 1);
        if crate::debug::need_states() {
            crate::debug::set_successor(Some(Arc::new(crate::debug::Snap {
                vals: Arc::new(t.iter().cloned().map(Some).collect()),
                level: tlevel as i64,
                action: Some(crate::checker::action_info(&sim.spec, &sim.m.actions[ai])),
                pred: crate::debug::current(),
            })));
        }
        let has_trace = sim.has_trace;
        let a_idx = ai + 1;
        let push = || {
            WORKER_TL.with(|w| {
                let mut w = w.borrow_mut();
                w.action = a_idx;
                w.behavior.push(a_idx);
                if has_trace {
                    w.trace.push((t.clone(), a_idx));
                }
            });
        };
        let pop = || {
            let cur_a = cur.action.map(|a| a + 1).unwrap_or(0);
            WORKER_TL.with(|w| {
                let mut w = w.borrow_mut();
                w.action = cur_a;
                w.behavior.pop();
                if has_trace {
                    w.trace.pop();
                }
            });
        };
        // Invariants (evaluated in t: TLCGet("level") is t's level).
        if !sim.m.invariants.is_empty() {
            push();
            crate::eval::ThreadLevel.store(tlevel as i64, Relaxed);
            for (name, inv, ienv) in &sim.m.invariants {
                // DebugTool.isValid(Action, state): state level.
                crate::debug::set_mode(crate::debug::Mode::State);
                match sim.holds(inv, ienv, &t, None) {
                    Ok(true) => {}
                    Ok(false) => {
                        pop();
                        return Err(error_with_trace(
                            path,
                            Some(tnode),
                            ec::TLC_INVARIANT_VIOLATED_BEHAVIOR,
                            vec![name.clone()],
                        ));
                    }
                    Err(e) => {
                        pop();
                        if e.is_stack_overflow() {
                            // Not caught by the worker's `catch (Exception e)`.
                            return Err(SimErr {
                                kind: ErrKind::Runtime(e),
                                trace: vec![],
                                partial: None,
                            });
                        }
                        return Err(error_with_trace(
                            path,
                            Some(tnode),
                            ec::TLC_INVARIANT_EVALUATION_FAILED,
                            vec![name.clone(), error_text(&e)],
                        ));
                    }
                }
            }
            pop();
            crate::eval::ThreadLevel.store(cur.level as i64, Relaxed);
        }
        for (name, act, aenv) in &sim.m.implied_actions {
            match sim.holds(act, aenv, &cur.state, Some(&t)) {
                Ok(true) => {}
                Ok(false) => {
                    return Err(error_with_trace(
                        path,
                        Some(tnode),
                        ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR,
                        vec![name.clone()],
                    ));
                }
                Err(e) if e.is_stack_overflow() => {
                    return Err(SimErr {
                        kind: ErrKind::Runtime(e),
                        trace: vec![],
                        partial: None,
                    });
                }
                Err(e) => {
                    return Err(error_with_trace(
                        path,
                        Some(tnode),
                        ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED,
                        vec![name.clone(), error_text(&e)],
                    ));
                }
            }
        }
        let rt = |e: EvalError| runtime_err(path, e);
        if !sim.m.constraints.is_empty() || crate::checker::has_possible() {
            crate::eval::ThreadLevel.store(tlevel as i64, Relaxed);
            push();
            for c in &sim.m.constraints {
                crate::debug::set_mode(crate::debug::Mode::State);
                let r = sim.in_model(c, &t, None);
                if !matches!(r, Ok(true)) {
                    pop();
                    crate::eval::ThreadLevel.store(cur.level as i64, Relaxed);
                    if !r.map_err(rt)? {
                        return Ok(());
                    }
                }
            }
            // _POSSIBLE state-level predicates are tracked as (always TRUE) constraints.
            let r = crate::checker::track_possible(&sim.spec, &t, None, false);
            pop();
            r.map_err(rt)?;
            crate::eval::ThreadLevel.store(cur.level as i64, Relaxed);
        }
        if !sim.m.action_constraints.is_empty() || crate::checker::has_possible() {
            SUCC_ACTION.with(|a| a.set(Some(ai)));
            for c in &sim.m.action_constraints {
                let r = sim.in_model(c, &cur.state, Some(&t));
                if !matches!(r, Ok(true)) {
                    SUCC_ACTION.with(|a| a.set(None));
                    if !r.map_err(rt)? {
                        return Ok(());
                    }
                }
            }
            SUCC_ACTION.with(|a| a.set(None));
            crate::checker::track_possible(&sim.spec, &cur.state, Some(&t), true).map_err(rt)?;
        }
        if let Some(r) = action_root {
            crate::coverage::inc_secondary(r, 1);
        }
        if crate::debug::need_states() {
            // nextStates.addElement(t): the successors of the next-states frame.
            crate::debug::state_added(Arc::new(crate::debug::Snap {
                vals: Arc::new(t.iter().cloned().map(Some).collect()),
                level: tlevel as i64,
                action: Some(crate::checker::action_info(&sim.spec, &sim.m.actions[ai])),
                pred: crate::debug::current(),
            }));
        }
        // nextStates (a `new StateVec(1)`).addElement(t)
        crate::value::sv_check(next.len(), crate::value::vv_limit(1)).map_err(rt)?;
        next.push(tnode);
        Ok(())
    }

    /// The debugger's copy of the current state (`TLCStateMutExt`).
    fn debug_current(&self, path: &[Node]) {
        if !crate::debug::attached() {
            return;
        }
        let n = path.last().unwrap();
        let sim = self.sim;
        let action = Some(Arc::new(crate::debug::frame::ActInfo {
            env: None,
            ctx: match n.action {
                Some(a) => crate::checker::action_info(&sim.spec, &sim.m.actions[a])
                    .ctx
                    .clone(),
                None => vec![],
            },
            label: sim.info(n),
            node: match n.action {
                Some(a) => crate::checker::action_node(&sim.spec, &sim.m.actions[a]),
                None => DBG_SIM.with(|d| {
                    d.borrow()
                        .as_ref()
                        .and_then(|d| d.nodes.first().cloned())
                        .unwrap_or_else(|| crate::debug::frame::Node::at("", Default::default()))
                }),
            },
        }));
        crate::debug::set_current(Some(Arc::new(crate::debug::Snap {
            vals: Arc::new(n.state.iter().cloned().map(Some).collect()),
            level: n.level as i64,
            action,
            pred: crate::debug::current(),
        })));
    }

    /// `ExplorationWorker.simulateRandomTrace` (simulation with
    /// `-debugger`): instead of one random subaction, all successors of the
    /// current state are generated (through the debugger's next-states
    /// frame) and one of them is chosen at random.
    fn explore_random_trace(&mut self, inits: &mut Vec<VArc<Vec<Value>>>) -> TraceOutcome {
        let sim = self.sim;
        let spec = sim.spec.clone();
        crate::debug::set_current(None);
        // tool.getInitStates(functor): the initial states in the model are
        // added to initStates (which keeps the simulator's initial states).
        {
            let constraints = &sim.m.constraints;
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                if let Some(s) = st.iter().cloned().collect::<Option<Vec<Value>>>() {
                    let mut in_model = true;
                    for c in constraints {
                        crate::debug::set_mode(crate::debug::Mode::State);
                        if !sim.in_model(c, &s, None)? {
                            in_model = false;
                            break;
                        }
                    }
                    if in_model {
                        if crate::debug::attached() {
                            crate::debug::state_added(Arc::new(crate::debug::Snap {
                                vals: Arc::new(st.to_vec()),
                                level: 1,
                                action: None,
                                pred: None,
                            }));
                        }
                        inits.push(VArc::new(s));
                    }
                }
                Ok(true)
            };
            runtime().level.store(0, Relaxed);
            let r = crate::debug::init_states(|| {
                if crate::coverage::on() {
                    let preds = crate::checker::cov_init_preds(&sim.m.init);
                    crate::enumerate::init_states_cov(&spec, &preds, &mut sink)
                } else {
                    init_states(&spec, &sim.m.init, &mut sink)
                }
            });
            if let Err(e) = r {
                return TraceOutcome::Error(SimErr {
                    kind: ErrKind::Runtime(e),
                    trace: vec![],
                    partial: None,
                });
            }
            if let Some(st) = SET_ELEMENT.with(|e| e.borrow_mut().take()) {
                if let Some(full) = st.full() {
                    inits.clear();
                    inits.push(VArc::new(full));
                }
            }
        }
        let i = self.random_index(inits.len());
        let mut path: Vec<Node> = vec![Node {
            state: inits[i].clone(),
            level: 1,
            action: None,
        }];
        self.set_current(&path);
        self.debug_current(&path);
        let all = sim.m.actions.len();
        let mut steps = 0i64;
        while steps < self.max_depth as i64 {
            steps += 1;
            if exit_requested() {
                return TraceOutcome::Stopped;
            }
            crate::eval::clear_deferred();
            let mut next: Vec<Node> = vec![];
            let cur = path.last().unwrap().state.clone();
            let mut err: Option<SimErr> = None;
            {
                let cur_snap = crate::debug::current().unwrap_or_else(|| {
                    Arc::new(crate::debug::Snap {
                        vals: Arc::new(cur.iter().cloned().map(Some).collect()),
                        level: path.last().unwrap().level as i64,
                        action: None,
                        pred: None,
                    })
                });
                let _frame = crate::debug::next_states_begin(&cur_snap);
                for index in 0..all {
                    let a: &Action = &sim.m.actions[index];
                    crate::debug::set_mode(crate::debug::Mode::Action);
                    crate::debug::set_action(Some(crate::checker::action_info(&spec, a)));
                    let r = {
                        let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                            match self.add_element(&path, st, index, &mut next) {
                                Ok(()) => Ok(true),
                                Err(e) => {
                                    // SimulationWorkerError (an InvariantViolatedException).
                                    let msg = match &e.kind {
                                        ErrKind::Normal(c, p) => mp::get_message(mp::NONE, *c, p),
                                        _ => "Invariant violated".to_string(),
                                    };
                                    crate::debug::violated_with(&msg);
                                    err = Some(e);
                                    Ok(false)
                                }
                            }
                        };
                        runtime()
                            .level
                            .store(path.last().unwrap().level as i64, Relaxed);
                        sim.set_action(path.last().unwrap());
                        let root = if crate::coverage::on() {
                            crate::coverage::clear_values();
                            crate::coverage::with_model(|m| m.actions[index])
                                .unwrap_or(crate::coverage::NONE)
                        } else {
                            crate::coverage::NONE
                        };
                        let mut sink2 = |st: &[Option<Value>]| {
                            crate::coverage::with_cur(crate::coverage::NONE, || sink(st))
                        };
                        crate::coverage::with_cur(root, || {
                            next_states(&spec, &a.ir, &a.env, &cur, &mut sink2)
                        })
                    };
                    if err.is_some() {
                        break;
                    }
                    if let Err(e) = r {
                        err = Some(runtime_err(&path, e));
                        break;
                    }
                }
            }
            if let Some(e) = err {
                return TraceOutcome::Error(e);
            }
            if HALTED.with(|h| h.replace(false)) {
                return TraceOutcome::Done;
            }
            if let Some(st) = SET_ELEMENT.with(|e| e.borrow_mut().take()) {
                // setElement(s): the successor (or the predecessor) the user chose.
                if let Some(full) = st.full() {
                    let cur_level = path.last().unwrap().level as i64;
                    let found = if st.level <= cur_level && st.level > 0 {
                        // A state of the trace (going back).
                        None
                    } else {
                        next.iter()
                            .position(|n| states_equal(&n.state, &full))
                            .map(|k| next[k].clone_node())
                    };
                    let node = found.unwrap_or_else(|| Node {
                        state: VArc::new(full),
                        level: st.level as i32,
                        action: path
                            .iter()
                            .find(|n| n.level as i64 == st.level)
                            .and_then(|n| n.action),
                    });
                    next = vec![node];
                }
            }
            if next.is_empty() {
                if self.cfg.check_deadlock {
                    return TraceOutcome::Error(error_with_trace(
                        &path,
                        None,
                        ec::TLC_DEADLOCK_REACHED,
                        vec![],
                    ));
                }
                break;
            }
            let k = self.random_index(next.len());
            let s1 = next[k].clone_node();
            crate::eval::exec_deferred(&s1.state);
            let back = s1.level as i64 <= path.last().unwrap().level as i64 && s1.level > 0;
            if back {
                // A predecessor was selected: the behavior goes back.
                path.truncate(s1.level as usize - 1);
            }
            path.push(s1);
            if back {
                // The behavior (TLCExt!Trace, the debugger's trace) is the path.
                let names: Vec<usize> = path[1..]
                    .iter()
                    .map(|n| n.action.map(|a| a + 1).unwrap_or(0))
                    .collect();
                let tr: Vec<(VArc<Vec<Value>>, usize)> = path
                    .iter()
                    .map(|n| (n.state.clone(), n.action.map(|a| a + 1).unwrap_or(0)))
                    .collect();
                let cur_a = path.last().unwrap().action.map(|a| a + 1).unwrap_or(0);
                WORKER_TL.with(|w| {
                    let mut w = w.borrow_mut();
                    w.behavior = names;
                    w.trace = tr;
                    w.action = cur_a;
                });
                crate::eval::ThreadLevel.store(path.last().unwrap().level as i64, Relaxed);
                crate::debug::set_current(None);
                for k in 1..=path.len() {
                    self.debug_current(&path[..k]);
                }
                continue;
            }
            self.set_current(&path);
            self.debug_current(&path);
        }
        if exit_requested() {
            return TraceOutcome::Stopped;
        }
        self.finish_trace(path)
    }

    #[inline]
    fn set_current(&self, path: &[Node]) {
        let cur = path.last().unwrap();
        crate::eval::ThreadLevel.store(cur.level as i64, Relaxed);
        let a = cur.action.map(|a| a + 1).unwrap_or(0);
        let fresh = path.len() == 1;
        let has_trace = self.sim.has_trace;
        WORKER_TL.with(|w| {
            let mut w = w.borrow_mut();
            w.action = a;
            if fresh {
                w.behavior.clear();
                if has_trace {
                    w.trace.clear();
                }
            } else {
                w.behavior.push(a);
            }
            if has_trace {
                w.trace.push((cur.state.clone(), a));
            }
        });
    }

    /// `SimulationWorker.simulateRandomTrace`.
    fn simulate_random_trace(&mut self, inits: &[VArc<Vec<Value>>]) -> TraceOutcome {
        let sim = self.sim;
        let i = self.random_index(inits.len());
        let mut path: Vec<Node> = vec![Node {
            state: inits[i].clone(),
            level: 1,
            action: None,
        }];
        self.set_current(&path);
        let all = sim.m.actions.len();
        let mut steps = 0i64;
        while steps < self.max_depth as i64 {
            steps += 1;
            if exit_requested()
                || self.shared.stop.load(Relaxed)
                || self
                    .drain_deadline
                    .map(|d| std::time::Instant::now() > d)
                    .unwrap_or(false)
            {
                return TraceOutcome::Stopped;
            }
            if self.id == 0 && (steps & 1023) == 0 && self.last_progress.elapsed().as_secs() >= 60 {
                flush_local_gen_states(self.shared);
                progress_message(self.shared);
                self.last_progress = std::time::Instant::now();
            }
            crate::eval::clear_deferred();
            let mut next: Vec<Node> = vec![];
            let mut index = self.random_index(all);
            let p = self.rng.next_prime() as usize;
            let cov_on = crate::coverage::on();
            for _ in 0..all {
                let a: &Action = &sim.m.actions[index];
                let cur = path.last().unwrap().state.clone();
                let mut err: Option<SimErr> = None;
                let r = {
                    let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                        match self.add_element(&path, st, index, &mut next) {
                            Ok(()) => Ok(true),
                            Err(e) => {
                                err = Some(e);
                                Ok(false)
                            }
                        }
                    };
                    crate::eval::ThreadLevel.store(path.last().unwrap().level as i64, Relaxed);
                    sim.set_action(path.last().unwrap());
                    if cov_on {
                        crate::coverage::clear_values();
                        let root = crate::coverage::with_model(|m| m.actions[index])
                            .unwrap_or(crate::coverage::NONE);
                        let mut sink2 = |st: &[Option<Value>]| {
                            crate::coverage::with_cur(crate::coverage::NONE, || sink(st))
                        };
                        crate::coverage::with_cur(root, || {
                            next_states(&sim.spec, &a.ir, &a.env, &cur, &mut sink2)
                        })
                    } else {
                        next_states(&sim.spec, &a.ir, &a.env, &cur, &mut sink)
                    }
                };
                if let Some(e) = err {
                    return TraceOutcome::Error(e);
                }
                if let Err(e) = r {
                    return TraceOutcome::Error(runtime_err(&path, e));
                }
                if !next.is_empty() {
                    break;
                }
                index = (index + p) % all;
            }
            if next.is_empty() {
                if self.cfg.check_deadlock {
                    return TraceOutcome::Error(error_with_trace(
                        &path,
                        None,
                        ec::TLC_DEADLOCK_REACHED,
                        vec![],
                    ));
                }
                break;
            }
            let k = self.random_index(next.len());
            let s1 = next.swap_remove(k);
            // Execute the callable of the selected successor (TLCExt!TLCDefer).
            crate::eval::exec_deferred(&s1.state);
            path.push(s1);
            self.set_current(&path);
        }
        if exit_requested() {
            return TraceOutcome::Stopped;
        }
        self.finish_trace(path)
    }

    /// The end of a behavior: its liveness check and statistics, and the
    /// trace file.
    fn finish_trace(&mut self, mut path: Vec<Node>) -> TraceOutcome {
        let sim = self.sim;
        if self.exp_live.is_some() {
            if let Some(err) = self.check_trace_experimental(&mut path) {
                return TraceOutcome::Error(err);
            }
        } else if let Some(lc) = self.live {
            let trace = match try_compress(&path) {
                Ok(t) => t,
                Err(e) => return TraceOutcome::Error(runtime_err(&path, e)),
            };
            if trace
                .last()
                .map(|n| std::ptr::eq(&*n.state, &*path.last().unwrap().state))
                .unwrap_or(false)
            {
                // getTrace re-levels the states it keeps (incl. the current one).
                path.last_mut().unwrap().level = trace.len() as i32;
            }
            let mut ts = vec![];
            for n in &trace {
                match sim.fingerprint(&n.state) {
                    Ok(fp) => ts.push(TraceState {
                        state: n.state.clone(),
                        fp,
                    }),
                    Err(e) => {
                        return TraceOutcome::Error(SimErr {
                            kind: ErrKind::Runtime(e),
                            trace,
                            partial: None,
                        })
                    }
                }
            }
            let printer = LivePrinter { sim, trace: &trace };
            match crate::debug::without(|| livecheck1::check_trace(lc, &ts, &printer)) {
                Ok(Live1Result::Ok) => {}
                Ok(Live1Result::Violated(ce)) => {
                    return TraceOutcome::Error(SimErr {
                        kind: ErrKind::Live(ce),
                        trace,
                        partial: None,
                    })
                }
                Err(e) => {
                    return TraceOutcome::Error(SimErr {
                        kind: ErrKind::Runtime(e),
                        trace,
                        partial: None,
                    })
                }
            }
        }
        // collectPostTrace: Welford's online algorithm.
        flush_local_gen_states(self.shared);
        let tl = (self.max_depth as i64).min(path.last().unwrap().level as i64);
        let gt = self.shared.gen_traces.load(Relaxed).max(1);
        let mut acc = self.shared.welford.load(Relaxed);
        loop {
            let mut mean = (acc & 0xFFFF_FFFF) as i32;
            let mut m2 = ((acc as u64) >> 32) as i64;
            let delta = tl - mean as i64;
            mean = (mean as i64 + delta / gt) as i32;
            m2 = m2.wrapping_add(delta.wrapping_mul(tl - mean as i64));
            let next = (m2 << 32) | (mean as i64 & 0xFFFF_FFFF);
            match self
                .shared
                .welford
                .compare_exchange_weak(acc, next, Relaxed, Relaxed)
            {
                Ok(_) => break,
                Err(cur) => acc = cur,
            }
        }
        if let Some(f) = &self.cfg.file {
            self.write_trace_file(f, &path);
        }
        TraceOutcome::Done
    }

    /// `LiveCheck.checkTrace` of the behavior `path` (getTrace) with
    /// `Simulator.EXPERIMENTAL_LIVENESS_SIMULATION`; the liveness checker
    /// prints a violation (with the behavior regenerated from the
    /// fingerprints, as in model checking).
    #[cold]
    fn check_trace_experimental(&mut self, path: &mut [Node]) -> Option<SimErr> {
        let sim = self.sim;
        let trace = match try_compress(path) {
            Ok(t) => t,
            Err(e) => return Some(runtime_err(path, e)),
        };
        if trace
            .last()
            .map(|n| std::ptr::eq(&*n.state, &*path.last().unwrap().state))
            .unwrap_or(false)
        {
            // getTrace re-levels the states it keeps (incl. the current one).
            path.last_mut().unwrap().level = trace.len() as i32;
        }
        let mut ts = Vec::with_capacity(trace.len());
        for n in &trace {
            match sim.fingerprint(&n.state) {
                Ok(fp) => ts.push((fp, n.state.clone())),
                Err(e) => {
                    return Some(SimErr {
                        kind: ErrKind::Runtime(e),
                        trace,
                        partial: None,
                    })
                }
            }
        }
        let lc = self.exp_live.as_mut().expect("experimental liveness");
        match crate::debug::without(|| lc.check_trace(&ts)) {
            Ok(crate::liveness::LiveResult::Ok) => None,
            // SimulationWorkerError.getCounterExample() of a LiveException:
            // the behavior (new CounterExample(getTrace())).
            Ok(crate::liveness::LiveResult::Violated) => Some(SimErr {
                kind: ErrKind::Live(sim.ce_of(&trace)),
                trace,
                partial: None,
            }),
            Err(e) => Some(SimErr {
                kind: ErrKind::Runtime(e),
                trace,
                partial: None,
            }),
        }
    }

    fn write_trace_file(&self, base: &str, path: &[Node]) {
        let name = format!("{}_{}_{}", base, self.id, self.trace_cnt);
        let trace = compress(path);
        let mut out = format!("---------------- MODULE {} -----------------\n", name);
        for (i, n) in trace.iter().enumerate() {
            let loc = match n.action {
                None => match &self.sim.init_info.0 {
                    Some(nm) => format!("<{} {}>", nm, self.sim.init_info.1),
                    None => format!("<Action {}>", self.sim.init_info.1),
                },
                Some(a) => self.sim.m.actions[a].location(&self.sim.spec),
            };
            out.push_str(&format!("\\* {}\n", loc));
            out.push_str(&format!("STATE_{} == \n", i + 1));
            out.push_str(&crate::checker::state_to_string(&self.sim.spec, &n.state));
            out.push_str("\n\n");
        }
        out.push_str("=================================================\n");
        let _ = std::fs::write(&name, out);
    }

    /// `SimulationWorker.run` (`simulateAndReport` until it returns false):
    /// `report` receives what Java's worker puts on its result queue (`None`
    /// is `SimulationWorkerResult.OK`) and returns false to interrupt the
    /// worker (`setStopped`). An exception (evaluation error, liveness
    /// violation) ends the worker without an OK result.
    fn run_reporting(
        &mut self,
        inits: &mut Vec<VArc<Vec<Value>>>,
        report: &mut dyn FnMut(Option<SimErr>) -> bool,
    ) {
        loop {
            if self.shared.stop.load(Relaxed) {
                flush_local_gen_states(self.shared);
                report(None);
                return;
            }
            let tc = self.trace_cnt;
            self.shared.gen_traces.fetch_add(1, Relaxed);
            WORKER_TL.with(|w| {
                let mut w = w.borrow_mut();
                w.in_worker = true;
                w.worker_id = self.id as i32;
                w.trace_cnt = tc + 1;
            });
            runtime().diameter.store(tc + 1, Relaxed);
            let r = if crate::debug::configured() {
                self.explore_random_trace(inits)
            } else {
                self.simulate_random_trace(inits)
            };
            self.trace_cnt += 1;
            match r {
                TraceOutcome::Error(e) => {
                    flush_local_gen_states(self.shared);
                    let exception = !matches!(e.kind, ErrKind::Normal(..));
                    let go_on = report(Some(e));
                    if exception {
                        return;
                    }
                    if !go_on {
                        // checkForInterrupt: InterruptedException.
                        report(None);
                        return;
                    }
                }
                TraceOutcome::Stopped => {
                    flush_local_gen_states(self.shared);
                    report(None);
                    return;
                }
                TraceOutcome::Done => {}
            }
            if self.trace_cnt >= self.cfg.num {
                flush_local_gen_states(self.shared);
                report(None);
                return;
            }
        }
    }

    /// `SimulationWorker.run`: returns the first error (if any).
    fn run(&mut self, inits: &mut Vec<VArc<Vec<Value>>>) -> Option<SimErr> {
        let mut first: Option<SimErr> = None;
        let mut deadline: Option<std::time::Instant> = None;
        loop {
            if self.shared.stop.load(Relaxed) {
                flush_local_gen_states(self.shared);
                return first;
            }
            let tc = self.trace_cnt;
            self.shared.gen_traces.fetch_add(1, Relaxed);
            WORKER_TL.with(|w| {
                let mut w = w.borrow_mut();
                w.in_worker = true;
                w.worker_id = self.id as i32;
                w.trace_cnt = tc + 1;
            });
            runtime().diameter.store(tc + 1, Relaxed);
            // Simulator: an ExplorationWorker when debugging.
            let r = if crate::debug::configured() {
                self.explore_random_trace(inits)
            } else {
                self.simulate_random_trace(inits)
            };
            self.trace_cnt += 1;
            match r {
                TraceOutcome::Error(e) if first.is_none() => {
                    flush_local_gen_states(self.shared);
                    // Java's worker keeps generating behaviors (until the main
                    // thread, busy printing the error, interrupts it). For a
                    // bounded number of traces it typically finishes them.
                    // Exceptions (liveness, evaluation errors) end the worker.
                    if !matches!(e.kind, ErrKind::Normal(..))
                        || self.cfg.num == i64::MAX
                        || self.trace_cnt >= self.cfg.num
                    {
                        self.shared.stop.store(true, Relaxed);
                        return Some(e);
                    }
                    first = Some(e);
                    self.live = None;
                    deadline =
                        Some(std::time::Instant::now() + std::time::Duration::from_millis(50));
                    self.drain_deadline = deadline;
                }
                TraceOutcome::Error(_) | TraceOutcome::Done => {}
                TraceOutcome::Stopped => {
                    flush_local_gen_states(self.shared);
                    return first;
                }
            }
            if self.trace_cnt >= self.cfg.num
                || deadline
                    .map(|d| std::time::Instant::now() > d)
                    .unwrap_or(false)
            {
                flush_local_gen_states(self.shared);
                return first;
            }
        }
    }
    fn run_reporting_slice(
        &mut self,
        inits: &[VArc<Vec<Value>>],
        report: &mut dyn FnMut(Option<SimErr>) -> bool,
    ) {
        loop {
            if self.shared.stop.load(Relaxed) {
                flush_local_gen_states(self.shared);
                report(None);
                return;
            }
            let tc = self.trace_cnt;
            self.shared.gen_traces.fetch_add(1, Relaxed);
            WORKER_TL.with(|w| {
                let mut w = w.borrow_mut();
                w.in_worker = true;
                w.worker_id = self.id as i32;
                w.trace_cnt = tc + 1;
            });
            runtime().diameter.store(tc + 1, Relaxed);
            let r = self.simulate_random_trace(inits);
            self.trace_cnt += 1;
            match r {
                TraceOutcome::Error(e) => {
                    flush_local_gen_states(self.shared);
                    let exception = !matches!(e.kind, ErrKind::Normal(..));
                    let go_on = report(Some(e));
                    if exception {
                        return;
                    }
                    if !go_on {
                        report(None);
                        return;
                    }
                }
                TraceOutcome::Stopped => {
                    flush_local_gen_states(self.shared);
                    report(None);
                    return;
                }
                TraceOutcome::Done => {}
            }
            if self.trace_cnt >= self.cfg.num {
                flush_local_gen_states(self.shared);
                report(None);
                return;
            }
        }
    }

    fn run_slice(&mut self, inits: &[VArc<Vec<Value>>]) -> Option<SimErr> {
        let mut first: Option<SimErr> = None;
        let mut deadline: Option<std::time::Instant> = None;
        loop {
            if self.shared.stop.load(Relaxed) {
                flush_local_gen_states(self.shared);
                return first;
            }
            let tc = self.trace_cnt;
            self.shared.gen_traces.fetch_add(1, Relaxed);
            WORKER_TL.with(|w| {
                let mut w = w.borrow_mut();
                w.in_worker = true;
                w.worker_id = self.id as i32;
                w.trace_cnt = tc + 1;
            });
            runtime().diameter.store(tc + 1, Relaxed);
            let r = self.simulate_random_trace(inits);
            self.trace_cnt += 1;
            match r {
                TraceOutcome::Error(e) if first.is_none() => {
                    flush_local_gen_states(self.shared);
                    if !matches!(e.kind, ErrKind::Normal(..))
                        || self.cfg.num == i64::MAX
                        || self.trace_cnt >= self.cfg.num
                    {
                        self.shared.stop.store(true, Relaxed);
                        return Some(e);
                    }
                    first = Some(e);
                    self.live = None;
                    deadline =
                        Some(std::time::Instant::now() + std::time::Duration::from_millis(50));
                    self.drain_deadline = deadline;
                }
                TraceOutcome::Error(_) | TraceOutcome::Done => {}
                TraceOutcome::Stopped => {
                    flush_local_gen_states(self.shared);
                    return first;
                }
            }
            if self.trace_cnt >= self.cfg.num
                || deadline
                    .map(|d| std::time::Instant::now() > d)
                    .unwrap_or(false)
            {
                flush_local_gen_states(self.shared);
                return first;
            }
        }
    }
}

/// `Simulator.isNonContinuableError`: errors that end the simulation even
/// with `-continue` (they likely indicate a bug in the spec).
/// `Simulator.EXPERIMENTAL_LIVENESS_SIMULATION` (the Java system property
/// `tlc2.tool.Simulator.experimentalLiveness`): each worker checks the
/// liveness of a behavior with its own `LiveCheck` (`LiveCheck.checkTrace`)
/// instead of `LiveCheck1`.
fn experimental_live(live: Option<&LiveCheck>) -> Option<LiveCheck> {
    let on = crate::checkpoint::system_property("tlc2.tool.Simulator.experimentalLiveness")
        .is_some_and(|v| v.eq_ignore_ascii_case("true"));
    live.filter(|_| on).map(LiveCheck::new_like)
}

fn is_non_continuable_error(code: i32) -> bool {
    code == ec::TLC_INVARIANT_EVALUATION_FAILED
        || code == ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED
        || code == ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT
}

/// Startup banner (`TLC_MODE_SIMU`).
pub fn print_banner(seed: i64, workers: usize) {
    let p = runtime_params();
    mp::print_message(
        ec::TLC_MODE_SIMU,
        &[
            seed.to_string(),
            workers.to_string(),
            if workers == 1 {
                String::new()
            } else {
                "s".into()
            },
            p.cores,
            p.os_name,
            p.os_version,
            p.os_arch,
            "Rust".into(),
            "".into(),
            "64bit".into(),
            "0".into(),
            "0".into(),
            std::process::id().to_string(),
            "Random".into(),
        ],
    );
}

pub(crate) struct RuntimeParams {
    pub cores: String,
    pub os_name: String,
    pub os_version: String,
    pub os_arch: String,
}

pub(crate) fn runtime_params() -> RuntimeParams {
    RuntimeParams {
        cores: std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .to_string(),
        os_name: match std::env::consts::OS {
            "macos" => "Mac OS X".into(),
            "linux" => "Linux".into(),
            o => o.to_string(),
        },
        os_version: String::new(),
        os_arch: std::env::consts::ARCH.to_string(),
    }
}

/// `Tool.checkPostCondition`: returns the error code (NO_ERROR = 0).
fn check_post_conditions(spec: &Arc<Spec>) -> i32 {
    runtime().level.store(0, Relaxed);
    crate::checker::check_post_conditions(spec).unwrap_or(0)
}

/// `MP.printTLCRuntimeException`: with parameters, the message of its code;
/// otherwise (`Assert.fail(msg)`, EC.GENERAL) `printError(EC.GENERAL, tre)`,
/// i.e. `ECGeneralMsg` ("TLC threw an unexpected exception", disguised as a
/// `java.lang.RuntimeException`).
fn print_eval_error(e: &EvalError) -> i32 {
    match e.code {
        Some(c) => mp::print_error(c, &e.params),
        None => mp::print_error(
            ec::GENERAL,
            &[mp::ec_general_msg("", e.exception_class(), Some(&e.msg))],
        ),
    }
}

/// The state the simulator's workers share (statistics, `TLCGet`'s view).
fn install_shared(sim: &Sim, cfg: &SimConfig, workers: usize, max_depth: i32) -> Arc<Shared> {
    let spec = &sim.spec;
    let shared = Arc::new(Shared {
        depth: if max_depth == i32::MAX { -1 } else { max_depth },
        traces_cfg: (workers as i64).wrapping_mul(cfg.num) as i32,
        deadlock: cfg.check_deadlock,
        seed: cfg.seed,
        aril: 0,
        workers: workers as i32,
        generate: cfg.generate,
        start: std::time::Instant::now(),
        gen_traces: AtomicI64::new(0),
        gen_states: AtomicI64::new(0),
        welford: AtomicI64::new(0),
        stop: AtomicBool::new(false),
        action_recs: sim.action_recs.clone(),
        action_names: sim.action_names.clone(),
        vars: spec.vars.clone(),
    });
    *SHARED.lock().unwrap() = Some(shared.clone());
    SIMULATING.store(true, Relaxed);
    WORKER_TL.with(|w| *w.borrow_mut() = WorkerTl::default());
    shared
}

/// `Simulator.simulate` (after the constructor). `rng` is the main generator
/// (already seeded with seed/aril). Returns the EC error code (0 = success).
pub fn simulate(
    m: &Model,
    live: Option<&LiveCheck>,
    cfg: &SimConfig,
    mut rng: RandomGenerator,
) -> i32 {
    // Simulator.createConfig (at the end of its constructor): the strings of
    // the TLCGet("config") record take their UniqueString tokens (the record
    // itself is built by `sim_tlcget`); its `aril` is still 0 then. (Before `Sim::new`, which builds
    // the action records Java creates later.)
    {
        use tla_front::intern::{intern, intern_all};
        intern_all(tla_front::intern_java::TLCGETSET);
        intern(if cfg.generate { "generate" } else { "simulate" });
        intern(&cfg.seed.to_string());
        intern("0");
        intern(&crate::driver::install_location());
        intern("random");
        crate::value::record_value_clinit();
    }
    let sim = Sim::new(m);
    // Without liveness checking, the simulator does not fingerprint states.
    crate::value::set_unfingerprinted_states(live.is_none());

    let spec = sim.spec.clone();
    let workers = cfg.workers.max(1);
    let seeds: Vec<i64> = (0..workers).map(|_| rng.next_long()).collect();
    let max_depth = if cfg.depth < 0 { i32::MAX } else { cfg.depth };
    let shared = install_shared(&sim, cfg, workers, max_depth);
    *crate::modules::TLCGET_HOOK.write().unwrap() = Some(sim_tlcget);
    let _guard = HookGuard;
    runtime().diameter.store(0, Relaxed);
    let summary = |aril: i64| {
        let gs = shared.gen_states.load(Relaxed);
        let gt = shared.gen_traces.load(Relaxed);
        crate::coverage::report_now();
        if mp::is_tool() {
            mp::print_message(ec::TLC_PROGRESS_SIMU, &[gs.to_string(), gt.to_string()]);
        }
        mp::print_message(
            ec::TLC_STATS_SIMU,
            &[gs.to_string(), cfg.seed.to_string(), aril.to_string()],
        );
    };

    if crate::debug::configured() {
        // TLCGlobals.simulator is set: DebugTool stops at frames.
        let init_node = crate::debug::instance()
            .and_then(|d| d.spec_info())
            .and_then(|i| i.init_action)
            .unwrap_or_else(|| crate::debug::frame::Node::at("", Default::default()));
        let mut labels = vec![sim.info(&Node {
            state: VArc::new(vec![]),
            level: 1,
            action: None,
        })];
        let mut nodes = vec![init_node];
        let mut ctxs = vec![vec![]];
        let mut ce_actions = vec![crate::ce::unknown_action()];
        for a in &m.actions {
            labels.push(a.location(&spec));
            nodes.push(crate::checker::action_node(&spec, a));
            ctxs.push(crate::checker::action_info(&spec, a).ctx.clone());
            ce_actions.push(crate::ce::action_record(&spec, a));
        }
        DBG_SIM.with(|d| {
            *d.borrow_mut() = Some(DbgSim {
                labels,
                nodes,
                ctxs,
                ce_actions,
            })
        });
        crate::debug::activate();
    }
    // tool.checkAssumptions()
    runtime().level.store(0, Relaxed);
    if let Some(code) = crate::driver::check_assumptions(&spec) {
        return code;
    }

    // Initial states.
    let mut raw: Vec<Vec<Option<Value>>> = vec![];
    {
        // tool.getInitStates(): a `new StateVec(0)`.
        let lim = crate::value::vv_limit(0);
        let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
            crate::value::sv_check(raw.len(), lim)?;
            raw.push(st.to_vec());
            Ok(true)
        };
        crate::modules::set_current_state_fp(None);
        runtime().level.store(0, Relaxed);
        // Simulator.simulate: tool.getInitStates(StateVec) (the debugger's
        // init-states frame, whose functor shows no states).
        let r = crate::debug::init_states(|| {
            if crate::coverage::on() {
                let preds = crate::checker::cov_init_preds(&m.init);
                crate::enumerate::init_states_cov(&spec, &preds, &mut sink)
            } else {
                init_states(&spec, &m.init, &mut sink)
            }
        });
        if let Err(e) = r {
            if e.is_stack_overflow() {
                return stack_overflow_exit();
            }
            // Simulator.simulate: no curState yet, MP.printError(EC.GENERAL, e).
            let code =
                mp::print_error_throwable(ec::GENERAL, e.exception_class(), Some(&error_text(&e)));
            summary(0);
            return code;
        }
    }
    shared.gen_states.fetch_add(raw.len() as i64, Relaxed);
    mp::print_message(ec::TLC_COMPUTING_INIT_PROGRESS, &[raw.len().to_string()]);
    let mut inits: Vec<VArc<Vec<Value>>> = vec![];
    for st in &raw {
        let s = match st.iter().cloned().collect::<Option<Vec<Value>>>() {
            Some(s) => s,
            None => {
                let text: String = spec
                    .vars
                    .iter()
                    .zip(st.iter())
                    .map(|(v, x)| {
                        format!(
                            "/\\ {} = {}\n",
                            v,
                            x.as_ref()
                                .map(crate::pretty::ppr)
                                .unwrap_or_else(|| "null".into())
                        )
                    })
                    .collect();
                return mp::print_error(ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL, &[text]);
            }
        };
        runtime().level.store(1, Relaxed);
        sim.set_action(&Node {
            state: VArc::new(vec![]),
            level: 1,
            action: None,
        });
        for (name, inv, ienv) in &m.invariants {
            match sim.holds(inv, ienv, &s, None) {
                Ok(true) => {}
                Ok(false) => {
                    if let Some(code) = state_to_string_fails(&s) {
                        return code;
                    }
                    let s = VArc::new(s);
                    let text =
                        crate::checker::shown_to_string(&spec, &sim.shown(&s, 1, None), None);
                    let err =
                        mp::print_error(ec::TLC_INVARIANT_VIOLATED_INITIAL, &[name.clone(), text]);
                    // checkPostConditionWithCounterExample(new CounterExample(curState))
                    let ce = crate::ce::build(
                        &[crate::ce::Step {
                            num: 1,
                            state: crate::ce::state_record(&spec, &s),
                            action: crate::ce::unknown_action(),
                        }],
                        None,
                        true,
                    );
                    let _ = crate::checker::check_post_conditions_ce(&spec, ce);
                    return err;
                }
                Err(e) => return initial_state_error(&spec, &e, &s, &summary),
            }
        }
        let mut in_model = true;
        for c in &m.constraints {
            match sim.in_model(c, &s, None) {
                Ok(true) => {}
                Ok(false) => {
                    in_model = false;
                    break;
                }
                Err(e) => return initial_state_error(&spec, &e, &s, &summary),
            }
        }
        if in_model {
            if let Err(e) = crate::checker::track_possible(&spec, &s, None, false) {
                return initial_state_error(&spec, &e, &s, &summary);
            }
            inits.push(VArc::new(s));
        }
    }
    if raw.is_empty() {
        return mp::print_error(ec::TLC_NO_STATES_SATISFYING_INIT, &[]);
    }
    if inits.is_empty() {
        return mp::print_error(ec::TLC_NO_STATES_SATISFYING_INIT_AND_CONSTRAINT, &[]);
    }
    mp::print_message(
        ec::TLC_INIT_GENERATED1,
        &[inits.len().to_string(), String::new()],
    );

    let aril = rng.aril;
    let mut result: Option<SimErr> = None;
    // An exception printing a behavior with -continue (see print_behavior).
    let escaped = AtomicBool::new(false);
    // The worker that produced `result`.
    let mut result_worker = 0;
    // The workers have their own random generators; the main thread's
    // (used by the initial states) prints the behaviors (ALIAS) and checks
    // the postconditions.
    crate::modules::park_main_rand();
    if workers > 1 && !crate::debug::configured() {
        for s in &inits {
            for v in s.iter() {
                v.make_immortal();
            }
            VArc::make_immortal(s);
        }
        let ctx = mp::ThreadCtx::current();
        let print_lock = Mutex::new(());
        let inits_ref: &[VArc<Vec<Value>>] = &inits;
        let sim_ref = &sim;
        let shared_ref = &shared;
        let summary_ref = &summary;
        let escaped_ref = &escaped;
        let mut results: Vec<std::thread::Result<Option<SimErr>>> = Vec::with_capacity(workers);
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            for (id, &seed) in seeds.iter().enumerate() {
                let ctx = ctx.clone();
                let print_lock = &print_lock;
                let h = std::thread::Builder::new()
                    .name(format!("TLCSimWorker-{:03}", id))
                    .stack_size(crate::stack::EVAL_STACK)
                    .spawn_scoped(scope, move || {
                        ctx.install();
                        crate::modules::reset_random();
                        crate::modules::set_current_state_fp(None);
                        crate::modules::set_worker_id(Some(id));
                        let mut w = Worker {
                            sim: sim_ref,
                            shared: shared_ref,
                            id,
                            rng: RandomGenerator::new(seed),
                            cfg,
                            max_depth,
                            live,
                            exp_live: experimental_live(live),
                            trace_cnt: 0,
                            last_progress: std::time::Instant::now(),
                            drain_deadline: None,
                        };
                        let r = if cfg.cont {
                            let mut stop: Option<SimErr> = None;
                            w.run_reporting_slice(inits_ref, &mut |res| match res {
                                None => true,
                                Some(e) => match &e.kind {
                                    ErrKind::Normal(code, params)
                                        if !is_non_continuable_error(*code) =>
                                    {
                                        let _g = print_lock.lock().unwrap();
                                        if escaped_ref.load(Relaxed) {
                                            return false;
                                        }
                                        mp::print_error(*code, params);
                                        if !print_behavior(
                                            sim_ref,
                                            &e.trace,
                                            e.partial.as_ref(),
                                            max_depth,
                                        ) {
                                            escaped_ref.store(true, Relaxed);
                                            shared_ref.stop.store(true, Relaxed);
                                            return false;
                                        }
                                        summary_ref(aril);
                                        true
                                    }
                                    _ => {
                                        shared_ref.stop.store(true, Relaxed);
                                        stop = Some(e);
                                        false
                                    }
                                },
                            });
                            stop
                        } else {
                            w.run_slice(inits_ref)
                        };
                        flush_local_gen_states(shared_ref);
                        WORKER_TL.with(|tl| *tl.borrow_mut() = WorkerTl::default());
                        crate::modules::set_worker_id(None);
                        r
                    })
                    .expect("failed to start a TLC simulation worker thread");
                handles.push(h);
            }
            for h in handles {
                results.push(h.join());
            }
        });
        for (id, r) in results.into_iter().enumerate() {
            match r {
                Ok(Some(e)) => {
                    if result.is_none() {
                        result = Some(e);
                        result_worker = id;
                    }
                }
                Ok(None) => {}
                Err(p) => std::panic::resume_unwind(p),
            }
        }
    } else {
        for (id, &seed) in seeds.iter().enumerate() {
            // Each worker thread has its own RandomEnumerableValues RNG (Random(seed)).
            crate::modules::reset_random();
            crate::modules::set_current_state_fp(None);
            let mut w = Worker {
                sim: &sim,
                shared: &shared,
                id,
                rng: RandomGenerator::new(seed),
                cfg,
                max_depth,
                live,
                exp_live: experimental_live(live),
                trace_cnt: 0,
                last_progress: std::time::Instant::now(),
                drain_deadline: None,
            };
            // SimulationWorker is an IdThread: its own TLCSet registers.
            crate::modules::set_worker_id(Some(id));
            let r = if cfg.cont {
                // Simulator.simulate(initStates) with TLCGlobals.continuation:
                // print each safety violation and keep going; stop at an
                // exception or a non-continuable error (printed below).
                let mut stop: Option<SimErr> = None;
                w.run_reporting(&mut inits, &mut |res| match res {
                    None => true,
                    Some(e) => match &e.kind {
                        ErrKind::Normal(code, params) if !is_non_continuable_error(*code) => {
                            crate::modules::with_main_rand(|| {
                                mp::print_error(*code, params);
                                if print_behavior(&sim, &e.trace, e.partial.as_ref(), max_depth) {
                                    summary(aril);
                                    true
                                } else {
                                    escaped.store(true, Relaxed);
                                    false
                                }
                            })
                        }
                        _ => {
                            stop = Some(e);
                            false
                        }
                    },
                });
                stop
            } else {
                w.run(&mut inits)
            };
            flush_local_gen_states(&shared);
            crate::modules::set_worker_id(None);
            if let Some(e) = r {
                result = Some(e);
                result_worker = id;
                break;
            }
            if exit_requested() || escaped.load(Relaxed) {
                break;
            }
        }
    }
    WORKER_TL.with(|w| w.borrow_mut().in_worker = false);
    crate::modules::unpark_main_rand();
    if escaped.load(Relaxed) {
        return ec::GENERAL;
    }

    if let Some(SimErr {
        kind: ErrKind::Runtime(e),
        ..
    }) = &result
    {
        if e.is_stack_overflow() {
            return uncaught_stack_overflow(&shared, result_worker);
        }
    }
    let mut error_code = 0;
    if let Some(err) = &result {
        error_code = err.code();
        match &err.kind {
            ErrKind::Live(_) => summary(aril),
            ErrKind::Runtime(e) if e.eval_exception || !e.is_stateful() => {
                // Not a TLCRuntimeException: MP.ECGeneralMsg("", e).
                mp::print_error(
                    ec::GENERAL,
                    &[mp::ec_general_msg(
                        "",
                        e.exception_class(),
                        Some(&error_text(e)),
                    )],
                );
                if !print_behavior(&sim, &err.trace, err.partial.as_ref(), max_depth) {
                    return ec::GENERAL;
                }
                summary(aril);
            }
            ErrKind::Runtime(e) => {
                print_eval_error(e);
                if !print_behavior(&sim, &err.trace, err.partial.as_ref(), max_depth) {
                    return ec::GENERAL;
                }
            }
            ErrKind::Normal(code, params) => {
                mp::print_error(*code, params);
                if !print_behavior(&sim, &err.trace, err.partial.as_ref(), max_depth) {
                    return ec::GENERAL;
                }
                summary(aril);
            }
        }
    }
    let pc = match &result {
        // checkPostConditionWithCounterExample(result.error().getCounterExample())
        Some(e) if !e.trace.is_empty() => {
            let ce = match &e.kind {
                ErrKind::Live(ce) => ce.clone(),
                _ => sim.ce_of(&e.trace),
            };
            runtime().level.store(0, Relaxed);
            crate::checker::check_post_conditions_ce(&spec, ce).unwrap_or(0)
        }
        _ => check_post_conditions(&spec),
    };
    if pc == ec::TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT {
        // Spec.getPostConditionSpecs throws: TLC reports the
        // TLCRuntimeException (and no statistics).
        if let Some(n) = crate::checker::constant_post_condition(&spec) {
            return mp::print_error(pc, &["post condition".to_string(), n]);
        }
    }
    if ec::error_constant_to_exit_status(pc) > ec::error_constant_to_exit_status(error_code) {
        error_code = pc;
    }
    progress_message(&shared);
    if error_code == 0 {
        summary(aril);
    }
    error_code
}

/// `curState.toString()` in `Simulator.simulate`'s handling of the initial
/// states normalizes sets, which throws for incomparable elements (e.g.
/// differently-typed model values): that exception escapes the simulator to
/// TLC's top-level handler (no summary). Returns its error code.
#[cold]
fn state_to_string_fails(s: &[Value]) -> Option<i32> {
    match s.iter().try_for_each(|v| v.check_to_string_swallow()) {
        Ok(()) => None,
        Err(mut e) => {
            e.eval_exception = false;
            crate::checker::report_failure(&e);
            Some(ec::GENERAL)
        }
    }
}

/// `Simulator.simulate`: an exception while checking an initial state
/// (`EC.TLC_INITIAL_STATE` and the summary).
#[cold]
fn initial_state_error(spec: &Spec, e: &EvalError, s: &[Value], summary: &dyn Fn(i64)) -> i32 {
    if e.is_stack_overflow() {
        return stack_overflow_exit();
    }
    if let Some(code) = state_to_string_fails(s) {
        return code;
    }
    let code = mp::print_error(
        ec::TLC_INITIAL_STATE,
        &[error_text(e), crate::checker::state_to_string(spec, s)],
    );
    summary(0);
    code
}

/// A `StackOverflowError` while `Simulator.simulate` computes and checks
/// the initial states: no `Exception`, so it reaches `TLC.process`, which
/// prints EC.SYSTEM_STACK_OVERFLOW (and no statistics).
#[cold]
fn stack_overflow_exit() -> i32 {
    mp::print_error(ec::SYSTEM_STACK_OVERFLOW, &[])
}

/// A `StackOverflowError` in a simulation worker: `SimulationWorker.run`
/// catches `Exception` only, so the error ends the worker thread (the JVM's
/// default handler prints it, with its stack trace, to stderr) and the
/// worker never posts a result. Java's `Simulator.simulate` then waits for
/// it forever while the progress reporter prints a progress line every
/// minute; the port prints the same line and terminates like TLC's other
/// fatal errors (EC.ExitStatus.ERROR_SYSTEM, no statistics; decision 3,
/// see PORTING.md "Intentional divergences").
#[cold]
fn uncaught_stack_overflow(shared: &Shared, worker: usize) -> i32 {
    use std::io::Write;
    mp::flush();
    let _ = writeln!(
        std::io::stderr(),
        "Exception in thread \"Thread-{}\" java.lang.StackOverflowError",
        worker
    );
    flush_local_gen_states(shared);
    ec::exit_status::ERROR_SYSTEM
}

/// `Simulator.printBehavior(StateVec)`; `partial` is the incompletely
/// specified last state of the behavior (if any). Returns false if printing
/// a state threw (e.g. a bad ALIAS `_format`): the exception (already
/// reported) escapes `Simulator.simulate` to TLC's top-level handler, which
/// ends TLC with EC.GENERAL (no summary, progress or postcondition).
fn print_behavior(
    sim: &Sim,
    trace: &[Node],
    partial: Option<&(Vec<Option<Value>>, usize)>,
    max_depth: i32,
) -> bool {
    crate::checker::take_trace_aborted();
    print_behavior_impl(sim, trace, partial, max_depth);
    !crate::checker::take_trace_aborted()
}

fn print_behavior_impl(
    sim: &Sim,
    trace: &[Node],
    partial: Option<&(Vec<Option<Value>>, usize)>,
    max_depth: i32,
) {
    if trace.is_empty() && partial.is_none() {
        return;
    }
    if max_depth == i32::MAX {
        mp::print_message(ec::TLC_ERROR_STATE, &[]);
        let text = match partial {
            Some((st, _)) => crate::checker::partial_state_to_string(&sim.spec, st),
            None => crate::checker::state_to_string(&sim.spec, &trace.last().unwrap().state),
        };
        mp::print_state(ec::TLC_STATE_PRINT1, &[String::new(), text]);
        return;
    }
    mp::print_error(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT, &[]);
    let nodes: Vec<&Node> = trace.iter().collect();
    let n = nodes.len();
    sim.print_nodes(&nodes, &|i| Some((i + 1).min(n - 1)));
    if let Some((st, ai)) = partial {
        let info = sim.m.actions[*ai].location(&sim.spec);
        crate::checker::print_partial_state(&sim.spec, n + 1, &info, st);
    }
}

/// Entry point from the driver (TLC.process, RunMode.SIMULATE): seeds the
/// main generator like TLC and runs the simulator. Returns the EC code.
pub fn run(
    built: &crate::driver::Built,
    live: Option<&LiveCheck>,
    opts: &crate::driver::Options,
    seed: i64,
) -> i32 {
    let mut rng = RandomGenerator::new(0);
    if opts.seed.is_none() {
        rng.set_seed(seed);
    } else {
        rng.set_seed_aril(seed, opts.sim.aril);
    }
    let cfg = SimConfig {
        depth: opts.sim.depth,
        num: opts.sim.num,
        file: opts.sim.file.clone(),
        seed,
        aril: opts.sim.aril,
        workers: opts.workers,
        check_deadlock: built.model.check_deadlock,
        generate: opts.sim.generate,
        cont: opts.cont,
    };
    simulate(&built.model, live, &cfg, rng)
}

// ------------------------------------------------- SimulationWorker (API)

/// A state of a `SimulationWorkerError`'s `stateTrace`: the values of the
/// variables (`None`: the variable has no value) and the state's level.
#[derive(Clone, Debug)]
pub struct WorkerTraceState {
    pub vals: Vec<Option<Value>>,
    pub level: i32,
}

/// `SimulationWorkerError`.
#[derive(Debug)]
pub struct SimulationWorkerError {
    /// `errorCode` (0 for an exception).
    pub error_code: i32,
    pub parameters: Vec<String>,
    pub state_trace: Vec<WorkerTraceState>,
    /// The message of the exception (evaluation error, liveness violation)
    /// that ended the worker.
    pub exception: Option<String>,
}

/// `SimulationWorkerResult`: `None` is `SimulationWorkerResult.OK`.
pub type SimulationWorkerResult = Option<SimulationWorkerError>;

/// The statistics a worker updates (`numOfGenStates`, `numOfGenTraces`,
/// `m2AndMean`).
#[derive(Clone, Copy, Debug, Default)]
pub struct WorkerStatistics {
    pub num_of_gen_states: i64,
    pub num_of_gen_traces: i64,
    pub m2_and_mean: i64,
}

impl SimErr {
    fn to_worker_error(&self) -> SimulationWorkerError {
        let mut state_trace: Vec<WorkerTraceState> = self
            .trace
            .iter()
            .map(|n| WorkerTraceState {
                vals: n.state.iter().cloned().map(Some).collect(),
                level: n.level,
            })
            .collect();
        if let Some((st, _)) = &self.partial {
            let level = self.trace.last().map_or(1, |n| n.level + 1);
            state_trace.push(WorkerTraceState {
                vals: st.clone(),
                level,
            });
        }
        let (error_code, parameters, exception) = match &self.kind {
            ErrKind::Normal(c, p) => (*c, p.clone(), None),
            ErrKind::Live(_) => (0, vec![], Some("LiveException".to_string())),
            ErrKind::Runtime(e) => (0, vec![], Some(error_text(e))),
        };
        SimulationWorkerError {
            error_code,
            parameters,
            state_trace,
            exception,
        }
    }
}

/// `new SimulationWorker(0, tool, resultQueue, seed, maxTraceDepth,
/// maxTraceNum, checkDeadlock, null, liveCheck)`, `start(initStates)` and
/// `join()`: generates behaviors from `init_states` on the current thread.
/// `result_queue` receives the worker's results in order; it returns false
/// to interrupt the worker (`worker.interrupt()`). Returns the statistics.
#[allow(clippy::too_many_arguments)]
pub fn run_simulation_worker(
    m: &Model,
    live: Option<&LiveCheck>,
    init_states: &[Vec<Value>],
    seed: i64,
    max_trace_depth: i32,
    max_trace_num: i64,
    check_deadlock: bool,
    result_queue: &mut dyn FnMut(SimulationWorkerResult) -> bool,
) -> WorkerStatistics {
    let sim = Sim::new(m);
    let cfg = SimConfig {
        depth: max_trace_depth,
        num: max_trace_num,
        file: None,
        seed,
        aril: 0,
        workers: 1,
        check_deadlock,
        generate: false,
        cont: false,
    };
    let shared = install_shared(&sim, &cfg, 1, max_trace_depth);
    *crate::modules::TLCGET_HOOK.write().unwrap() = Some(sim_tlcget);
    let _guard = HookGuard;
    let mut inits: Vec<VArc<Vec<Value>>> = init_states.iter().cloned().map(VArc::new).collect();
    let mut w = Worker {
        sim: &sim,
        shared: &shared,
        id: 0,
        rng: RandomGenerator::new(seed),
        cfg: &cfg,
        max_depth: max_trace_depth,
        live,
        exp_live: experimental_live(live),
        trace_cnt: 0,
        last_progress: std::time::Instant::now(),
        drain_deadline: None,
    };
    crate::modules::set_worker_id(Some(0));
    w.run_reporting(&mut inits, &mut |r| {
        result_queue(r.map(|e| e.to_worker_error()))
    });
    flush_local_gen_states(&shared);
    crate::modules::set_worker_id(None);
    WorkerStatistics {
        num_of_gen_states: shared.gen_states.load(Relaxed),
        num_of_gen_traces: shared.gen_traces.load(Relaxed),
        m2_and_mean: shared.welford.load(Relaxed),
    }
}

/// `SimulationWorker.getTrace(t)` for the behavior `states` (the initial
/// state first, `t` last, each state the predecessor of the next): the
/// indices of the states of the returned trace, from which the finite
/// stuttering steps (a state equal to its predecessor) are dropped. The
/// i-th state of the trace gets level i + 1 and the (i-1)-th as its
/// predecessor.
pub fn get_trace<S>(states: &[S], equals: impl Fn(&S, &S) -> bool) -> Vec<usize> {
    let mut out = Vec::with_capacity(states.len());
    for (i, t) in states.iter().enumerate() {
        if i > 0 && equals(t, &states[i - 1]) {
            continue;
        }
        out.push(i);
    }
    out
}

/// `Simulator.printBehavior(TLCRuntimeException, StateVec)` of a simulator
/// for `m` that runs with `-depth trace_depth` (-1: unbounded): prints the
/// exception and the behavior `trace` (the initial state first).
pub fn print_behavior_with_exception(
    m: &Model,
    trace_depth: i32,
    exception: &EvalError,
    trace: &[Vec<Value>],
) {
    let sim = Sim::new(m);
    let max_depth = if trace_depth < 0 {
        i32::MAX
    } else {
        trace_depth
    };
    let nodes: Vec<Node> = trace
        .iter()
        .enumerate()
        .map(|(i, s)| Node {
            state: VArc::new(s.clone()),
            level: i as i32 + 1,
            action: None,
        })
        .collect();
    print_eval_error(exception);
    print_behavior(&sim, &nodes, None, max_depth);
}

//! Random simulation (port of `tlc2.tool.Simulator` and `SimulationWorker`).
//!
//! Workers run sequentially (Java runs them as threads); each one derives its
//! random choices from its own `RandomGenerator` seeded with `rng.nextLong()`
//! of the main generator, exactly like Java, so a single-worker run with a
//! given `-seed` reproduces Java's behaviors.

use crate::varc::VArc;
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
use std::sync::atomic::Ordering::Relaxed;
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
    in_worker: bool,
    worker_id: i32,
    /// `getTraceCnt()` of the running worker.
    trace_cnt: i64,
    gen_traces: i64,
    gen_states: i64,
    welford: i64,
    /// Action names of the behavior leading to the state `TLCGet("stats")` is
    /// evaluated in.
    behavior: Vec<String>,
    /// `s0.getAction()` for `TLCGet("action")`.
    action: Option<Value>,
    /// The behavior up to s0 (states and indices into `action_recs`) for
    /// `TLCExt!Trace`.
    trace: Vec<(VArc<Vec<Value>>, usize)>,
    action_recs: Vec<Value>,
    vars: Vec<crate::value::IStr>,
}

/// `TLCExt!Trace` in simulation mode (`Simulator.getTrace(s0)`): the current
/// behavior without finite stuttering; each state as a record with its
/// `_action`. None if not simulating.
pub fn sim_trace(ctx: &Ctx) -> Option<VResult<Value>> {
    let g = SHARED.lock().unwrap();
    let s = g.as_ref()?;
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
    if s.trace.is_empty() {
        return Some(Ok(Value::tuple(vec![mk(&s0, 0)])));
    }
    let mut out: Vec<Value> = vec![];
    for (i, (st, a)) in s.trace.iter().enumerate() {
        if i > 0 && states_equal(&s.trace[i - 1].0, st) {
            continue;
        }
        out.push(mk(st, *a));
    }
    Some(Ok(Value::tuple(out)))
}

static SHARED: Mutex<Option<Shared>> = Mutex::new(None);

thread_local! {
    /// Index of the action that generated the successor whose action
    /// constraints are being evaluated (`s1.getAction()`).
    static SUCC_ACTION: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// For `TLCExt!PickSuccessor` in simulation: `s1.getAction()` as its name and
/// `Action.toString()`.
pub fn pick_successor_action() -> Option<(String, String)> {
    let ai = SUCC_ACTION.with(|a| a.get())?;
    let g = SHARED.lock().unwrap();
    let r = g.as_ref()?.action_recs.get(ai + 1)?.clone();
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
pub fn is_simulating() -> bool {
    SHARED.lock().unwrap().is_some()
}

fn with_shared<R>(f: impl FnOnce(&mut Shared) -> R) -> Option<R> {
    SHARED.lock().unwrap().as_mut().map(f)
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
    let trace = with_shared(|s| s.trace.clone())?;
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
    let trace = with_shared(|s| s.trace.clone())?;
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
    let g = SHARED.lock().unwrap();
    let s = g.as_ref()?;
    Some(match key {
        "diameter" => Ok(if s.in_worker {
            int(s.trace_cnt)
        } else {
            Value::Int(0)
        }),
        // mainChecker is null: Java's NPE surfaces through MethodValue.
        "generated" | "distinct" | "queue" => {
            let mut e = EvalError::code(ec::TLC_MODULE_TLCGET_UNDEFINED, vec![key.to_string()]);
            e.eval_exception = false;
            Err(e)
        }
        "action" => Ok(s.action.clone().unwrap_or_else(|| {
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
            ("install", Value::str("")),
            ("sched", Value::str("random")),
        ])),
        "stats" => {
            let mut counts: Vec<(String, i64)> = vec![];
            for n in &s.behavior {
                match counts.iter_mut().find(|(k, _)| k == n) {
                    Some(e) => e.1 += 1,
                    None => counts.push((n.clone(), 1)),
                }
            }
            let actions = Value::record(
                counts
                    .into_iter()
                    .map(|(n, c)| (intern(&n), int(c)))
                    .collect(),
            );
            let mean = s.welford & 0xFFFF_FFFF;
            let m2 = ((s.welford as u64) >> 32) as i64;
            Ok(rec(vec![
                ("traces", int(s.gen_traces)),
                ("duration", int(s.start.elapsed().as_secs() as i64)),
                ("generated", int(s.gen_states)),
                (
                    "behavior",
                    rec(vec![("actions", actions), ("id", int(s.gen_traces))]),
                ),
                (
                    "worker",
                    Value::Int(if s.in_worker { s.worker_id } else { 0 }),
                ),
                ("distinct", Value::Int(-1)),
                ("distinctvalues", Value::Int(-1)),
                ("retries", Value::Int(-1)),
                ("actions", rec(vec![])),
                ("levelmean", int(mean)),
                (
                    "levelvariance",
                    int(java_round(m2 as f64 / (s.gen_traces as f64 + 1.0))),
                ),
            ]))
        }
        _ => return None,
    })
}

struct HookGuard;
impl Drop for HookGuard {
    fn drop(&mut self) {
        *crate::modules::TLCGET_HOOK.write().unwrap() = None;
        *SHARED.lock().unwrap() = None;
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
}

/// Name and location of the action attached to initial states
/// (`Tool.getInitStates`: the last init conjunct).
pub(crate) fn init_action_info(spec: &Spec, init: &IrRef) -> (Option<String>, String, IrRef) {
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
        let init_info = init_action_info(&spec, &m.init);
        let mut action_recs = vec![action_record(
            &spec,
            init_info.0.as_deref(),
            Some(&init_info.2),
        )];
        for a in &m.actions {
            action_recs.push(action_record(&spec, a.name.as_deref(), Some(&a.ir)));
        }
        Sim {
            m,
            spec,
            init_info,
            action_recs,
        }
    }

    /// Make `node`'s action the one `TLCGet("action")` reports.
    fn set_action(&self, n: &Node) {
        let v = self.action_recs[n.action.map(|a| a + 1).unwrap_or(0)].clone();
        with_shared(|s| s.action = Some(v));
    }

    fn fingerprint(&self, s: &[Value]) -> VResult<u64> {
        crate::checker::state_fingerprint(&self.spec, &self.m.fp, s)
    }

    fn holds(&self, ir: &IrRef, env: &Env, s0: &[Value], s1: Option<&[Value]>) -> VResult<bool> {
        let ctx = Ctx::new(
            &self.spec,
            StateView::Full(s0),
            s1.map(StateView::Full).unwrap_or(StateView::None),
        );
        crate::coverage::with_cur(crate::coverage::NONE, || {
            crate::eval::eval_bool(&ctx, ir, env)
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

    fn action_name(&self, n: &Node) -> String {
        match n.action {
            None => self
                .init_info
                .0
                .clone()
                .unwrap_or_else(|| "UnnamedAction".into()),
            Some(a) => self.m.actions[a]
                .name
                .clone()
                .unwrap_or_else(|| "UnnamedAction".into()),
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
            with_shared(|s| s.trace = prefix);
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

/// `SimulationWorker.getTrace`: drop finite stuttering steps and renumber.
fn compress(path: &[Node]) -> Vec<Node> {
    get_trace(path, |a, b| states_equal(&a.state, &b.state))
        .into_iter()
        .enumerate()
        .map(|(k, i)| {
            let mut c = path[i].clone();
            c.level = k as i32 + 1;
            c
        })
        .collect()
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
    id: usize,
    rng: RandomGenerator,
    cfg: &'a SimConfig,
    max_depth: i32,
    live: Option<&'a LiveCheck>,
    trace_cnt: i64,
    progress: &'a mut Progress,
    /// After an error: when the main thread would have interrupted the worker.
    drain_deadline: Option<std::time::Instant>,
}

struct Progress {
    last: std::time::Instant,
}

fn progress_message() {
    let (gs, gt, w) = with_shared(|s| (s.gen_states, s.gen_traces, s.welford)).unwrap_or((0, 0, 0));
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
        let trace_with = |t: Node| {
            let mut p = path.to_vec();
            p.push(t);
            compress(&p)
        };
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
                return Err(SimErr {
                    kind: ErrKind::Normal(ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT, params),
                    trace: compress(path),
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
        with_shared(|s| s.gen_states += 1);
        if crate::debug::need_states() {
            crate::debug::set_successor(Some(Arc::new(crate::debug::Snap {
                vals: Arc::new(t.iter().cloned().map(Some).collect()),
                level: tlevel as i64,
                action: Some(crate::checker::action_info(&sim.spec, &sim.m.actions[ai])),
                pred: crate::debug::current(),
            })));
        }
        // Invariants (evaluated in t: TLCGet("level") is t's level).
        let tname = sim.action_name(&tnode);
        sim.set_action(&tnode);
        let push = || {
            let tn = tname.clone();
            let st = t.clone();
            with_shared(|s| {
                s.behavior.push(tn);
                s.trace.push((st, ai + 1));
            });
        };
        let pop = || {
            with_shared(|s| {
                s.behavior.pop();
                s.trace.pop();
            });
        };
        push();
        runtime().level.store(tlevel as i64, Relaxed);
        for (name, inv, ienv) in &sim.m.invariants {
            // DebugTool.isValid(Action, state): state level.
            crate::debug::set_mode(crate::debug::Mode::State);
            match sim.holds(inv, ienv, &t, None) {
                Ok(true) => {}
                Ok(false) => {
                    pop();
                    return Err(SimErr {
                        kind: ErrKind::Normal(
                            ec::TLC_INVARIANT_VIOLATED_BEHAVIOR,
                            vec![name.clone()],
                        ),
                        trace: trace_with(tnode),
                        partial: None,
                    });
                }
                Err(e) => {
                    pop();
                    return Err(SimErr {
                        kind: ErrKind::Normal(
                            ec::TLC_INVARIANT_EVALUATION_FAILED,
                            vec![name.clone(), error_text(&e)],
                        ),
                        trace: trace_with(tnode),
                        partial: None,
                    });
                }
            }
        }
        pop();
        sim.set_action(cur);
        runtime().level.store(cur.level as i64, Relaxed);
        for (name, act, aenv) in &sim.m.implied_actions {
            match sim.holds(act, aenv, &cur.state, Some(&t)) {
                Ok(true) => {}
                Ok(false) => {
                    return Err(SimErr {
                        kind: ErrKind::Normal(
                            ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR,
                            vec![name.clone()],
                        ),
                        trace: trace_with(tnode),
                        partial: None,
                    });
                }
                Err(e) => {
                    return Err(SimErr {
                        kind: ErrKind::Normal(
                            ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED,
                            vec![name.clone(), error_text(&e)],
                        ),
                        trace: trace_with(tnode),
                        partial: None,
                    });
                }
            }
        }
        let rt = |e: EvalError| SimErr {
            kind: ErrKind::Runtime(e),
            trace: compress(path),
            partial: None,
        };
        runtime().level.store(tlevel as i64, Relaxed);
        sim.set_action(&tnode);
        push();
        for c in &sim.m.constraints {
            crate::debug::set_mode(crate::debug::Mode::State);
            let r = sim.holds(c, &Env::empty(), &t, None);
            if !matches!(r, Ok(true)) {
                pop();
                runtime().level.store(cur.level as i64, Relaxed);
                if !r.map_err(rt)? {
                    return Ok(());
                }
            }
        }
        // _POSSIBLE state-level predicates are tracked as (always TRUE) constraints.
        let r = crate::checker::track_possible(&sim.spec, &t, None, false);
        pop();
        r.map_err(rt)?;
        runtime().level.store(cur.level as i64, Relaxed);
        sim.set_action(cur);
        SUCC_ACTION.with(|a| a.set(Some(ai)));
        for c in &sim.m.action_constraints {
            let r = sim.holds(c, &Env::empty(), &cur.state, Some(&t));
            if !matches!(r, Ok(true)) {
                SUCC_ACTION.with(|a| a.set(None));
                if !r.map_err(rt)? {
                    return Ok(());
                }
            }
        }
        SUCC_ACTION.with(|a| a.set(None));
        crate::checker::track_possible(&sim.spec, &cur.state, Some(&t), true).map_err(rt)?;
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
                        if !sim.holds(c, &Env::empty(), &s, None)? {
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
                        err = Some(SimErr {
                            kind: ErrKind::Runtime(e),
                            trace: compress(&path),
                            partial: None,
                        });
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
                    return TraceOutcome::Error(SimErr {
                        kind: ErrKind::Normal(ec::TLC_DEADLOCK_REACHED, vec![]),
                        trace: compress(&path),
                        partial: None,
                    });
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
                let sim = self.sim;
                let names: Vec<String> = path[1..].iter().map(|n| sim.action_name(n)).collect();
                let tr: Vec<(VArc<Vec<Value>>, usize)> = path
                    .iter()
                    .map(|n| (n.state.clone(), n.action.map(|a| a + 1).unwrap_or(0)))
                    .collect();
                with_shared(|s| {
                    s.behavior = names;
                    s.trace = tr;
                });
                runtime()
                    .level
                    .store(path.last().unwrap().level as i64, Relaxed);
                sim.set_action(path.last().unwrap());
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

    fn set_current(&self, path: &[Node]) {
        let cur = path.last().unwrap();
        runtime().level.store(cur.level as i64, Relaxed);
        let name = self.sim.action_name(cur);
        let st = cur.state.clone();
        let a = cur.action.map(|a| a + 1).unwrap_or(0);
        let fresh = path.len() == 1;
        with_shared(|s| {
            if fresh {
                s.behavior.clear();
                s.trace.clear();
            } else {
                s.behavior.push(name);
            }
            s.trace.push((st, a));
        });
        self.sim.set_action(cur);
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
                || self
                    .drain_deadline
                    .map(|d| std::time::Instant::now() > d)
                    .unwrap_or(false)
            {
                return TraceOutcome::Stopped;
            }
            if self.progress.last.elapsed().as_secs() >= 60 {
                progress_message();
                self.progress.last = std::time::Instant::now();
            }
            crate::eval::clear_deferred();
            let mut next: Vec<Node> = vec![];
            let mut index = self.random_index(all);
            let p = self.rng.next_prime() as usize;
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
                        next_states(&sim.spec, &a.ir, &a.env, &cur, &mut sink2)
                    })
                };
                if let Some(e) = err {
                    return TraceOutcome::Error(e);
                }
                if let Err(e) = r {
                    return TraceOutcome::Error(SimErr {
                        kind: ErrKind::Runtime(e),
                        trace: compress(&path),
                        partial: None,
                    });
                }
                if !next.is_empty() {
                    break;
                }
                index = (index + p) % all;
            }
            if next.is_empty() {
                if self.cfg.check_deadlock {
                    return TraceOutcome::Error(SimErr {
                        kind: ErrKind::Normal(ec::TLC_DEADLOCK_REACHED, vec![]),
                        trace: compress(&path),
                        partial: None,
                    });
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
        if let Some(lc) = self.live {
            let trace = compress(&path);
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
        let tl = (self.max_depth as i64).min(path.last().unwrap().level as i64);
        with_shared(|s| {
            let acc = s.welford;
            let mut mean = (acc & 0xFFFF_FFFF) as i32;
            let mut m2 = ((acc as u64) >> 32) as i64;
            let delta = tl - mean as i64;
            mean = (mean as i64 + delta / s.gen_traces.max(1)) as i32;
            m2 = m2.wrapping_add(delta.wrapping_mul(tl - mean as i64));
            s.welford = (m2 << 32) | (mean as i64 & 0xFFFF_FFFF);
        });
        if let Some(f) = &self.cfg.file {
            self.write_trace_file(f, &path);
        }
        TraceOutcome::Done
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
            let tc = self.trace_cnt;
            with_shared(|s| {
                s.gen_traces += 1;
                s.in_worker = true;
                s.worker_id = self.id as i32;
                s.trace_cnt = tc + 1;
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
                    report(None);
                    return;
                }
                TraceOutcome::Done => {}
            }
            if self.trace_cnt >= self.cfg.num {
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
            let tc = self.trace_cnt;
            with_shared(|s| {
                s.gen_traces += 1;
                s.in_worker = true;
                s.worker_id = self.id as i32;
                s.trace_cnt = tc + 1;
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
                    // Java's worker keeps generating behaviors (until the main
                    // thread, busy printing the error, interrupts it). For a
                    // bounded number of traces it typically finishes them.
                    // Exceptions (liveness, evaluation errors) end the worker.
                    if !matches!(e.kind, ErrKind::Normal(..))
                        || self.cfg.num == i64::MAX
                        || self.trace_cnt >= self.cfg.num
                    {
                        return Some(e);
                    }
                    first = Some(e);
                    self.live = None;
                    deadline =
                        Some(std::time::Instant::now() + std::time::Duration::from_millis(50));
                    self.drain_deadline = deadline;
                }
                TraceOutcome::Error(_) | TraceOutcome::Done => {}
                TraceOutcome::Stopped => return first,
            }
            if self.trace_cnt >= self.cfg.num
                || deadline
                    .map(|d| std::time::Instant::now() > d)
                    .unwrap_or(false)
            {
                return first;
            }
        }
    }
}

/// `Simulator.isNonContinuableError`: errors that end the simulation even
/// with `-continue` (they likely indicate a bug in the spec).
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
fn install_shared(sim: &Sim, cfg: &SimConfig, workers: usize, max_depth: i32) {
    let spec = &sim.spec;
    *SHARED.lock().unwrap() = Some(Shared {
        depth: if max_depth == i32::MAX { -1 } else { max_depth },
        traces_cfg: (workers as i64).wrapping_mul(cfg.num) as i32,
        deadlock: cfg.check_deadlock,
        seed: cfg.seed,
        aril: 0,
        workers: workers as i32,
        generate: cfg.generate,
        start: std::time::Instant::now(),
        in_worker: false,
        worker_id: 0,
        trace_cnt: 0,
        gen_traces: 0,
        gen_states: 0,
        welford: 0,
        behavior: vec![],
        action: None,
        trace: vec![],
        action_recs: sim.action_recs.clone(),
        vars: spec.vars.clone(),
    });
}

/// `Simulator.simulate` (after the constructor). `rng` is the main generator
/// (already seeded with seed/aril). Returns the EC error code (0 = success).
pub fn simulate(
    m: &Model,
    live: Option<&LiveCheck>,
    cfg: &SimConfig,
    mut rng: RandomGenerator,
) -> i32 {
    let sim = Sim::new(m);
    // Without liveness checking, the simulator does not fingerprint states.
    crate::value::set_unfingerprinted_states(live.is_none());

    let spec = sim.spec.clone();
    let workers = cfg.workers.max(1);
    let seeds: Vec<i64> = (0..workers).map(|_| rng.next_long()).collect();
    let max_depth = if cfg.depth < 0 { i32::MAX } else { cfg.depth };
    install_shared(&sim, cfg, workers, max_depth);
    *crate::modules::TLCGET_HOOK.write().unwrap() = Some(sim_tlcget);
    let _guard = HookGuard;
    runtime().diameter.store(0, Relaxed);
    let summary = |aril: i64| {
        let (gs, gt) = with_shared(|s| (s.gen_states, s.gen_traces)).unwrap_or((0, 0));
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
            // Simulator.simulate: no curState yet, MP.printError(EC.GENERAL, e).
            let code =
                mp::print_error_throwable(ec::GENERAL, e.exception_class(), Some(&error_text(&e)));
            summary(0);
            return code;
        }
    }
    with_shared(|s| s.gen_states += raw.len() as i64);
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
                Err(e) => {
                    let code = mp::print_error(
                        ec::TLC_INITIAL_STATE,
                        &[error_text(&e), crate::checker::state_to_string(&spec, &s)],
                    );
                    summary(0);
                    return code;
                }
            }
        }
        let mut in_model = true;
        for c in &m.constraints {
            match sim.holds(c, &Env::empty(), &s, None) {
                Ok(true) => {}
                Ok(false) => {
                    in_model = false;
                    break;
                }
                Err(e) => {
                    let code = mp::print_error(
                        ec::TLC_INITIAL_STATE,
                        &[error_text(&e), crate::checker::state_to_string(&spec, &s)],
                    );
                    summary(0);
                    return code;
                }
            }
        }
        if in_model {
            if let Err(e) = crate::checker::track_possible(&spec, &s, None, false) {
                let code = mp::print_error(
                    ec::TLC_INITIAL_STATE,
                    &[error_text(&e), crate::checker::state_to_string(&spec, &s)],
                );
                summary(0);
                return code;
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
    let mut progress = Progress {
        last: std::time::Instant::now(),
    };
    let mut result: Option<SimErr> = None;
    // The workers have their own random generators; the main thread's
    // (used by the initial states) prints the behaviors (ALIAS) and checks
    // the postconditions.
    crate::modules::park_main_rand();
    for (id, &seed) in seeds.iter().enumerate() {
        // Each worker thread has its own RandomEnumerableValues RNG (Random(seed)).
        crate::modules::reset_random();
        crate::modules::set_current_state_fp(None);
        let mut w = Worker {
            sim: &sim,
            id,
            rng: RandomGenerator::new(seed),
            cfg,
            max_depth,
            live,
            trace_cnt: 0,
            progress: &mut progress,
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
                            print_behavior(&sim, &e.trace, e.partial.as_ref(), max_depth);
                            summary(aril);
                        });
                        true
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
        crate::modules::set_worker_id(None);
        if let Some(e) = r {
            result = Some(e);
            break;
        }
        if exit_requested() {
            break;
        }
    }
    with_shared(|s| s.in_worker = false);
    crate::modules::unpark_main_rand();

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
                print_behavior(&sim, &err.trace, err.partial.as_ref(), max_depth);
                summary(aril);
            }
            ErrKind::Runtime(e) => {
                print_eval_error(e);
                print_behavior(&sim, &err.trace, err.partial.as_ref(), max_depth);
            }
            ErrKind::Normal(code, params) => {
                mp::print_error(*code, params);
                print_behavior(&sim, &err.trace, err.partial.as_ref(), max_depth);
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
    progress_message();
    if error_code == 0 {
        summary(aril);
    }
    error_code
}

/// `Simulator.printBehavior(StateVec)`; `partial` is the incompletely
/// specified last state of the behavior (if any).
fn print_behavior(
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
    install_shared(&sim, &cfg, 1, max_trace_depth);
    *crate::modules::TLCGET_HOOK.write().unwrap() = Some(sim_tlcget);
    let _guard = HookGuard;
    let mut inits: Vec<VArc<Vec<Value>>> = init_states.iter().cloned().map(VArc::new).collect();
    let mut progress = Progress {
        last: std::time::Instant::now(),
    };
    let mut w = Worker {
        sim: &sim,
        id: 0,
        rng: RandomGenerator::new(seed),
        cfg: &cfg,
        max_depth: max_trace_depth,
        live,
        trace_cnt: 0,
        progress: &mut progress,
        drain_deadline: None,
    };
    crate::modules::set_worker_id(Some(0));
    w.run_reporting(&mut inits, &mut |r| {
        result_queue(r.map(|e| e.to_worker_error()))
    });
    crate::modules::set_worker_id(None);
    with_shared(|s| WorkerStatistics {
        num_of_gen_states: s.gen_states,
        num_of_gen_traces: s.gen_traces,
        m2_and_mean: s.welford,
    })
    .unwrap_or_default()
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

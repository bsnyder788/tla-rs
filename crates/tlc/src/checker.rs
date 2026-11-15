//! Breadth-first model checker (port of `tlc2.tool.ModelChecker` / `Worker`).

use crate::compile::Spec;
use crate::ec;
use crate::enumerate::{init_states, next_states};
use crate::eval::*;
use crate::fp64::Fp64;
use crate::ir::*;
use crate::mp;
use crate::value::*;
use std::collections::{HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Arc;

/// Fingerprints are already uniformly distributed: identity hashing.
#[derive(Default)]
pub struct IdHasher(u64);
impl Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = x;
    }
}
pub type FpSet = HashSet<u64, BuildHasherDefault<IdHasher>>;

/// A subaction of the next-state relation (TLC `Action`).
#[derive(Clone)]
pub struct Action {
    pub name: Option<String>,
    pub params: Vec<Value>,
    pub ir: IrRef,
    pub env: Env,
    /// Location to print instead of the IR's (INSTANCE substitution node).
    pub loc: Option<(tla_front::ast::Span, u32)>,
    /// The operator the action was obtained from (`Action.opDef`).
    pub op: Option<OpId>,
}

impl Action {
    pub fn location(&self, spec: &Spec) -> String {
        let name = self.name.clone().unwrap_or_else(|| "Action".to_string());
        let params = if self.params.is_empty() {
            String::new()
        } else {
            format!(
                "({})",
                self.params
                    .iter()
                    .map(|p| p.to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            )
        };
        let loc = match self.loc {
            Some((sp, m)) => format!(
                "line {}, col {} to line {}, col {} of module {}",
                sp.line,
                sp.col,
                sp.end_line,
                sp.end_col.saturating_sub(1),
                spec.module_names
                    .get(m as usize)
                    .map(|s| s.as_str())
                    .unwrap_or("?")
            ),
            None => location(spec, &self.ir),
        };
        format!("<{}{} {}>", name, params, loc)
    }
}

/// The cost model of a property/constraint/action (coverage only).
fn cov_root(f: impl FnOnce(&crate::coverage::Model) -> Option<u32>) -> Option<u32> {
    if !crate::coverage::on() {
        return None;
    }
    crate::coverage::with_model(f).flatten()
}

/// The initial predicates (`getInitStateSpec()`) with their cost models.
pub fn cov_init_preds(init: &IrRef) -> Vec<(IrRef, Env, u32)> {
    let roots = crate::coverage::with_model(|m| m.inits.clone()).unwrap_or_default();
    let items: Vec<IrRef> = match &init.kind {
        IrKind::And(items) if items.len() > 1 && items[0].span == init.span => items.clone(),
        _ => vec![init.clone()],
    };
    items
        .into_iter()
        .enumerate()
        .map(|(i, it)| {
            let r = roots.get(i).copied().unwrap_or(crate::coverage::NONE);
            match &it.kind {
                IrKind::Closed(e, env) => (e.clone(), env.clone(), r),
                _ => (it.clone(), Env::empty(), r),
            }
        })
        .collect()
}

pub fn location(spec: &Spec, ir: &Ir) -> String {
    let s = ir.span;
    format!(
        "line {}, col {} to line {}, col {} of module {}",
        s.line,
        s.col,
        s.end_line,
        s.end_col.saturating_sub(1),
        spec.module_names
            .get(ir.module as usize)
            .map(|s| s.as_str())
            .unwrap_or("?")
    )
}

pub struct Model {
    pub spec: Arc<Spec>,
    pub init: IrRef,
    pub actions: Vec<Action>,
    pub invariants: Vec<(String, IrRef, Env)>,
    pub implied_actions: Vec<(String, IrRef, Env)>,
    /// State-level properties checked on initial states only.
    pub implied_inits: Vec<(String, IrRef, Env)>,
    pub constraints: Vec<IrRef>,
    pub action_constraints: Vec<IrRef>,
    pub check_deadlock: bool,
    pub fp: Fp64,
}

/// Split the next-state relation into subactions (TLC `Spec.processActions`).
/// Split the next-state relation into subactions (port of Tool.getActions /
/// getActionsAppl).
pub fn split_actions(
    spec: &Arc<Spec>,
    ir: &IrRef,
    env: &Env,
    name: Option<(String, Vec<Value>)>,
    out: &mut Vec<Action>,
) {
    split_actions_op(spec, ir, env, name, None, out)
}

fn split_actions_op(
    spec: &Arc<Spec>,
    ir: &IrRef,
    env: &Env,
    name: Option<(String, Vec<Value>)>,
    opdef: Option<OpId>,
    out: &mut Vec<Action>,
) {
    let ctx = Ctx::new(spec, StateView::None, StateView::None);
    let leaf =
        |name: Option<(String, Vec<Value>)>, ir: &IrRef, env: &Env, loc, out: &mut Vec<Action>| {
            let (n, p) = match name {
                Some((n, p)) => (Some(n), p),
                None => (None, vec![]),
            };
            out.push(Action {
                name: n,
                params: p,
                ir: ir.clone(),
                env: env.clone(),
                loc,
                op: opdef,
            });
        };
    match &ir.kind {
        IrKind::Or(items) => {
            for it in items {
                split_actions_op(spec, it, env, name.clone(), opdef, out);
            }
            return;
        }
        IrKind::Call(id, args) => {
            let op = &spec.ops[*id];
            // Only expanded if every argument is constant-level and evaluates.
            let all_const = args.iter().all(|a| !a.uses_state() && !a.is_primed());
            if let (true, Some(body)) = (all_const, &op.body) {
                if let Ok(e2) = crate::eval::bind_args_nocache(&ctx, args, env) {
                    let mut params = vec![];
                    let mut ok = true;
                    for k in (0..args.len()).rev() {
                        match lookup(&ctx, &e2, k) {
                            Ok(v) => params.push(v),
                            Err(_) => ok = false,
                        }
                    }
                    if ok {
                        if let Some((iname, ispan, imod)) = &op.inst_action {
                            // SubstInNode with substitutions: a single action.
                            out.push(Action {
                                name: Some(iname.clone()),
                                params,
                                ir: body.clone(),
                                env: e2,
                                loc: Some((*ispan, *imod)),
                                op: Some(*id),
                            });
                            return;
                        }
                        let own: Vec<Value> = params[params.len() - op.own_params..].to_vec();
                        split_actions_op(
                            spec,
                            body,
                            &e2,
                            Some((op.name.clone(), own)),
                            Some(*id),
                            out,
                        );
                        return;
                    }
                }
            }
            // `new Action(this, next, con, (OpDefNode) opNode)`: named by the
            // called operator, no parameter values.
            let n = match &op.inst_action {
                Some((iname, _, _)) => iname.clone(),
                None => op.name.clone(),
            };
            out.push(Action {
                name: Some(n),
                params: vec![],
                ir: ir.clone(),
                env: env.clone(),
                loc: None,
                op: Some(*id),
            });
            return;
        }
        IrKind::Exists(bounds, body) => {
            let mut envs = vec![];
            let ok = for_each_binding(&ctx, bounds, env, &mut |e| {
                envs.push(e.clone());
                Ok(true)
            });
            if ok.is_ok() && !envs.is_empty() {
                for e in envs {
                    split_actions_op(spec, body, &e, name.clone(), opdef, out);
                }
                return;
            }
        }
        IrKind::Let(defs, body) => {
            // The action's env outlives a single state: LET slots must not cache.
            let e2 = crate::eval::push_let_nocache(env, defs);
            split_actions_op(spec, body, &e2, name, opdef, out);
            return;
        }
        _ => {}
    }
    leaf(name, ir, env, None, out);
}

pub fn state_to_string(spec: &Spec, s: &[Value]) -> String {
    let f = features();
    if let (true, Some(view)) = (f.use_view, &f.view) {
        if let Some(v) = view_to_string(spec, view, s) {
            return v;
        }
    }
    // States are fingerprinted (so their records normalized) before printing.
    let _norm = crate::value::NormalizedPrint::enter();
    let mut out = String::new();
    if spec.vars.len() == 1 {
        out.push_str(spec.vars[0].as_str());
        out.push_str(" = ");
        out.push_str(&crate::pretty::ppr(&s[0]));
        out.push('\n');
    } else {
        for (i, v) in spec.vars.iter().enumerate() {
            out.push_str("/\\ ");
            out.push_str(v.as_str());
            out.push_str(" = ");
            out.push_str(&crate::pretty::ppr(&s[i]));
            out.push('\n');
        }
    }
    out
}

// ------------------------------------------------------------------
// Model-checker features configured per run (VIEW, SYMMETRY, ALIAS,
// POSTCONDITION, _POSSIBLE, -continue, -debugger).

/// A `POSTCONDITION` (or a `_POSSIBLE` predicate's generated check).
#[derive(Clone)]
pub struct PostCond {
    pub name: String,
    pub ir: IrRef,
    /// `pc.getPred().toString()`: location of the predicate.
    pub location: String,
}

/// A `_POSSIBLE` predicate whose witnesses are counted during the search.
#[derive(Clone)]
pub struct Possible {
    pub name: String,
    pub ir: IrRef,
    /// Action-level predicate (counted on transitions, not states).
    pub action_level: bool,
}

#[derive(Default, Clone)]
pub struct Features {
    pub alias: Option<IrRef>,
    pub view: Option<IrRef>,
    /// Symmetry permutations: each maps model values to values.
    pub perms: Vec<Vec<(Value, Value)>>,
    pub post_conditions: Vec<PostCond>,
    pub possible: Vec<Possible>,
    /// `-continue` (`TLCGlobals.continuation`).
    pub cont: bool,
    /// `-debugger`: TLC uses `TLCStateMutExt`, which labels initial states
    /// with the initial predicate's name and location.
    pub debugger: bool,
    /// Label of initial states under `-debugger`.
    pub init_label: Option<String>,
    /// `-view`: states are printed through the VIEW.
    pub use_view: bool,
    /// `-checkpoint n` with n > 0 (`TLCGlobals.chkptExplicitlyEnabled`).
    pub checkpoint: bool,
    /// `-metadir`.
    pub metadir: Option<String>,
}

static FEATURES: std::sync::RwLock<Option<Arc<Features>>> = std::sync::RwLock::new(None);
/// Bumped by `set_features`; lets `features()` serve a per-thread cache.
static FEATURES_GEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
/// Hot-path flags derived from the features: plain state fingerprints (no
/// symmetry/VIEW) and the presence of `_POSSIBLE` predicates.
static PLAIN_FP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
static HAS_POSSIBLE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

thread_local! {
    static FEATURES_CACHE: std::cell::RefCell<(u64, Arc<Features>)> = std::cell::RefCell::new((0, Arc::default()));
}

pub fn set_features(f: Features) {
    use std::sync::atomic::Ordering::SeqCst;
    PLAIN_FP.store(f.perms.is_empty() && f.view.is_none(), SeqCst);
    HAS_POSSIBLE.store(!f.possible.is_empty(), SeqCst);
    *FEATURES.write().unwrap_or_else(|e| e.into_inner()) = Some(Arc::new(f));
    FEATURES_GEN.fetch_add(1, SeqCst);
}

pub fn features() -> Arc<Features> {
    let g = FEATURES_GEN.load(std::sync::atomic::Ordering::Acquire);
    FEATURES_CACHE.with(|c| {
        let mut c = c.borrow_mut();
        if c.0 != g {
            let f = FEATURES
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .clone()
                .unwrap_or_default();
            *c = (g, f);
        }
        c.1.clone()
    })
}

/// `_POSSIBLE` witness counts (`TLCGet("s:_possible")`), in first-seen order.
static POSSIBLE_COUNTS: std::sync::Mutex<Vec<(String, i64)>> = std::sync::Mutex::new(Vec::new());

pub fn reset_possible_counts() {
    POSSIBLE_COUNTS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clear();
}

/// `_Possible!_Track(pred, name)`: evaluated like a constraint (always TRUE).
pub(crate) fn track_possible(
    spec: &Arc<Spec>,
    s0: &[Value],
    s1: Option<&[Value]>,
    action_level: bool,
) -> VResult<()> {
    if !HAS_POSSIBLE.load(std::sync::atomic::Ordering::Relaxed) {
        return Ok(());
    }
    let f = features();
    for p in f.possible.iter().filter(|p| p.action_level == action_level) {
        let ctx = Ctx::new(
            spec,
            StateView::Full(s0),
            s1.map(StateView::Full).unwrap_or(StateView::None),
        );
        let b = eval_bool(&ctx, &p.ir, &Env::empty())?;
        let mut c = POSSIBLE_COUNTS.lock().unwrap_or_else(|e| e.into_inner());
        match c.iter_mut().find(|(n, _)| *n == p.name) {
            Some(e) => {
                if b {
                    e.1 += 1;
                }
            }
            None => c.push((p.name.clone(), if b { 1 } else { 0 })),
        }
        drop(c);
        crate::modules::set_named_register("s:_possible", possible_counts_value());
    }
    Ok(())
}

/// The `_Counts` function as a TLA+ value.
fn possible_counts_value() -> Value {
    let c = POSSIBLE_COUNTS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    let dom: Vec<Value> = c.iter().map(|(n, _)| Value::str(n)).collect();
    let vals: Vec<Value> = c.iter().map(|(_, k)| Value::Int(*k as i32)).collect();
    if dom.is_empty() {
        return Value::tuple(vec![]);
    }
    make_fcn(dom, vals).unwrap_or_else(|_| Value::tuple(vec![]))
}

/// `Tool.checkPostCondition`: POSTCONDITIONs, then `_POSSIBLE` checks.
/// Returns the error code if one fails.
pub fn check_post_conditions(spec: &Arc<Spec>) -> Option<i32> {
    let f = features();
    // Java checks the _POSSIBLE predicates before the user's POSTCONDITIONs.
    for p in &f.possible {
        // _CheckName(name): (name \notin DOMAIN counts \/ counts[name] = 0) => (PrintT(counts) /\ FALSE)
        let counts = POSSIBLE_COUNTS
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        let n = counts
            .iter()
            .find(|(n, _)| *n == p.name)
            .map(|x| x.1)
            .unwrap_or(0);
        if n == 0 {
            mp::println(&crate::pretty::ppr(&possible_counts_value()));
            let loc = spec
                .root_ops
                .get(&p.name)
                .and_then(|&id| spec.ops[id].body.as_ref().map(|b| location(spec, b)))
                .unwrap_or_else(|| location(spec, &p.ir));
            return Some(mp::print_error(
                ec::TLC_POSSIBLE_UNWITNESSED,
                &[p.name.clone(), loc],
            ));
        }
    }
    for pc in &f.post_conditions {
        let ctx = Ctx::new(spec, StateView::None, StateView::None);
        match eval_bool(&ctx, &pc.ir, &Env::empty()) {
            Ok(true) => {}
            Ok(false) => {
                return Some(mp::print_error(
                    ec::TLC_POSTCONDITION_FALSE,
                    &[pc.name.clone(), pc.location.clone()],
                ))
            }
            Err(e) => {
                return Some(mp::print_error(
                    ec::TLC_POSTCONDITION_EVALUATION_ERROR,
                    &[pc.name.clone(), pc.location.clone(), error_text(&e)],
                ))
            }
        }
    }
    None
}

/// Regenerate the states with the given fingerprints (an initial state
/// followed by successors), with their action labels (TLCTrace.getTrace).
pub fn reconstruct_path(
    spec: &Arc<Spec>,
    init: &IrRef,
    actions: &[Action],
    fp64: &Fp64,
    fps: &[u64],
) -> VResult<Vec<(Vec<Value>, String)>> {
    // `TLCGet("level")` is the level of the state being explored (Java keeps
    // it in `TLCStateMut`): 0 while evaluating the initial predicate, the
    // predecessor's level while generating successors, and the state's own
    // level while fingerprinting it (a VIEW may refer to it).
    use std::sync::atomic::Ordering::Relaxed;
    let saved_level = runtime().level.load(Relaxed);
    let r = reconstruct_path0(spec, init, actions, fp64, fps);
    runtime().level.store(saved_level, Relaxed);
    r
}

fn reconstruct_path0(
    spec: &Arc<Spec>,
    init: &IrRef,
    actions: &[Action],
    fp64: &Fp64,
    fps: &[u64],
) -> VResult<Vec<(Vec<Value>, String)>> {
    use std::sync::atomic::Ordering::Relaxed;
    let mut out: Vec<(Vec<Value>, String)> = vec![];
    let mut first = None;
    {
        let mut cands = vec![];
        let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
            if let Some(s) = complete(st) {
                cands.push(s);
            }
            Ok(true)
        };
        crate::modules::reset_random();
        crate::modules::set_current_state_fp(None);
        runtime().level.store(0, Relaxed);
        init_states(spec, init, &mut sink)?;
        runtime().level.store(1, Relaxed);
        for s in cands {
            if state_fingerprint(spec, fp64, &s)? == fps[0] {
                first = Some(s);
                break;
            }
        }
    }
    let first = first.ok_or_else(|| {
        EvalError::new("Failed to recover the initial state from its fingerprint.")
    })?;
    out.push((first, init_label()));
    for &target in &fps[1..] {
        let prev = out.last().unwrap().0.clone();
        let mut found = None;
        for a in actions {
            let mut cands = vec![];
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                if let Some(s) = complete(st) {
                    cands.push(s);
                }
                Ok(true)
            };
            let level = out.len() as i64;
            runtime().level.store(level, Relaxed);
            crate::modules::set_current_state_fp(Some(state_fingerprint(spec, fp64, &prev)?));
            next_states(spec, &a.ir, &a.env, &prev, &mut sink)?;
            runtime().level.store(level + 1, Relaxed);
            for s in cands {
                if state_fingerprint(spec, fp64, &s)? == target {
                    found = Some((s, a.location(spec)));
                    break;
                }
            }
            if found.is_some() {
                break;
            }
        }
        out.push(
            found.ok_or_else(|| {
                EvalError::new("Failed to recover the state from its fingerprint.")
            })?,
        );
    }
    Ok(out)
}

/// What `TLCExt!Trace` needs to rebuild the behavior up to the current state.
struct TraceCtx {
    spec: Arc<Spec>,
    init: IrRef,
    actions: Vec<Action>,
    fp: Fp64,
    /// (parent index, fingerprint) per trace record (mirror of `Checker.trace`).
    recs: Vec<(u64, u64)>,
    /// Trace record of the state being checked, and whether that record is
    /// the state itself (true) or its predecessor (false).
    cur: Option<(u64, bool)>,
}

thread_local! {
    static TRACE_CTX: std::cell::RefCell<Option<TraceCtx>> = const { std::cell::RefCell::new(None) };
    /// Explicit behavior for `Trace` (ALIAS evaluation on a printed trace).
    static TRACE_OVERRIDE: std::cell::RefCell<Option<Vec<Arc<Vec<Value>>>>> = const { std::cell::RefCell::new(None) };
}

fn trace_set_cur(cur: Option<(u64, bool)>) {
    TRACE_CTX.with(|t| {
        if let Some(t) = t.borrow_mut().as_mut() {
            t.cur = cur;
        }
    });
}

fn trace_push(parent: u64, fp: u64) {
    TRACE_CTX.with(|t| {
        if let Some(t) = t.borrow_mut().as_mut() {
            t.recs.push((parent, fp));
        }
    });
}

fn state_record(spec: &Spec, s: &[Value]) -> Value {
    Value::record(
        spec.vars
            .iter()
            .zip(s.iter())
            .map(|(n, v)| (*n, v.clone()))
            .collect(),
    )
}

/// For `TLCExt!PickSuccessor` while model checking (None otherwise): whether
/// `s1` was seen before (`theFPSet.contains`) and the first action that
/// generates `s1` from `s0` (`tool.getActions()` / `getNextStates`), as its
/// name and `Action.toString()`, and `s0`'s level.
pub fn pick_successor_info(s0: &[Value], s1: &[Value]) -> VResult<Option<PickSuccessorInfo>> {
    let Some((spec, actions, seen, level)) = TRACE_CTX.with(|t| {
        let t = t.borrow();
        let t = t.as_ref()?;
        let fp1 = state_fingerprint(&t.spec, &t.fp, s1);
        let seen = fp1.map(|f| pick_explored(f) || t.recs.iter().any(|r| r.1 == f));
        // s0.getLevel(): the length of s0's trace-record chain.
        let mut level = 0;
        if let Some((mut i, _)) = t.cur {
            loop {
                level += 1;
                let parent = t.recs[i as usize].0;
                if parent == u64::MAX {
                    break;
                }
                i = parent;
            }
        }
        Some((t.spec.clone(), t.actions.clone(), seen, level))
    }) else {
        return Ok(None);
    };
    if seen? {
        return Ok(Some(PickSuccessorInfo {
            seen: true,
            level,
            action: None,
        }));
    }
    for a in &actions {
        let mut found = false;
        let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
            if st.len() == s1.len()
                && st
                    .iter()
                    .zip(s1.iter())
                    .all(|(x, y)| x.as_ref().map(|x| x.equals(y).unwrap_or(false)) == Some(true))
            {
                found = true;
                return Ok(false);
            }
            Ok(true)
        };
        crate::enumerate::next_states(&spec, &a.ir, &a.env, s0, &mut sink)?;
        if found {
            let loc = match a.loc {
                Some((sp, m)) => format!(
                    "line {}, col {} to line {}, col {} of module {}",
                    sp.line,
                    sp.col,
                    sp.end_line,
                    sp.end_col.saturating_sub(1),
                    spec.module_names
                        .get(m as usize)
                        .map(|s| s.as_str())
                        .unwrap_or("?")
                ),
                None => location(&spec, &a.ir),
            };
            let name = a.name.clone().unwrap_or_else(|| "null".to_string());
            return Ok(Some(PickSuccessorInfo {
                seen: false,
                level,
                action: Some((name, format!("<Action {}>", loc))),
            }));
        }
    }
    Ok(Some(PickSuccessorInfo {
        seen: false,
        level,
        action: None,
    }))
}

thread_local! {
    /// Fingerprints of states that `TLCExt!PickSuccessor` marked explored
    /// (`theFPSet.put`).
    static PICK_EXPLORED: std::cell::RefCell<std::collections::HashSet<u64>> =
        std::cell::RefCell::new(std::collections::HashSet::new());
}

fn pick_explored(fp: u64) -> bool {
    PICK_EXPLORED.with(|p| {
        let p = p.borrow();
        !p.is_empty() && p.contains(&fp)
    })
}

/// `PickSuccessor`'s "explored" answer: put `s1` into the fingerprint set
/// (false if not model checking).
pub fn pick_mark_explored(s1: &[Value]) -> VResult<bool> {
    let Some(fp) = TRACE_CTX.with(|t| {
        let t = t.borrow();
        let t = t.as_ref()?;
        Some(state_fingerprint(&t.spec, &t.fp, s1))
    }) else {
        return Ok(false);
    };
    let fp = fp?;
    PICK_EXPLORED.with(|p| p.borrow_mut().insert(fp));
    Ok(true)
}

/// See [`pick_successor_info`].
pub struct PickSuccessorInfo {
    pub seen: bool,
    /// `s0.getLevel()`.
    pub level: i64,
    /// (`Action.getName()`, `Action.toString()`).
    pub action: Option<(String, String)>,
}

/// `TLCExt!Trace` (TLCExt.getTrace): the behavior leading to the current state.
pub fn trace_value(ctx: &Ctx) -> VResult<Value> {
    let s0: Vec<Value> = match &ctx.s0 {
        StateView::Full(s) => s.to_vec(),
        StateView::Partial(s) => {
            let unassigned: Vec<String> = s
                .iter()
                .enumerate()
                .filter(|(_, v)| v.is_none())
                .map(|(i, _)| ctx.spec.vars[i].to_string())
                .collect();
            if !unassigned.is_empty() {
                return Err(EvalError::new(format!(
                    "In evaluating TLCExt!Trace, the state is not completely specified yet (variable{} {} undefined).",
                    if unassigned.len() > 1 { "s" } else { "" },
                    unassigned.join(", ")
                )));
            }
            s.iter().map(|v| v.clone().unwrap()).collect()
        }
        StateView::None => vec![],
    };
    if let Some(states) = TRACE_OVERRIDE.with(|t| t.borrow().clone()) {
        return Ok(Value::tuple(
            states.iter().map(|s| state_record(ctx.spec, s)).collect(),
        ));
    }
    let path = TRACE_CTX.with(|t| -> VResult<Option<Vec<Value>>> {
        let t = t.borrow();
        let t = match t.as_ref() {
            Some(t) => t,
            None => return Ok(None),
        };
        let (idx, is_self) = match t.cur {
            Some(c) => c,
            None => return Ok(None),
        };
        let mut fps = vec![];
        let mut cur = idx;
        loop {
            let (parent, fp) = t.recs[cur as usize];
            fps.push(fp);
            if parent == u64::MAX {
                break;
            }
            cur = parent;
        }
        fps.reverse();
        let states = reconstruct_path(&t.spec, &t.init, &t.actions, &t.fp, &fps)?;
        let mut out: Vec<Value> = states
            .iter()
            .map(|(s, _)| state_record(&t.spec, s))
            .collect();
        if !is_self {
            out.push(state_record(&t.spec, &s0));
        }
        Ok(Some(out))
    })?;
    match path {
        Some(p) => Ok(Value::tuple(p)),
        // An initial state: <<s0>>.
        None => Ok(Value::tuple(vec![state_record(ctx.spec, &s0)])),
    }
}

/// `TLCStateMut.toString()` with `-view`: `viewMap.toString(view value)`.
fn view_to_string(spec: &Spec, view: &IrRef, s: &[Value]) -> Option<String> {
    // Needs an Arc<Spec> for evaluation; rebuild a context from the global one.
    let spec_arc = CURRENT_SPEC.read().ok()?.clone()?;
    let ctx = Ctx::new(&spec_arc, StateView::Full(s), StateView::None);
    let v = eval(&ctx, view, &Env::empty()).ok()?;
    // OpApplNode.toString(IValue): a tuple of as many elements as the
    // expression references variables is printed as variable assignments.
    let mut vars: Vec<usize> = vec![];
    let body = match &view.kind {
        IrKind::Call(id, a) if a.is_empty() => {
            spec.ops[*id].body.clone().unwrap_or_else(|| view.clone())
        }
        _ => view.clone(),
    };
    if let IrKind::Tuple(items) = &body.kind {
        for it in items {
            if let IrKind::Var(i) = &it.kind {
                if !vars.contains(i) {
                    vars.push(*i);
                }
            }
        }
    }
    vars.sort_unstable();
    if let Value::Tuple(t) = &v {
        if t.len() == vars.len() {
            let mut out = String::new();
            for (k, i) in vars.iter().enumerate() {
                out.push_str(&format!(
                    "/\\ {} = {}\n",
                    spec.vars[*i].as_str(),
                    crate::pretty::ppr(&t[k])
                ));
            }
            return Some(out);
        }
    }
    Some(crate::pretty::ppr(&v))
}

/// The spec being checked (for printing states through the VIEW).
pub static CURRENT_SPEC: std::sync::RwLock<Option<Arc<Spec>>> = std::sync::RwLock::new(None);

/// Location of the body of a zero-arity definition `ir` refers to (or of `ir`):
/// `ExprNode.toString()` of a config-named predicate.
pub fn def_body_location(spec: &Spec, ir: &IrRef) -> String {
    match &ir.kind {
        IrKind::Call(id, args) if args.is_empty() => match &spec.ops[*id].body {
            Some(b) => location(spec, b),
            None => location(spec, ir),
        },
        _ => location(spec, ir),
    }
}

/// `Tool.isValid` / `isInModel` / `isInActions`: evaluate a predicate and
/// require a boolean (`EC.TLC_EXPECTED_VALUE` otherwise).
pub fn eval_pred(
    spec: &Arc<Spec>,
    ir: &IrRef,
    env: &Env,
    s0: &[Value],
    s1: Option<&[Value]>,
) -> VResult<bool> {
    let ctx = Ctx::new(
        spec,
        StateView::Full(s0),
        s1.map(StateView::Full).unwrap_or(StateView::None),
    );
    match eval(&ctx, ir, env)? {
        Value::Bool(b) => Ok(b),
        _ => Err(EvalError::assert_code(
            ec::TLC_EXPECTED_VALUE,
            vec!["boolean".into(), def_body_location(spec, ir)],
        )),
    }
}

/// True if the spec uses `TLCExt!CounterExample`, which the port cannot
/// evaluate; postconditions are then not checked on violation paths.
fn uses_counter_example(spec: &Spec) -> bool {
    spec.ops.iter().any(|o| o.name == "CounterExample")
}

/// `checkPostConditionWithCounterExample` on a violation path (result ignored).
pub fn post_conditions_on_error(spec: &Arc<Spec>) {
    if !features().post_conditions.is_empty() && !uses_counter_example(spec) {
        let _ = check_post_conditions(spec);
    }
}

/// `Value.permute(IMVPerm)`.
pub fn permute(v: &Value, perm: &[(Value, Value)]) -> VResult<Value> {
    Ok(match v {
        Value::Model(m) => {
            for (k, r) in perm {
                if let Value::Model(km) = k {
                    if km.name == m.name {
                        return Ok(r.clone());
                    }
                }
            }
            v.clone()
        }
        Value::Set(_) | Value::Lazy(_) => {
            let elems = v.to_set_vec()?;
            let mut out = Vec::with_capacity(elems.len());
            for e in elems.iter() {
                out.push(permute(e, perm)?);
            }
            Value::set_from(out)?
        }
        Value::Tuple(t) => {
            let mut out = Vec::with_capacity(t.len());
            for e in t.iter() {
                out.push(permute(e, perm)?);
            }
            Value::tuple(out)
        }
        Value::Record(r) => {
            let r = r.sorted();
            let mut fields = Vec::with_capacity(r.names.len());
            for (n, x) in r.names.iter().zip(r.values.iter()) {
                fields.push((*n, permute(x, perm)?));
            }
            Value::record(fields)
        }
        Value::Fcn(f) => {
            let mut vals = Vec::with_capacity(f.values.len());
            for x in &f.values {
                vals.push(permute(x, perm)?);
            }
            match &f.domain {
                FcnDomain::Interval(lo, _) => make_interval_fcn(*lo, vals),
                FcnDomain::Values(d) => {
                    let mut dom = Vec::with_capacity(d.len());
                    for x in d {
                        dom.push(permute(x, perm)?);
                    }
                    make_fcn(dom, vals)?
                }
            }
        }
        Value::FcnLambda(_) => permute(&v.to_explicit_fcn()?, perm)?,
        _ => v.clone(),
    })
}

/// `TLCStateMut.fingerPrint`: symmetry reduction and VIEW.
pub fn state_fingerprint(spec: &Arc<Spec>, fp64: &Fp64, s: &[Value]) -> VResult<u64> {
    if PLAIN_FP.load(std::sync::atomic::Ordering::Relaxed) {
        let mut fp = fp64.new_fp();
        for v in s {
            fp = v.fingerprint(fp64, fp)?;
        }
        return Ok(fp);
    }
    let f = features();
    if f.perms.is_empty() && f.view.is_none() {
        let mut fp = fp64.new_fp();
        for v in s {
            fp = v.fingerprint(fp64, fp)?;
        }
        return Ok(fp);
    }
    let mut min: Option<Vec<Value>> = None;
    if !f.perms.is_empty() {
        'next: for perm in &f.perms {
            let mut vals = Vec::with_capacity(s.len());
            let mut cmp = std::cmp::Ordering::Equal;
            for (j, x) in s.iter().enumerate() {
                let p = permute(x, perm)?;
                if cmp == std::cmp::Ordering::Equal {
                    let cur = min.as_ref().map(|m| &m[j]).unwrap_or(&s[j]);
                    cmp = p.cmp_tlc(cur)?;
                    if cmp == std::cmp::Ordering::Greater {
                        continue 'next;
                    }
                }
                vals.push(p);
            }
            if cmp == std::cmp::Ordering::Less {
                min = Some(vals);
            }
        }
    }
    let vals: &[Value] = min.as_deref().unwrap_or(s);
    let mut fp = fp64.new_fp();
    match &f.view {
        None => {
            for v in vals {
                fp = v.fingerprint(fp64, fp)?;
            }
        }
        Some(view) => {
            let ctx = Ctx::new(spec, StateView::Full(vals), StateView::None);
            let v = eval(&ctx, view, &Env::empty())?;
            fp = v.fingerprint(fp64, fp)?;
        }
    }
    Ok(fp)
}

/// A state as printed in an error trace (`TLCStateInfo` after `evalAlias`).
#[derive(Clone)]
pub struct Shown {
    pub state: Arc<Vec<Value>>,
    /// The ALIAS record (field order as constructed), if the ALIAS evaluated
    /// to a record (or failed: then the state's variables plus
    /// `_ALIASEvalError`).
    pub alias: Option<Vec<(String, Value)>>,
}

impl Shown {
    pub fn plain(state: Arc<Vec<Value>>) -> Self {
        Shown { state, alias: None }
    }

    fn lookup(&self, spec: &Spec, name: &str) -> Option<Value> {
        if let Some(a) = &self.alias {
            if let Some(i) = spec.vars.iter().position(|v| v.as_str() == name) {
                if let Some((_, v)) = a.iter().find(|(n, _)| n == spec.vars[i].as_str()) {
                    return Some(v.clone());
                }
            }
            return a.iter().find(|(n, _)| n == name).map(|x| x.1.clone());
        }
        spec.vars
            .iter()
            .position(|v| v.as_str() == name)
            .map(|i| self.state[i].clone())
    }
}

const ALIAS_EVAL_ERROR: &str = "_ALIASEvalError";

/// `Tool.evalAlias(current, successor)`. `level` is `TLCGet("level")` of `cur`.
pub fn eval_alias(spec: &Arc<Spec>, cur: &Arc<Vec<Value>>, succ: &[Value], level: usize) -> Shown {
    eval_alias_inner(spec, cur, succ, level, None)
}

/// `evalAlias` with `TLCExt!Trace` bound to the given behavior prefix.
pub fn eval_alias_trace(
    spec: &Arc<Spec>,
    cur: &Arc<Vec<Value>>,
    succ: &[Value],
    level: usize,
    trace: &[Arc<Vec<Value>>],
) -> Shown {
    eval_alias_inner(spec, cur, succ, level, Some(trace))
}

fn eval_alias_inner(
    spec: &Arc<Spec>,
    cur: &Arc<Vec<Value>>,
    succ: &[Value],
    level: usize,
    trace: Option<&[Arc<Vec<Value>>]>,
) -> Shown {
    let f = features();
    let alias = match &f.alias {
        None => return Shown::plain(cur.clone()),
        Some(a) => a.clone(),
    };
    use std::sync::atomic::Ordering::Relaxed;
    let saved = runtime().level.load(Relaxed);
    runtime().level.store(level as i64, Relaxed);
    let ctx = Ctx::new(spec, StateView::Full(cur), StateView::Full(succ));
    TRACE_OVERRIDE.with(|t| *t.borrow_mut() = trace.map(|t| t.to_vec()));
    let r = eval(&ctx, &alias, &Env::empty()).and_then(|v| match v {
        // Force lazily evaluated fields while TLCGet("level") is set.
        Value::Record(r) => {
            let mut fields = Vec::with_capacity(r.names.len());
            for (n, x) in r.names.iter().zip(r.values.iter()) {
                let x = match x {
                    Value::FcnLambda(_) => x.to_explicit_fcn()?,
                    _ => x.clone(),
                };
                fields.push((*n, x));
            }
            Ok(Value::record(fields))
        }
        v => Ok(v),
    });
    runtime().level.store(saved, Relaxed);
    TRACE_OVERRIDE.with(|t| *t.borrow_mut() = None);
    match r {
        Ok(Value::Record(r)) => Shown {
            state: cur.clone(),
            alias: Some(
                r.names
                    .iter()
                    .map(|n| n.to_string())
                    .zip(r.values.iter().cloned())
                    .collect(),
            ),
        },
        Ok(_) => Shown::plain(cur.clone()),
        Err(e) => {
            let mut fields: Vec<(String, Value)> = spec
                .vars
                .iter()
                .enumerate()
                .map(|(i, v)| (v.to_string(), cur[i].clone()))
                .collect();
            fields.push((ALIAS_EVAL_ERROR.to_string(), Value::str(&error_text(&e))));
            Shown {
                state: cur.clone(),
                alias: Some(fields),
            }
        }
    }
}

/// `StatePrinter.getPreviousState` + `TLCState.toString(lastState)`.
pub fn shown_to_string(spec: &Spec, cur: &Shown, prev: Option<&Shown>) -> String {
    let diff = DIFF_TRACE.load(std::sync::atomic::Ordering::Relaxed);
    let prev = if diff { prev } else { None };
    match &cur.alias {
        None => trace_state_string(spec, &cur.state, prev.map(|p| &p.state[..])),
        Some(fields) => {
            let fmt_idx = fields.iter().position(|(n, _)| n == "_format");
            let one = fields.len() == 1;
            let mut out = String::new();
            for (i, (n, v)) in fields.iter().enumerate() {
                if Some(i) == fmt_idx {
                    continue;
                }
                if let Some(p) = prev {
                    if n != ALIAS_EVAL_ERROR {
                        if let Some(pv) = p.lookup(spec, n) {
                            if pv.equals(v).unwrap_or(false) {
                                continue;
                            }
                        }
                    }
                }
                let val = crate::pretty::ppr(v);
                match fmt_idx {
                    Some(k) => {
                        let f = match &fields[k].1 {
                            Value::Str(s) => s.to_string(),
                            _ => "/\\ %s = %s\n".into(),
                        };
                        // PrintTLCState: String.format(format, key, value).
                        match java_format(&f, &[n, &val]) {
                            Ok(t) => out.push_str(&t),
                            Err(ex) => {
                                PRINT_ERR.with(|c| *c.borrow_mut() = Some(ex));
                                return String::new();
                            }
                        }
                    }
                    None if one => out.push_str(&format!("{} = {}\n", n, val)),
                    None => out.push_str(&format!("/\\ {} = {}\n", n, val)),
                }
            }
            out
        }
    }
}

/// Print a sequence of trace states (`StatePrinter.printInvariantViolationStateTraceState`):
/// `prev_of[i]` tells whether state `i` is printed as a diff to state `i-1`.
pub fn print_shown(spec: &Spec, num: usize, info: &str, cur: &Shown, prev: Option<&Shown>) {
    if num == 1 {
        TRACE_ABORTED.with(|c| c.set(false));
    }
    if TRACE_ABORTED.with(|c| c.get()) {
        return;
    }
    crate::spec_te::record_state(num, &cur.state);
    let text = shown_to_string(spec, cur, prev);
    if let Some((class, msg)) = PRINT_ERR.with(|c| c.borrow_mut().take()) {
        // Printing the state threw: TLCTrace.printTrace is aborted and the
        // exception reported (MP.printError(EC.GENERAL, e)).
        mp::print_error(ec::GENERAL, &[mp::ec_general_msg("", &class, Some(&msg))]);
        TRACE_ABORTED.with(|c| c.set(true));
        return;
    }
    mp::print_state(
        ec::TLC_STATE_PRINT2,
        &[num.to_string(), info.to_string(), text],
    );
}

thread_local! {
    /// A Java exception (class, message) thrown while rendering a state.
    static PRINT_ERR: std::cell::RefCell<Option<(String, String)>> = const { std::cell::RefCell::new(None) };
    /// The current error trace's printing was aborted by such an exception.
    static TRACE_ABORTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `java.lang.String.format(fmt, args)` for string arguments: `%s` (with
/// flags/width/precision/explicit index), `%n`, `%%`; other conversions throw
/// like Java (exception class and message).
pub fn java_format(fmt: &str, args: &[&str]) -> Result<String, (String, String)> {
    let c: Vec<char> = fmt.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    let mut ordinary = 0usize;
    let mut last: Option<usize> = None;
    while i < c.len() {
        if c[i] != '%' {
            out.push(c[i]);
            i += 1;
            continue;
        }
        // %[argument_index$][flags][width][.precision]conversion
        let start = i;
        i += 1;
        let mut j = i;
        while j < c.len() && c[j].is_ascii_digit() {
            j += 1;
        }
        let mut index: Option<usize> = None;
        if j < c.len() && c[j] == '$' && j > i {
            index = c[i..j].iter().collect::<String>().parse().ok();
            i = j + 1;
        }
        let mut flags = String::new();
        let mut rel = false;
        while i < c.len() && "-#+ 0,(<".contains(c[i]) {
            if c[i] == '<' {
                rel = true;
            } else {
                flags.push(c[i]);
            }
            i += 1;
        }
        let ws = i;
        while i < c.len() && c[i].is_ascii_digit() {
            i += 1;
        }
        let width: Option<usize> = if i > ws {
            c[ws..i].iter().collect::<String>().parse().ok()
        } else {
            None
        };
        let mut prec: Option<usize> = None;
        if i < c.len() && c[i] == '.' {
            let ps = i + 1;
            let mut k = ps;
            while k < c.len() && c[k].is_ascii_digit() {
                k += 1;
            }
            if k == ps {
                return Err((
                    "java.util.IllegalFormatPrecisionException".into(),
                    String::new(),
                ));
            }
            prec = c[ps..k].iter().collect::<String>().parse().ok();
            i = k;
        }
        if i >= c.len() {
            let spec: String = c[start..].iter().collect();
            return Err((
                "java.util.UnknownFormatConversionException".into(),
                format!("Conversion = '{}'", spec),
            ));
        }
        let conv = c[i];
        i += 1;
        let spec: String = c[start..i].iter().collect();
        match conv {
            '%' => {
                out.push('%');
                continue;
            }
            'n' => {
                out.push('\n');
                continue;
            }
            's' | 'S' | 'b' | 'B' | 'h' | 'H' | 'd' | 'o' | 'x' | 'X' | 'e' | 'E' | 'f' | 'g'
            | 'G' | 'a' | 'A' | 'c' | 'C' | 't' | 'T' => {}
            _ => {
                return Err((
                    "java.util.UnknownFormatConversionException".into(),
                    format!("Conversion = '{}'", conv),
                ))
            }
        }
        let ai = if rel {
            last
        } else if let Some(x) = index {
            Some(x - 1)
        } else {
            ordinary += 1;
            Some(ordinary - 1)
        };
        let arg = match ai.and_then(|k| args.get(k)) {
            Some(a) => *a,
            None => {
                return Err((
                    "java.util.MissingFormatArgumentException".into(),
                    format!("Format specifier '{}'", spec),
                ))
            }
        };
        last = ai;
        let text: String = match conv {
            's' | 'S' => {
                let t: String = match prec {
                    Some(p) => arg.chars().take(p).collect(),
                    None => arg.to_string(),
                };
                if conv == 'S' {
                    t.to_uppercase()
                } else {
                    t
                }
            }
            'b' | 'B' => "true".into(),
            'h' | 'H' => {
                let mut h: i32 = 0;
                for u in arg.encode_utf16() {
                    h = h.wrapping_mul(31).wrapping_add(u as i32);
                }
                let t = format!("{:x}", h as u32);
                if conv == 'H' {
                    t.to_uppercase()
                } else {
                    t
                }
            }
            't' | 'T' => {
                let k = c.get(i).copied().unwrap_or(' ');
                return Err((
                    "java.util.IllegalFormatConversionException".into(),
                    format!("{} != java.lang.String", k),
                ));
            }
            other => {
                return Err((
                    "java.util.IllegalFormatConversionException".into(),
                    format!("{} != java.lang.String", other),
                ))
            }
        };
        let w = width.unwrap_or(0);
        let n = text.chars().count();
        if n < w {
            let pad: String = " ".repeat(w - n);
            if flags.contains('-') {
                out.push_str(&text);
                out.push_str(&pad);
            } else {
                out.push_str(&pad);
                out.push_str(&text);
            }
        } else {
            out.push_str(&text);
        }
    }
    Ok(out)
}

/// Label of an initial state in a trace.
pub fn init_label() -> String {
    let f = features();
    match (&f.init_label, f.debugger) {
        (Some(l), true) => l.clone(),
        _ => "<Initial predicate>".into(),
    }
}

static DIFF_TRACE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `-difftrace` (`TLCGlobals.printDiffsOnly`).
pub fn set_diff_trace(on: bool) {
    DIFF_TRACE.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// Is `-difftrace` on?
pub fn diff_trace_on() -> bool {
    DIFF_TRACE.load(std::sync::atomic::Ordering::Relaxed)
}

/// State as printed in an error trace (`StatePrinter`): with `-difftrace`
/// only the variables that changed w.r.t. the previous state.
pub fn trace_state_string(spec: &Spec, s: &[Value], prev: Option<&[Value]>) -> String {
    let _norm = crate::value::NormalizedPrint::enter();
    match prev {
        Some(p) if DIFF_TRACE.load(std::sync::atomic::Ordering::Relaxed) => {
            let changed = |i: usize| !s[i].equals(&p[i]).unwrap_or(false);
            let mut out = String::new();
            if spec.vars.len() == 1 {
                if changed(0) {
                    out.push_str(&format!(
                        "{} = {}\n",
                        spec.vars[0].as_str(),
                        crate::pretty::ppr(&s[0])
                    ));
                }
            } else {
                for (i, v) in spec.vars.iter().enumerate() {
                    if changed(i) {
                        out.push_str(&format!(
                            "/\\ {} = {}\n",
                            v.as_str(),
                            crate::pretty::ppr(&s[i])
                        ));
                    }
                }
            }
            out
        }
        _ => state_to_string(spec, s),
    }
}

/// ModelChecker.doNextFailed / MP.printError(int, Throwable): value-level
/// errors (Java TLCRuntimeExceptions, not EvalExceptions) are reported with
/// the "TLC threw an unexpected exception" wrapper.
pub fn report_failure(e: &EvalError) {
    match e.code {
        Some(c) if !e.eval_exception => {
            let text = mp::get_message(mp::NONE, c, &e.params);
            mp::print_error(
                ec::GENERAL,
                &[mp::ec_general_msg(
                    "",
                    "java.lang.RuntimeException",
                    Some(&text),
                )],
            );
        }
        Some(c) => {
            mp::print_error(c, &e.params);
        }
        None if !e.eval_exception => {
            mp::print_error(
                ec::GENERAL,
                &[mp::ec_general_msg(
                    "",
                    "java.lang.RuntimeException",
                    Some(&e.msg),
                )],
            );
        }
        None => {
            mp::print_error(ec::GENERAL, std::slice::from_ref(&e.msg));
        }
    }
}

/// Message text of an evaluation error, as TLC would print it.
pub fn error_text(e: &EvalError) -> String {
    match e.code {
        Some(c) => mp::get_message(mp::NONE, c, &e.params),
        None => e.msg.clone(),
    }
}

pub struct Stats {
    pub generated: u64,
    pub distinct: u64,
    pub left: u64,
    pub depth: u64,
    pub outdegree: std::collections::BTreeMap<u32, u64>,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Outcome {
    Success,
    /// Error with EC code.
    Error(i32),
}

struct TraceRec {
    parent: u64,
    fp: u64,
}

pub struct Checker {
    pub m: Model,
    seen: FpSet,
    trace: Vec<TraceRec>,
    queue: VecDeque<(Arc<Vec<Value>>, u64, u32)>,
    pub stats: Stats,
    /// Liveness checking (behavior graph), if there are temporal properties.
    pub live: Option<crate::liveness::LiveCheck>,
    /// `Worker.multiplier` (sizing of the per-state successor sets).
    live_multiplier: usize,
    /// Do not print the final statistics (TLC returns early in some cases).
    skip_summary: bool,
    /// The last error came from fingerprinting a successor state.
    fp_failed: bool,
    /// The successor whose (action) constraint evaluation failed last.
    err_succ: Option<Vec<Value>>,
    /// Set when an invariant or implied action failed to evaluate
    /// (`doNextEvalFailed`): the step is replayed with `CallStackTool`.
    replay_code: Option<i32>,
    /// Print the final summary as on success (ModelChecker: an error whose
    /// call stack was already reported leaves `result == NO_ERROR`).
    summary_as_success: bool,
    /// Progress reports and periodic liveness checks (`doPeriodicWork`).
    periodic: Periodic,
}

/// `TLCGlobals.progressInterval` (ms).
const PROGRESS_INTERVAL_MS: u64 = 60_000;
/// `AbstractChecker.runTLC` waits this long (ms) after starting the workers
/// before the first periodic work.
const FIRST_PERIODIC_MS: u64 = 3_000;
/// `TLCGlobals.livenessRatio`: the maximum fraction of the runtime spent on
/// periodic liveness checking.
const LIVENESS_RATIO: f64 = 0.2;

/// State of `AbstractChecker.runTLC`'s periodic loop. Java runs it in a
/// separate thread; with a single worker it runs between two states.
struct Periodic {
    start: std::time::Instant,
    /// When the next periodic work is due (`None` before the BFS starts).
    /// The first is due [`FIRST_PERIODIC_MS`] after the BFS started.
    next: Option<std::time::Instant>,
    /// States processed since the clock was last read.
    tick: u32,
    /// `ModelChecker.runtimeRatio`.
    runtime_ratio: f64,
    /// `oldNumOfGenStates` / `oldFPSetSize` (per-minute rates).
    old_generated: u64,
    old_distinct: u64,
}

fn complete(st: &[Option<Value>]) -> Option<Vec<Value>> {
    st.iter().cloned().collect()
}

impl Checker {
    pub fn new(m: Model) -> Self {
        Checker {
            m,
            seen: FpSet::default(),
            trace: vec![],
            queue: VecDeque::new(),
            stats: Stats {
                generated: 0,
                distinct: 0,
                left: 0,
                depth: 0,
                outdegree: Default::default(),
            },
            live: None,
            live_multiplier: 1,
            skip_summary: false,
            fp_failed: false,
            err_succ: None,
            replay_code: None,
            summary_as_success: false,
            periodic: Periodic {
                start: std::time::Instant::now(),
                next: None,
                tick: 0,
                runtime_ratio: 0.0,
                old_generated: 0,
                old_distinct: 0,
            },
        }
    }

    /// Is periodic work due? Reads the clock only every 64 states.
    #[inline]
    fn periodic_due(&mut self) -> bool {
        self.periodic.tick += 1;
        if self.periodic.tick < 64 {
            return false;
        }
        self.periodic.tick = 0;
        matches!(self.periodic.next, Some(t) if std::time::Instant::now() >= t)
    }

    /// `ModelChecker.doPeriodicWork` followed by the progress report of
    /// `runTLCContinueDoing`. Returns the outcome if a liveness violation (or
    /// an error) was found on the current behavior graph.
    fn do_periodic_work(&mut self) -> Option<Outcome> {
        if let Some(live) = self.live.as_mut() {
            if self.periodic.runtime_ratio < LIVENESS_RATIO && live.do_live_check() {
                let t0 = std::time::Instant::now();
                match live.periodic_check() {
                    Ok(crate::liveness::LiveResult::Ok) => {}
                    Ok(crate::liveness::LiveResult::Violated) => {
                        return Some(Outcome::Error(ec::TLC_TEMPORAL_PROPERTY_VIOLATED));
                    }
                    Err(e) => return Some(Outcome::Error(crate::liveness::report_error(&e))),
                }
                self.update_runtime_ratio(t0.elapsed().as_millis() as u64);
            } else {
                self.update_runtime_ratio(0);
            }
        }
        // runTLCContinueDoing -> printProgresStats(-1, false): rates per
        // progress interval.
        let factor = PROGRESS_INTERVAL_MS as f64 / 60_000.0;
        let generated = self.stats.generated;
        let distinct = self.seen.len() as u64;
        let spm = (generated.saturating_sub(self.periodic.old_generated) as f64 / factor) as i64;
        let dspm = (distinct.saturating_sub(self.periodic.old_distinct) as f64 / factor) as i64;
        self.periodic.old_generated = generated;
        self.periodic.old_distinct = distinct;
        mp::print_message(
            ec::TLC_PROGRESS_STATS,
            &[
                self.stats.depth.max(1).to_string(),
                mp::format(generated as i64),
                mp::format(distinct as i64),
                mp::format(self.queue.len() as i64),
                mp::format(spm),
                mp::format(dspm),
            ],
        );
        self.periodic.next = Some(
            std::time::Instant::now() + std::time::Duration::from_millis(PROGRESS_INTERVAL_MS),
        );
        None
    }

    /// `ModelChecker.updateRuntimeRatio`.
    fn update_runtime_ratio(&mut self, delta: u64) {
        let p = &mut self.periodic;
        let delta = delta as f64;
        let interval = PROGRESS_INTERVAL_MS as f64;
        let total = p.start.elapsed().as_millis() as f64 - interval - delta;
        let abs_liveness = (total * p.runtime_ratio).max(0.0);
        p.runtime_ratio = (delta + abs_liveness) / (total + interval + delta);
    }

    fn fingerprint(&self, s: &[Value]) -> VResult<u64> {
        state_fingerprint(&self.m.spec, &self.m.fp, s)
    }

    fn holds(&self, ir: &IrRef, s0: &[Value], s1: Option<&[Value]>) -> VResult<bool> {
        self.holds_in(ir, &Env::empty(), s0, s1)
    }

    fn holds_in(&self, ir: &IrRef, env: &Env, s0: &[Value], s1: Option<&[Value]>) -> VResult<bool> {
        eval_pred(&self.m.spec, ir, env, s0, s1)
    }

    /// `Tool.isValid(Action, ...)`: with coverage, the predicate (the body
    /// of a named property) is evaluated in the property's cost model.
    fn holds_cov(
        &self,
        root: Option<u32>,
        ir: &IrRef,
        env: &Env,
        s0: &[Value],
        s1: Option<&[Value]>,
    ) -> VResult<bool> {
        match root {
            Some(r) => {
                let (p, e) = match crate::coverage::root_pred(r) {
                    Some(p) if Arc::ptr_eq(&p, ir) => (p, env.clone()),
                    Some(p) => (p, Env::empty()),
                    None => (ir.clone(), env.clone()),
                };
                crate::coverage::with_cur(r, || self.holds_in(&p, &e, s0, s1))
            }
            None => self.holds_in(ir, env, s0, s1),
        }
    }

    fn in_model(&self, s: &[Value]) -> VResult<bool> {
        for (i, c) in self.m.constraints.iter().enumerate() {
            if crate::coverage::on() {
                // Tool.isInModel(ExprNode, TLCState)
                let r = crate::coverage::with_model(|m| m.constraints[i]);
                let ok = self.holds_cov(r, c, &Env::empty(), s, None)?;
                if let Some(r) = r {
                    if ok {
                        crate::coverage::inc_secondary(r, 1);
                    } else {
                        crate::coverage::inc(r);
                    }
                }
                if !ok {
                    return Ok(false);
                }
                continue;
            }
            if !self.holds(c, s, None)? {
                return Ok(false);
            }
        }
        // _POSSIBLE state-level predicates are tracked as (always TRUE) constraints.
        track_possible(&self.m.spec, s, None, false)?;
        Ok(true)
    }

    /// Evaluate `f` with `TLCGet("level")` = `level`.
    fn at_level<T>(&self, level: u32, f: impl FnOnce(&Self) -> T) -> T {
        use std::sync::atomic::Ordering::Relaxed;
        let saved = runtime().level.swap(level as i64, Relaxed);
        let r = f(self);
        runtime().level.store(saved, Relaxed);
        r
    }

    fn in_actions(&self, s0: &[Value], s1: &[Value]) -> VResult<bool> {
        for (i, c) in self.m.action_constraints.iter().enumerate() {
            if crate::coverage::on() {
                let r = crate::coverage::with_model(|m| m.action_constraints[i]);
                let ok = self.holds_cov(r, c, &Env::empty(), s0, Some(s1))?;
                if let Some(r) = r {
                    if ok {
                        crate::coverage::inc_secondary(r, 1);
                    } else {
                        crate::coverage::inc(r);
                    }
                }
                if !ok {
                    return Ok(false);
                }
                continue;
            }
            if !self.holds(c, s0, Some(s1))? {
                return Ok(false);
            }
        }
        track_possible(&self.m.spec, s0, Some(s1), true)?;
        Ok(true)
    }

    /// Run model checking; prints TLC messages and returns the outcome.
    pub fn run(&mut self) -> Outcome {
        let start = std::time::Instant::now();
        if self.m.spec.module_names.iter().any(|m| m == "TLCExt") {
            TRACE_CTX.with(|t| {
                *t.borrow_mut() = Some(TraceCtx {
                    spec: self.m.spec.clone(),
                    init: self.m.init.clone(),
                    actions: self.m.actions.clone(),
                    fp: self.m.fp.clone(),
                    recs: vec![],
                    cur: None,
                })
            });
        }
        let r = self.run_inner();
        trace_set_cur(None);
        let outcome = match r {
            Ok(o) => o,
            Err(e) => {
                let code = e.code.unwrap_or(ec::GENERAL);
                report_failure(&e);
                Outcome::Error(code)
            }
        };
        if !self.skip_summary {
            self.print_summary(outcome == Outcome::Success || self.summary_as_success);
            // ModelChecker.cleanup: checkpoint if an error was found and states are left.
            let f = features();
            if f.checkpoint && outcome != Outcome::Success && !self.queue.is_empty() {
                let now = mp::now();
                let ms = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.subsec_millis())
                    .unwrap_or(0);
                let stamp = format!(
                    "{}.{:03}",
                    now.get(2..).unwrap_or("").replace([' ', ':'], "-"),
                    ms
                );
                let dir = match &f.metadir {
                    Some(d) => d.clone(),
                    None => format!("states/{}", stamp),
                };
                mp::print_message(ec::TLC_CHECKPOINT_START, &[dir]);
                mp::print_message(ec::TLC_CHECKPOINT_END, &[]);
            }
        }
        let _ = start;
        outcome
    }

    fn update_runtime(&self) {
        let r = runtime();
        use std::sync::atomic::Ordering::Relaxed;
        r.generated.store(self.stats.generated as i64, Relaxed);
        r.distinct.store(self.seen.len() as i64, Relaxed);
        r.queue.store(self.queue.len() as i64, Relaxed);
        r.diameter.store(self.stats.depth as i64, Relaxed);
    }

    fn run_inner(&mut self) -> Result<Outcome, EvalError> {
        let spec = self.m.spec.clone();
        self.update_runtime();
        crate::modules::INITIAL_STATES.store(0, std::sync::atomic::Ordering::Relaxed);
        mp::print_message(ec::TLC_COMPUTING_INIT, &[]);
        // ---- initial states (ModelChecker.doInit / DoInitFunctor)
        let mut violation: Option<Outcome> = None;
        let mut failure: Option<(EvalError, Option<Vec<Value>>)> = None;
        let init = self.m.init.clone();
        {
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                match self.do_init_state(st, false) {
                    Ok(None) => Ok(true),
                    Ok(Some(o)) => {
                        violation = Some(o);
                        Ok(false)
                    }
                    Err(f) => {
                        failure = Some(f);
                        Ok(false)
                    }
                }
            };
            crate::modules::set_current_state_fp(None);
            let r = if crate::coverage::on() {
                let preds = cov_init_preds(&init);
                crate::enumerate::init_states_cov(&spec, &preds, &mut sink)
            } else {
                init_states(&spec, &init, &mut sink)
            };
            if let Err(e) = r {
                // ModelChecker.modelCheck: report, then re-run the initial
                // predicate with CallStackTool (TLC_NESTED_EXPRESSION).
                // Init failures print the plain message (EC.GENERAL, e.getMessage()).
                let code = ec::GENERAL;
                mp::print_error(ec::GENERAL, &[error_text(&e)]);
                crate::eval::callstack::start();
                let mut sink2 = |_: &[Option<Value>]| -> VResult<bool> { Ok(true) };
                // Java evaluates the definition body of a named initial predicate.
                let init_body = match &init.kind {
                    IrKind::Call(id, args) if args.is_empty() => {
                        spec.ops[*id].body.clone().unwrap_or_else(|| init.clone())
                    }
                    _ => init.clone(),
                };
                let failed = init_states(&spec, &init_body, &mut sink2).is_err();
                let stack = crate::eval::callstack::take(&spec);
                if failed {
                    // result = MP.printError(EC.TLC_NESTED_EXPRESSION, ...)
                    mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
                    return Ok(Outcome::Error(ec::TLC_NESTED_EXPRESSION));
                }
                return Ok(Outcome::Error(code));
            }
        }
        if let Some(o) = violation {
            // "exiting, because init failed": no statistics.
            self.skip_summary = true;
            post_conditions_on_error(&spec);
            return Ok(o);
        }
        if let Some((e, err_state)) = failure {
            // Initial state computation fails with an exception.
            let mut code = e.code.unwrap_or(ec::GENERAL);
            match (&err_state, e.eval_exception) {
                (Some(s), false) => {
                    // errState.toString() normalizes sets; if that throws, the
                    // exception escapes ModelChecker to TLC's top-level handler.
                    if let Err(e2) = s.iter().try_for_each(|v| v.check_to_string()) {
                        let e2 = EvalError {
                            eval_exception: false,
                            ..e2
                        };
                        report_failure(&e2);
                        self.skip_summary = true;
                        return Ok(Outcome::Error(ec::GENERAL));
                    }
                    mp::print_error(
                        ec::TLC_INITIAL_STATE,
                        &[error_text(&e), state_to_string(&spec, s)],
                    );
                }
                _ => {
                    if e.code.is_some() {
                        mp::print_error(code, &e.params);
                    } else {
                        mp::print_error(ec::GENERAL, std::slice::from_ref(&e.msg));
                    }
                }
            }
            if e.code.is_none() && !e.eval_exception {
                code = ec::GENERAL;
            }
            // Replay the error with the error stack recorded.
            crate::eval::callstack::start();
            let saved = std::mem::take(&mut self.seen);
            let mut replay_failed = false;
            let mut replay_err: Option<(EvalError, Option<Vec<Value>>)> = None;
            {
                let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                    match self.do_init_state(st, true) {
                        Ok(_) => Ok(true),
                        Err(f) => {
                            replay_failed = true;
                            replay_err = Some(f);
                            Ok(false)
                        }
                    }
                };
                // Java evaluates the definition body of a named initial predicate.
                let init_body = match &init.kind {
                    IrKind::Call(id, args) if args.is_empty() => {
                        spec.ops[*id].body.clone().unwrap_or_else(|| init.clone())
                    }
                    _ => init.clone(),
                };
                if init_states(&spec, &init_body, &mut sink).is_err() {
                    replay_failed = true;
                }
            }
            self.seen = saved;
            if let Some((re, st)) = &replay_err {
                // A state that could not be fingerprinted (outside evaluation).
                let fp_state = st
                    .as_ref()
                    .filter(|s| state_fingerprint(&spec, &self.m.fp, s).is_err());
                if let Some(c) = self.report_replay_fingerprint(re, fp_state.map(|v| &v[..])) {
                    return Ok(Outcome::Error(c));
                }
            }
            let stack = crate::eval::callstack::take(&spec);
            if replay_failed {
                code = mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
            }
            return Ok(Outcome::Error(code));
        }
        let n = self.stats.generated;
        crate::modules::INITIAL_STATES.store(n as i64, std::sync::atomic::Ordering::Relaxed);
        let plural = if n == 1 { "" } else { "s" };
        if n == self.seen.len() as u64 {
            mp::print_message(ec::TLC_INIT_GENERATED1, &[n.to_string(), plural.into()]);
        } else {
            mp::print_message(
                ec::TLC_INIT_GENERATED2,
                &[n.to_string(), plural.into(), self.seen.len().to_string()],
            );
        }
        self.update_runtime();

        // Finished if there is no next-state relation (ModelChecker.modelCheckImpl).
        if self.m.actions.is_empty() {
            if self.queue.is_empty() {
                if let Some(code) = check_post_conditions(&spec) {
                    return Ok(Outcome::Error(code));
                }
                self.report_success();
                return Ok(Outcome::Success);
            }
            self.skip_summary = true;
            return Ok(Outcome::Error(mp::print_error(
                ec::TLC_STATES_AND_NO_NEXT_ACTION,
                &[],
            )));
        }

        // ---- BFS
        let actions = self.m.actions.clone();
        self.periodic.next =
            Some(std::time::Instant::now() + std::time::Duration::from_millis(FIRST_PERIODIC_MS));
        loop {
            if self.periodic_due() {
                if let Some(o) = self.do_periodic_work() {
                    return Ok(o);
                }
            }
            let Some((cur, cur_idx, level)) = self.queue.pop_front() else {
                break;
            };
            if crate::modules::EXIT_REQUESTED.load(std::sync::atomic::Ordering::Relaxed) {
                // TLCSet("exit", TRUE): stop exploring (ModelChecker.stop()).
                self.queue.push_front((cur, cur_idx, level));
                break;
            }
            runtime().queue.store(
                self.queue.len() as i64,
                std::sync::atomic::Ordering::Relaxed,
            );
            crate::modules::set_current_state_fp(Some(self.trace[cur_idx as usize].fp));
            trace_set_cur(Some((cur_idx, true)));
            runtime()
                .level
                .store(level as i64, std::sync::atomic::Ordering::Relaxed);
            let pre = self.stats.generated;
            let mut unseen_succ: u32 = 0;
            let mut live_set = if self.live.is_some() {
                Some(crate::liveness::SetOfStates::new(self.live_multiplier * 16))
            } else {
                None
            };
            for (ai, action) in actions.iter().enumerate() {
                let mut stop: Option<Outcome> = None;
                let mut perr: Option<EvalError> = None;
                let mut extra = 0u64;
                let r = {
                    let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                        // Worker.addElement: process each successor as it is generated.
                        match self.add_successor(
                            st,
                            ai,
                            &cur,
                            cur_idx,
                            level,
                            &mut unseen_succ,
                            &mut live_set,
                        ) {
                            Ok(None) => Ok(true),
                            Ok(Some(o)) => {
                                stop = Some(o);
                                Ok(false)
                            }
                            Err(e) => {
                                perr = Some(e);
                                Ok(false)
                            }
                        }
                    };
                    let root = if crate::coverage::on() {
                        crate::coverage::clear_values();
                        crate::coverage::with_model(|m| m.actions[ai])
                            .unwrap_or(crate::coverage::NONE)
                    } else {
                        crate::coverage::NONE
                    };
                    crate::coverage::with_cur(root, || {
                        crate::enumerate::next_states_counted(
                            &spec,
                            &action.ir,
                            &action.env,
                            &cur,
                            &mut sink,
                            &mut extra,
                        )
                    })
                };
                // Tool.getNextStates (OPCODE_cdot) counts intermediate states
                // as generated before the composed successors are processed.
                self.stats.generated += extra;
                if let Some(e) = perr {
                    if std::mem::take(&mut self.fp_failed) {
                        // Worker: a successor could not be fingerprinted.
                        return self.next_failed_inner(&cur, cur_idx, e, true, None, live_set);
                    }
                    if let Some(succ) = self.err_succ.take() {
                        // Worker.addElement: a (action) constraint failed on succ.
                        return self.next_failed_inner(
                            &cur,
                            cur_idx,
                            e,
                            false,
                            Some(succ),
                            live_set,
                        );
                    }
                    return Err(e);
                }
                if let Some(o) = stop {
                    if let Some(code) = self.replay_code.take() {
                        return self.after_next_failed(&cur, cur_idx, code, live_set);
                    }
                    return Ok(o);
                }
                if let Err(e) = r {
                    return self.next_failed_live(&cur, cur_idx, e, live_set);
                }
            }
            if self.m.check_deadlock && pre == self.stats.generated {
                mp::print_error(ec::TLC_DEADLOCK_REACHED, &[]);
                self.print_trace(cur_idx, None)?;
                post_conditions_on_error(&spec);
                return Ok(Outcome::Error(ec::TLC_DEADLOCK_REACHED));
            }
            // Finally, add the state to the behavior graph (Worker.doNextCheckLiveness).
            if let Some(mut ls) = live_set {
                let cur_fp = self.trace[cur_idx as usize].fp;
                ls.put(cur_fp, cur.clone());
                let items = ls.items();
                let r = self
                    .live
                    .as_mut()
                    .unwrap()
                    .add_next_state(&cur, cur_fp, &items);
                match r {
                    Ok(false) => {}
                    Ok(true) => return Ok(Outcome::Error(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR)),
                    Err(e) => {
                        // Worker.doNextCheckLiveness: re-run with CallStackTool;
                        // if that records a call stack it is printed and
                        // ModelChecker skips its own replay.
                        crate::eval::callstack::start();
                        let _ = self
                            .live
                            .as_mut()
                            .unwrap()
                            .add_next_state(&cur, cur_fp, &items);
                        let had_stack = crate::eval::callstack::has_stack();
                        let stack = crate::eval::callstack::take(&spec);
                        if had_stack {
                            mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
                            self.summary_as_success = true;
                        }
                        // ModelChecker.doNextFailed
                        let code = if e.eval_exception {
                            e.code.unwrap_or(ec::GENERAL)
                        } else {
                            ec::GENERAL
                        };
                        report_failure(&e);
                        self.print_trace(cur_idx, None)?;
                        // doNextFailed returns normally: Worker.run still
                        // records this state's outdegree sample.
                        *self.stats.outdegree.entry(unseen_succ).or_insert(0) += 1;
                        return Ok(Outcome::Error(code));
                    }
                }
                if ls.capacity() > self.live_multiplier * 16 {
                    self.live_multiplier += 1;
                }
            }
            *self.stats.outdegree.entry(unseen_succ).or_insert(0) += 1;
            self.update_runtime();
        }
        // Always check liveness properties at the end.
        if let Some(live) = &mut self.live {
            mp::print_message(
                ec::TLC_PROGRESS_STATS,
                &[
                    self.stats.depth.max(1).to_string(),
                    mp::format(self.stats.generated as i64),
                    mp::format(self.seen.len() as i64),
                    mp::format(self.queue.len() as i64),
                ],
            );
            match live.final_check() {
                Ok(crate::liveness::LiveResult::Ok) => {}
                Ok(crate::liveness::LiveResult::Violated) => {
                    return Ok(Outcome::Error(ec::TLC_TEMPORAL_PROPERTY_VIOLATED));
                }
                Err(e) => {
                    return Ok(Outcome::Error(crate::liveness::report_error(&e)));
                }
            }
        }
        // We get here because the checking has been completed: check the postcondition.
        self.update_runtime();
        if let Some(code) = check_post_conditions(&spec) {
            return Ok(Outcome::Error(code));
        }
        self.report_success();
        Ok(Outcome::Success)
    }

    /// `DoInitFunctor.addElement`. Returns a violation outcome, or the error
    /// (with the state it occurred on) if checking the state failed.
    /// `replay`: re-check invariants even of known states (call-stack replay).
    fn do_init_state(
        &mut self,
        st: &[Option<Value>],
        replay: bool,
    ) -> Result<Option<Outcome>, (EvalError, Option<Vec<Value>>)> {
        // TLCGet("level") of an initial state is 1 (outside of the initial predicate).
        use std::sync::atomic::Ordering::Relaxed;
        let saved = runtime().level.swap(1, Relaxed);
        let r = self.do_init_state0(st, replay);
        runtime().level.store(saved, Relaxed);
        r
    }

    fn do_init_state0(
        &mut self,
        st: &[Option<Value>],
        replay: bool,
    ) -> Result<Option<Outcome>, (EvalError, Option<Vec<Value>>)> {
        if crate::coverage::on() {
            return crate::coverage::with_cur(crate::coverage::NONE, || {
                self.do_init_state1(st, replay)
            });
        }
        self.do_init_state1(st, replay)
    }

    fn do_init_state1(
        &mut self,
        st: &[Option<Value>],
        replay: bool,
    ) -> Result<Option<Outcome>, (EvalError, Option<Vec<Value>>)> {
        let spec = self.m.spec.clone();
        if !replay {
            // DoInitFunctor.addElement: progress at powers of two.
            if self.stats.generated > 1 && self.stats.generated.is_power_of_two() {
                mp::print_message(
                    ec::TLC_COMPUTING_INIT_PROGRESS,
                    &[self.stats.generated.to_string()],
                );
            }
            self.stats.generated += 1;
        }
        let s = match complete(st) {
            Some(s) => s,
            None => {
                let missing: Vec<String> = st
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| v.is_none())
                    .map(|(i, _)| spec.vars[i].to_string())
                    .collect();
                mp::print_error(
                    ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL,
                    &[
                        if missing.len() > 1 {
                            "s are".into()
                        } else {
                            " is".into()
                        },
                        missing.join(", "),
                    ],
                );
                return Ok(Some(Outcome::Error(
                    ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL,
                )));
            }
        };
        let fail = |e: EvalError, s: &Vec<Value>| (e, Some(s.clone()));
        let in_model = self.in_model(&s).map_err(|e| fail(e, &s))?;
        let s = Arc::new(s);
        let mut seen = false;
        if in_model {
            let fp = self.fingerprint(&s).map_err(|e| fail(e, &s))?;
            seen = !self.seen.insert(fp);
            if !seen && !replay {
                let idx = self.trace.len() as u64;
                self.trace.push(TraceRec {
                    parent: u64::MAX,
                    fp,
                });
                trace_push(u64::MAX, fp);
                self.stats.depth = self.stats.depth.max(1);
                self.queue.push_back((s.clone(), idx, 1));
                if let Some(live) = self.live.as_mut() {
                    if let Err(e) = live.add_init_state(&s, fp) {
                        return Ok(Some(Outcome::Error(crate::liveness::report_error(&e))));
                    }
                }
            }
        }
        if seen && !replay {
            return Ok(None);
        }
        let cont = features().cont;
        for (ii, (name, inv, ienv)) in self.m.invariants.iter().enumerate() {
            let root = cov_root(|m| m.invariants.get(ii).copied());
            let ok = self
                .holds_cov(root, inv, ienv, &s, None)
                .map_err(|e| fail(e, &s))?;
            if !ok {
                let shown = eval_alias_trace(&spec, &s, &s, 1, std::slice::from_ref(&s));
                mp::print_error(
                    ec::TLC_INVARIANT_VIOLATED_INITIAL,
                    &[name.clone(), shown_to_string(&spec, &shown, None)],
                );
                if !cont {
                    return Ok(Some(Outcome::Error(ec::TLC_INVARIANT_VIOLATED_INITIAL)));
                }
            }
        }
        for (ii, (name, p, penv)) in self.m.implied_inits.iter().enumerate() {
            let root = cov_root(|m| m.implied_inits.get(ii).copied());
            let ok = self
                .holds_cov(root, p, penv, &s, None)
                .map_err(|e| fail(e, &s))?;
            if !ok {
                let shown = eval_alias_trace(&spec, &s, &s, 1, std::slice::from_ref(&s));
                mp::print_error(
                    ec::TLC_PROPERTY_VIOLATED_INITIAL,
                    &[name.clone(), shown_to_string(&spec, &shown, None)],
                );
                return Ok(Some(Outcome::Error(ec::TLC_PROPERTY_VIOLATED_INITIAL)));
            }
        }
        Ok(None)
    }

    /// `Worker.addElement`: count, check and enqueue one successor of `cur`.
    #[allow(clippy::too_many_arguments)]
    /// Worker.addElement. Constraints, invariants etc. are evaluated with the
    /// successor as `s0`, so `TLCGet("level")` is the successor's level.
    fn add_successor(
        &mut self,
        st: &[Option<Value>],
        ai: usize,
        cur: &Arc<Vec<Value>>,
        cur_idx: u64,
        level: u32,
        unseen_succ: &mut u32,
        live_set: &mut Option<crate::liveness::SetOfStates>,
    ) -> VResult<Option<Outcome>> {
        use std::sync::atomic::Ordering::Relaxed;
        runtime().level.store(level as i64 + 1, Relaxed);
        trace_set_cur(Some((cur_idx, false)));
        let r = if crate::coverage::on() {
            crate::coverage::with_cur(crate::coverage::NONE, || {
                self.add_successor_inner(st, ai, cur, cur_idx, level, unseen_succ, live_set)
            })
        } else {
            self.add_successor_inner(st, ai, cur, cur_idx, level, unseen_succ, live_set)
        };
        trace_set_cur(Some((cur_idx, true)));
        runtime().level.store(level as i64, Relaxed);
        r
    }

    #[allow(clippy::too_many_arguments)]
    fn add_successor_inner(
        &mut self,
        st: &[Option<Value>],
        ai: usize,
        cur: &Arc<Vec<Value>>,
        cur_idx: u64,
        level: u32,
        unseen_succ: &mut u32,
        live_set: &mut Option<crate::liveness::SetOfStates>,
    ) -> VResult<Option<Outcome>> {
        let spec = self.m.spec.clone();
        let actions = &self.m.actions;
        let action = actions[ai].clone();
        let _ = &action;
        let action_root = cov_root(|m| m.actions.get(ai).copied());
        if let Some(r) = action_root {
            crate::coverage::inc(r);
        }
        self.stats.generated += 1;
        let s = match complete(st) {
            Some(s) => s,
            None => {
                let missing: Vec<String> = st
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| v.is_none())
                    .map(|(i, _)| spec.vars[i].to_string())
                    .collect();
                let plural = if missing.len() > 1 { "s are" } else { " is" };
                if actions.len() == 1 {
                    mp::print_error(
                        ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT,
                        &[plural.into(), missing.join(", ")],
                    );
                } else {
                    mp::print_error(
                        ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT,
                        &[
                            action
                                .name
                                .clone()
                                .unwrap_or_else(|| "UnnamedAction".into()),
                            plural.into(),
                            missing.join(", "),
                        ],
                    );
                }
                // TLCTrace.printTrace(curState, succState): the
                // incomplete successor is printed with null values.
                self.print_trace_partial(cur_idx, st, &action.location(&spec))?;
                return Ok(Some(Outcome::Error(
                    ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT,
                )));
            }
        };
        let in_model = match self.in_model(&s).and_then(|b| {
            // isInActions(curState, succState): TLCGet("level") is curState's.
            Ok(b && self.at_level(level, |me| me.in_actions(cur, &s))?)
        }) {
            Ok(b) => b,
            Err(e) => {
                self.err_succ = Some(s.clone());
                return Err(e);
            }
        };
        let mut unseen = true;
        let mut fp = 0;
        let s = Arc::new(s);
        if in_model {
            fp = match self.fingerprint(&s) {
                Ok(fp) => fp,
                Err(e) => {
                    self.fp_failed = true;
                    return Err(e);
                }
            };
            // A state marked explored by TLCExt!PickSuccessor is already in
            // Java's fingerprint set.
            unseen = self.seen.insert(fp) && !pick_explored(fp);
            if unseen {
                if let Some(r) = action_root {
                    crate::coverage::inc_secondary(r, 1);
                }
            }
            if let Some(ls) = live_set.as_mut() {
                ls.put(fp, s.clone());
            }
        }
        if unseen && in_model {
            self.trace.push(TraceRec {
                parent: cur_idx,
                fp,
            });
            trace_push(cur_idx, fp);
            trace_set_cur(Some((self.trace.len() as u64 - 1, true)));
            self.stats.depth = self.stats.depth.max(level as u64 + 1);
            *unseen_succ += 1;
        }
        let succ_idx = self.trace.len() as u64 - 1;
        if unseen {
            for (ii, (name, inv, ienv)) in self.m.invariants.iter().enumerate() {
                let root = cov_root(|m| m.invariants.get(ii).copied());
                let ok = match self.holds_cov(root, inv, ienv, &s, None) {
                    Ok(b) => b,
                    Err(e) => {
                        mp::print_error(
                            ec::TLC_INVARIANT_EVALUATION_FAILED,
                            &[name.clone(), error_text(&e)],
                        );
                        self.print_trace(cur_idx, Some(&s))?;
                        // doNextEvalFailed keeps the call stack: replay.
                        self.replay_code = Some(ec::TLC_INVARIANT_EVALUATION_FAILED);
                        return Ok(Some(Outcome::Error(ec::TLC_INVARIANT_EVALUATION_FAILED)));
                    }
                };
                if !ok {
                    mp::print_error(
                        ec::TLC_INVARIANT_VIOLATED_BEHAVIOR,
                        std::slice::from_ref(name),
                    );
                    if features().cont {
                        // -continue: print the trace and go on (Worker.doNextCheckInvariants).
                        self.print_trace(cur_idx, Some(&s))?;
                        break;
                    }
                    post_conditions_on_error(&spec);
                    if in_model {
                        self.print_trace(succ_idx, None)?;
                    } else {
                        self.print_trace(cur_idx, Some(&s))?;
                    }
                    return Ok(Some(Outcome::Error(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR)));
                }
            }
        }
        for (ii, (name, act, aenv)) in self.m.implied_actions.iter().enumerate() {
            let root = cov_root(|m| m.implied_actions.get(ii).copied());
            // tool.isValid(act, curState, succState): curState's level.
            let ok = match self.at_level(level, |me| me.holds_cov(root, act, aenv, cur, Some(&s))) {
                Ok(b) => b,
                Err(e) => {
                    mp::print_error(
                        ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED,
                        &[name.clone(), error_text(&e)],
                    );
                    self.print_trace(cur_idx, Some(&s))?;
                    self.replay_code = Some(ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED);
                    return Ok(Some(Outcome::Error(
                        ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED,
                    )));
                }
            };
            if !ok {
                mp::print_error(
                    ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR,
                    std::slice::from_ref(name),
                );
                if features().cont {
                    self.print_trace(cur_idx, Some(&s))?;
                    break;
                }
                post_conditions_on_error(&spec);
                if unseen && in_model {
                    self.print_trace(succ_idx, None)?;
                } else {
                    self.print_trace(cur_idx, Some(&s))?;
                }
                return Ok(Some(Outcome::Error(
                    ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR,
                )));
            }
        }
        if in_model && unseen {
            if crate::coverage::on() {
                // Worker.addElement: the variables' distinct values.
                let fp64 = &self.m.fp;
                let fps: Vec<u64> = s
                    .iter()
                    .map(|v| v.fingerprint(fp64, fp64.new_fp()).unwrap_or(0))
                    .collect();
                crate::coverage::count_state(&fps);
            }
            self.queue.push_back((s, succ_idx, level + 1));
        }
        Ok(None)
    }

    /// `ModelChecker.doNextFailed` for a failed next-state evaluation; `live_set`
    /// holds the successors collected so far for liveness checking.
    fn next_failed_live(
        &mut self,
        cur: &[Value],
        cur_idx: u64,
        e: EvalError,
        live_set: Option<crate::liveness::SetOfStates>,
    ) -> Result<Outcome, EvalError> {
        self.next_failed_inner(cur, cur_idx, e, false, None, live_set)
    }

    /// `ModelChecker.doNextFailed` plus the `CallStackTool` replay. With
    /// `fp_succ`, the failure was fingerprinting a successor: Java's attempt
    /// to print that successor in the trace fails the same way and is
    /// reported a second time.
    fn next_failed_inner(
        &mut self,
        cur: &[Value],
        cur_idx: u64,
        e: EvalError,
        fp_succ: bool,
        succ: Option<Vec<Value>>,
        live_set: Option<crate::liveness::SetOfStates>,
    ) -> Result<Outcome, EvalError> {
        let code = e.code.unwrap_or(ec::GENERAL);
        report_failure(&e);
        self.print_trace(cur_idx, succ.as_deref())?;
        if fp_succ {
            report_failure(&e);
        }
        self.after_next_failed(cur, cur_idx, code, live_set)
    }

    /// What follows `ModelChecker.doNextFailed`/`doNextEvalFailed` (which
    /// set the error state with keepCallStack): the worker's liveness step,
    /// then ModelChecker's `CallStackTool` replay of `doNext` on `cur`.
    fn after_next_failed(
        &mut self,
        cur: &[Value],
        cur_idx: u64,
        code: i32,
        live_set: Option<crate::liveness::SetOfStates>,
    ) -> Result<Outcome, EvalError> {
        // Worker.run: doNextFailed returns normally, so the worker still adds
        // the state to the behavior graph (doNextCheckLiveness). If that throws
        // too, its CallStackTool re-run prints the call stack and tells
        // ModelChecker not to replay the step (keepCallStack = false).
        if let (Some(mut ls), true) = (live_set, self.live.is_some()) {
            let cur_fp = self.trace[cur_idx as usize].fp;
            let cur_st = std::sync::Arc::new(cur.to_vec());
            ls.put(cur_fp, cur_st.clone());
            let items = ls.items();
            if self
                .live
                .as_mut()
                .unwrap()
                .add_next_state(&cur_st, cur_fp, &items)
                .is_err()
            {
                let spec = self.m.spec.clone();
                crate::eval::callstack::start();
                let _ = self
                    .live
                    .as_mut()
                    .unwrap()
                    .add_next_state(&cur_st, cur_fp, &items);
                let had_stack = crate::eval::callstack::has_stack();
                let stack = crate::eval::callstack::take(&spec);
                if had_stack {
                    mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
                    return Ok(Outcome::Error(code));
                }
            }
        }
        // ModelChecker: re-run the failing step with CallStackTool and report
        // the nested expressions (TLC_NESTED_EXPRESSION).
        let spec = self.m.spec.clone();
        let fp64 = self.m.fp.clone();
        crate::eval::callstack::start();
        let mut failed: Option<EvalError> = None;
        let mut fp_state: Option<(Vec<Value>, EvalError)> = None;
        'actions: for a in &self.m.actions {
            // ModelChecker.doNext: the successors of an action are computed
            // first; constraints and fingerprints are evaluated afterwards
            // (with only their own frames on the call stack).
            let mut succs: Vec<Vec<Value>> = vec![];
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                if let Some(s) = complete(st) {
                    succs.push(s);
                }
                Ok(true)
            };
            if let Err(re) = next_states(&spec, &a.ir, &a.env, cur, &mut sink) {
                failed = Some(re);
                break;
            }
            for s in succs {
                let r = self
                    .in_model(&s)
                    .and_then(|b| Ok(b && self.in_actions(cur, &s)?));
                let in_model = match r {
                    Err(re) => {
                        failed = Some(re);
                        break 'actions;
                    }
                    Ok(b) => b,
                };
                let mut unseen = true;
                if in_model {
                    // ModelChecker.isSeenState: the replay adds to the
                    // fingerprint set (and the trace) like a regular step.
                    let fp = match state_fingerprint(&spec, &fp64, &s) {
                        Ok(fp) => fp,
                        Err(fe) => {
                            fp_state = Some((s, fe));
                            break 'actions;
                        }
                    };
                    unseen = self.seen.insert(fp);
                    if unseen {
                        self.trace.push(TraceRec {
                            parent: cur_idx,
                            fp,
                        });
                        trace_push(cur_idx, fp);
                    }
                }
                // ModelChecker.doNextCheckInvariants / doNextCheckImplied: an
                // evaluation failure ends the replay with that exception; a
                // violation ends it silently (the error state is already set).
                if unseen {
                    for (_, inv, ienv) in &self.m.invariants {
                        match self.holds_in(inv, ienv, &s, None) {
                            Ok(true) => {}
                            Ok(false) => break 'actions,
                            Err(re) => {
                                failed = Some(re);
                                break 'actions;
                            }
                        }
                    }
                }
                for (_, act, aenv) in &self.m.implied_actions {
                    match self.holds_in(act, aenv, cur, Some(&s)) {
                        Ok(true) => {}
                        Ok(false) => break 'actions,
                        Err(re) => {
                            failed = Some(re);
                            break 'actions;
                        }
                    }
                }
                if in_model && unseen {
                    let level = runtime().level.load(std::sync::atomic::Ordering::Relaxed);
                    let idx = self.trace.len() as u64 - 1;
                    self.queue.push_back((Arc::new(s), idx, level as u32 + 1));
                }
            }
        }
        let fp_state = match fp_state {
            Some((s, fe)) => {
                failed.get_or_insert(fe);
                Some(s)
            }
            None => None,
        };
        let mut code = code;
        if let Some(re) = failed {
            if let Some(c) = self.report_replay_fingerprint(&re, fp_state.as_deref()) {
                return Ok(Outcome::Error(c));
            }
            let stack = crate::eval::callstack::take(&spec);
            mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
            // ModelChecker: an EvalException keeps its error code; any other
            // exception yields TLC_NESTED_EXPRESSION.
            code = if re.eval_exception {
                re.code.unwrap_or(ec::GENERAL)
            } else {
                ec::TLC_NESTED_EXPRESSION
            };
        } else {
            let _ = crate::eval::callstack::take(&spec);
            // The replay did not fail: ModelChecker's result stays NO_ERROR
            // (runTLC returns it when the call stack is to be kept).
            self.summary_as_success = true;
        }
        Ok(Outcome::Error(code))
    }

    /// After a failed `CallStackTool` replay: if the failure went through a
    /// value with a source (a `FingerprintException` in Java), report
    /// `TLC_FINGERPRINT_EXCEPTION` (`cTool.hasCallStack() ? cTool.toString()
    /// : fe.getTrace()`, root cause) and return its code. `fp_state` is a
    /// state whose fingerprinting failed during the replay.
    fn report_replay_fingerprint(
        &self,
        err: &EvalError,
        fp_state: Option<&[Value]>,
    ) -> Option<i32> {
        let spec = &self.m.spec;
        let frames = crate::eval::fpsrc::take_frames();
        let trace = if crate::eval::callstack::has_stack() {
            if frames.is_empty() {
                return None;
            }
            crate::eval::callstack::take_with(spec, &frames)
        } else {
            let s = fp_state?;
            let v = s.iter().find(|v| v.fingerprint(&self.m.fp, 0).is_err())?;
            let t = crate::eval::fpsrc::fingerprint_trace(spec, &self.m.fp, v);
            let _ = crate::eval::callstack::take(spec);
            if t.is_empty() {
                return None;
            }
            t
        };
        Some(mp::print_error(
            ec::TLC_FINGERPRINT_EXCEPTION,
            &[trace, error_text(err)],
        ))
    }

    fn report_success(&self) {
        let distinct = self.seen.len() as f64;
        let generated = self.stats.generated as f64;
        let optimistic = distinct * ((generated - distinct) / 2f64.powi(64));
        // ModelChecker.reportSuccess(FPSet, long): the one-parameter form is used
        // whenever the optimistic estimate is below 1E-10 (including 0 states).
        if optimistic < 1e-10 {
            mp::print_message(
                ec::TLC_SUCCESS,
                &[format!("val = {}", probability_to_string(optimistic, 2))],
            );
        } else {
            // Actual-fingerprint estimate: 1 / (minimum distance between fingerprints).
            let mut fps: Vec<u64> = self.seen.iter().copied().collect();
            fps.sort_unstable();
            let mut dist = u64::MAX;
            for w in fps.windows(2) {
                dist = dist.min(w[1] - w[0]);
            }
            let actual = 1.0 / dist as f64;
            mp::print_message(
                ec::TLC_SUCCESS,
                &[
                    format!("val = {}", probability_to_string(optimistic, 2)),
                    format!("val = {}", probability_to_string(round_sig(actual, 2), 2)),
                ],
            );
        }
    }

    fn print_summary(&self, success: bool) {
        crate::coverage::report_now();
        mp::print_message(
            ec::TLC_STATS,
            &[
                self.stats.generated.to_string(),
                self.seen.len().to_string(),
                self.queue.len().to_string(),
            ],
        );
        mp::print_message(
            ec::TLC_SEARCH_DEPTH,
            &[if self.stats.generated == 0 {
                "0".into()
            } else {
                self.stats.depth.max(1).to_string()
            }],
        );
        if success {
            let obs: u64 = self.stats.outdegree.values().sum();
            if obs > 0 {
                let min = *self.stats.outdegree.keys().next().unwrap();
                let max = *self.stats.outdegree.keys().last().unwrap();
                let sum: u64 = self
                    .stats
                    .outdegree
                    .iter()
                    .map(|(k, v)| *k as u64 * v)
                    .sum();
                let mean = sum as f64 / obs as f64;
                let pos = (obs as f64 * 0.95) as u64;
                let mut cnt = 0;
                let mut p95 = 0;
                for (k, v) in &self.stats.outdegree {
                    cnt += v;
                    if cnt > pos {
                        p95 = *k;
                        break;
                    }
                }
                mp::print_message(
                    ec::TLC_STATE_GRAPH_OUTDEGREE,
                    &[
                        min.to_string(),
                        java_round(mean).to_string(),
                        p95.to_string(),
                        max.to_string(),
                    ],
                );
            }
        }
    }

    // ------------------------------------------------------------- traces

    /// Reconstruct the states on the path to trace record `idx` by replaying
    /// fingerprints (like TLCTrace.getTrace).
    fn reconstruct(&self, idx: u64) -> VResult<Vec<(Vec<Value>, String)>> {
        let mut fps = vec![];
        let mut cur = idx;
        loop {
            let r = &self.trace[cur as usize];
            fps.push(r.fp);
            if r.parent == u64::MAX {
                break;
            }
            cur = r.parent;
        }
        fps.reverse();
        reconstruct_path(
            &self.m.spec,
            &self.m.init,
            &self.m.actions,
            &self.m.fp,
            &fps,
        )
    }

    /// `printTrace(s1, s2)` with an incompletely specified successor `s2`.
    fn print_trace_partial(&self, idx: u64, st: &[Option<Value>], info: &str) -> VResult<()> {
        let spec = self.m.spec.clone();
        mp::print_error(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT, &[]);
        let states = self.reconstruct(idx)?;
        let n = states.len();
        let mut last: Option<Shown> = None;
        for (k, (s, i)) in states.iter().enumerate() {
            let shown = Shown::plain(Arc::new(s.clone()));
            print_shown(
                &spec,
                k + 1,
                i,
                &shown,
                if k == 0 { None } else { last.as_ref() },
            );
            last = Some(shown);
        }
        let val = |v: &Option<Value>| {
            v.as_ref()
                .map(crate::pretty::ppr)
                .unwrap_or_else(|| "null".into())
        };
        let mut out = String::new();
        if spec.vars.len() == 1 {
            out.push_str(&format!("{} = {}\n", spec.vars[0].as_str(), val(&st[0])));
        } else {
            for (i, v) in spec.vars.iter().enumerate() {
                out.push_str(&format!("/\\ {} = {}\n", v.as_str(), val(&st[i])));
            }
        }
        crate::spec_te::record_partial_state(n + 1, st);
        mp::print_state(
            ec::TLC_STATE_PRINT2,
            &[(n + 1).to_string(), info.to_string(), out],
        );
        Ok(())
    }

    /// `TLCTrace.printTrace(s1, s2)`: the path to trace record `idx` (s1),
    /// optionally followed by the successor `extra` (s2).
    fn print_trace(&self, idx: u64, extra: Option<&[Value]>) -> VResult<()> {
        let spec = self.m.spec.clone();
        mp::print_error(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT, &[]);
        let states = self.reconstruct(idx)?;
        let s1_initial = states.len() == 1;
        let mut all: Vec<(Arc<Vec<Value>>, String)> =
            states.into_iter().map(|(s, i)| (Arc::new(s), i)).collect();
        if let Some(s) = extra {
            let prev = all.last().unwrap().0.clone();
            let mut info = "<Action>".to_string();
            for a in &self.m.actions {
                let mut hit = false;
                let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                    if let Some(x) = complete(st) {
                        if x.len() == s.len()
                            && x.iter()
                                .zip(s.iter())
                                .all(|(a, b)| a.equals(b).unwrap_or(false))
                        {
                            hit = true;
                            return Ok(false);
                        }
                    }
                    Ok(true)
                };
                next_states(&spec, &a.ir, &a.env, &prev, &mut sink)?;
                if hit {
                    info = a.location(&spec);
                    break;
                }
            }
            all.push((Arc::new(s.to_vec()), info));
        }
        let n = all.len();
        let mut last: Option<Shown> = None;
        for k in 0..n {
            let cur = &all[k].0;
            let shown = if s1_initial && extra.is_none() {
                Shown::plain(cur.clone())
            } else {
                let succ = if k + 1 < n {
                    all[k + 1].0.clone()
                } else {
                    cur.clone()
                };
                let prefix: Vec<Arc<Vec<Value>>> = all[..=k].iter().map(|x| x.0.clone()).collect();
                eval_alias_trace(&spec, cur, &succ, k + 1, &prefix)
            };
            // The final state of a safety trace is printed in full.
            let prev = if k + 1 == n { None } else { last.as_ref() };
            print_shown(&spec, k + 1, &all[k].1, &shown, prev);
            last = Some(shown);
        }
        Ok(())
    }
}

/// Java `Math.round(double)`.
fn java_round(x: f64) -> i64 {
    (x + 0.5).floor() as i64
}

fn round_sig(x: f64, digits: i32) -> f64 {
    if x == 0.0 {
        return 0.0;
    }
    let d = x.abs().log10().floor() as i32 + 1;
    let p = 10f64.powi(digits - d);
    (x * p).round() / p
}

/// Java `Double.toString(double)`.
pub fn java_double_to_string(v: f64) -> String {
    if v == 0.0 {
        return "0.0".into();
    }
    let a = v.abs();
    if (1e-3..1e7).contains(&a) {
        let s = format!("{}", v);
        if s.contains('.') {
            s
        } else {
            format!("{}.0", s)
        }
    } else {
        let s = format!("{:e}", v);
        let (m, e) = s.split_once('e').unwrap();
        let m = if m.contains('.') {
            m.to_string()
        } else {
            format!("{}.0", m)
        };
        format!("{}E{}", m, e)
    }
}

/// Port of `AbstractChecker.ProbabilityToString`.
pub fn probability_to_string(val: f64, significant: usize) -> String {
    if val == 0.0 {
        return "0.0".into();
    }
    let vs: Vec<char> = java_double_to_string(val).chars().collect();
    let len = vs.len();
    let mut result = String::new();
    let mut next = 0;
    let mut found = 0;
    while next < len && vs[next] == '0' {
        next += 1;
    }
    while next < len && vs[next].is_ascii_digit() {
        result.push(vs[next]);
        found += 1;
        next += 1;
    }
    if next == len {
        return result;
    } else if vs[next] != '.' {
        return vs.iter().collect();
    }
    if found >= significant {
        next += 1;
        while next < len && vs[next].is_ascii_digit() {
            next += 1;
        }
    } else {
        next += 1;
        result.push('.');
        if found == 0 {
            while next < len && vs[next] == '0' {
                next += 1;
                result.push('0');
            }
        }
        while next < len && vs[next].is_ascii_digit() && found < significant {
            result.push(vs[next]);
            next += 1;
            found += 1;
        }
        if next < len && vs[next].is_ascii_digit() && vs[next].to_digit(10).unwrap() >= 5 {
            let mut r: Vec<char> = result.chars().collect();
            let mut prev = r.len() as isize - 1;
            loop {
                if prev < 0 {
                    r.insert(0, '1');
                    break;
                }
                let c = r[prev as usize];
                if c.is_ascii_digit() {
                    if c == '9' {
                        r[prev as usize] = '0';
                    } else {
                        r[prev as usize] =
                            char::from_digit(c.to_digit(10).unwrap() + 1, 10).unwrap();
                        break;
                    }
                }
                prev -= 1;
            }
            result = r.into_iter().collect();
        }
        while next < len && vs[next].is_ascii_digit() {
            next += 1;
        }
    }
    if next >= len {
        return result;
    }
    if vs[next] == 'E' {
        next += 1;
        result.push('E');
        while next < len {
            result.push(vs[next]);
            next += 1;
        }
        return result;
    }
    vs.iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn prob() {
        assert_eq!(
            java_double_to_string(5.421010862427522E-20),
            "5.421010862427522E-20"
        );
        assert_eq!(probability_to_string(5.421010862427522E-20, 2), "5.4E-20");
        assert_eq!(probability_to_string(1.0E-18, 2), "1.0E-18");
    }
}

//! Breadth-first model checker (port of `tlc2.tool.ModelChecker` / `Worker`).

use crate::compile::Spec;
use crate::ec;
use crate::enumerate::{init_states, next_states};
use crate::eval::*;
use crate::fp64::Fp64;
use crate::ir::*;
use crate::mp;
use crate::value::*;
use crate::varc::VArc;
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
    /// `Action.con` as the debugger shows it: the bindings of the
    /// quantifiers and operator parameters the action was split from
    /// (newest first).
    pub dbg_ctx: Arc<Vec<(String, Value)>>,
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
/// The predicate `Tool.isInModel`/`isInActions` evaluate for a constraint
/// named in the configuration: its definition's body (SpecProcessor stores
/// `def.getBody()`), so a call stack starts in the body rather than at the
/// configuration's reference to the name. (The reference itself is kept in
/// `Model` for coverage and `TLCGet("spec")`.)
#[inline]
pub(crate) fn constraint_body<'a>(spec: &'a Spec, c: &'a IrRef) -> &'a IrRef {
    if let IrKind::Call(id, a) = &c.kind {
        if a.is_empty() {
            if let Some(b) = &spec.ops[*id].body {
                return b;
            }
        }
    }
    c
}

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
    span_location(spec, ir.span, ir.module)
}

/// `Location.toString()` of a span of module number `module`.
pub fn span_location(spec: &Spec, s: tla_front::ast::Span, module: u32) -> String {
    format!(
        "line {}, col {} to line {}, col {} of module {}",
        s.line,
        s.col,
        s.end_line,
        s.end_col.saturating_sub(1),
        spec.module_names
            .get(module as usize)
            .map(|s| s.as_str())
            .unwrap_or("?")
    )
}

#[derive(Clone)]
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
    /// See `specproc::Processed::init_subst_loc`.
    pub init_subst_loc: Option<(tla_front::ast::Span, u32)>,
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
    split_actions_op(spec, ir, env, name, None, &Arc::new(vec![]), 0, out)
}

/// Nesting depth of operator calls `split_actions_op` expands before it gives
/// up, emulating the `StackOverflowError` that Java's `getActionsAppl`
/// swallows (`catch (Throwable e) { /*SKIP*/ }`) for a runaway recursive
/// action: the call becomes a plain action, and evaluating it later reports
/// the overflow. Java's depth depends on the JVM stack; only the outcome
/// matters (the bound also keeps the per-level work, which grows with the
/// depth, small).
const MAX_ACTION_EXPANSION_DEPTH: usize = 1000;

fn split_actions_op(
    spec: &Arc<Spec>,
    ir: &IrRef,
    env: &Env,
    name: Option<(String, Vec<Value>)>,
    opdef: Option<OpId>,
    dctx: &Arc<Vec<(String, Value)>>,
    depth: usize,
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
                dbg_ctx: dctx.clone(),
            });
        };
    match &ir.kind {
        IrKind::Or(items) => {
            for it in items {
                split_actions_op(spec, it, env, name.clone(), opdef, dctx, depth, out);
            }
            return;
        }
        IrKind::Call(id, args) => {
            let op = &spec.ops[*id];
            // Only expanded if every argument is constant-level and evaluates.
            let all_const = args.iter().all(|a| !a.uses_state() && !a.is_primed());
            // A runaway recursion: Java's StackOverflowError, skipped.
            let deep = depth >= MAX_ACTION_EXPANSION_DEPTH || crate::stack::check().is_err();
            if let (true, false, Some(body)) = (all_const, deep, &op.body) {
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
                                dbg_ctx: dctx.clone(),
                            });
                            return;
                        }
                        let own: Vec<Value> = params[params.len() - op.own_params..].to_vec();
                        // getOpContext: the parameters on top of the context.
                        let mut c2: Vec<(String, Value)> = vec![];
                        let n = params.len();
                        for (k, v) in params.iter().enumerate().rev() {
                            let pi = k as isize - (n - op.own_params) as isize;
                            let pname = if pi >= 0 {
                                op.params.get(pi as usize).cloned().unwrap_or_default()
                            } else {
                                String::new()
                            };
                            c2.push((pname, v.clone()));
                        }
                        c2.extend(dctx.iter().cloned());
                        split_actions_op(
                            spec,
                            body,
                            &e2,
                            Some((op.name.clone(), own)),
                            Some(*id),
                            &Arc::new(c2),
                            depth + 1,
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
                dbg_ctx: dctx.clone(),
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
                let k: usize = bounds.iter().map(|b| b.slots()).sum();
                let names = crate::compile::scope_names(body).unwrap_or_default();
                for e in envs {
                    // The bound identifiers on top of the context.
                    let mut c2: Vec<(String, Value)> = vec![];
                    for j in 0..k {
                        let nm = names
                            .len()
                            .checked_sub(1 + j)
                            .map(|x| names[x].clone())
                            .unwrap_or_default();
                        if let Ok(v) = lookup(&ctx, &e, j) {
                            c2.push((nm, v));
                        }
                    }
                    c2.extend(dctx.iter().cloned());
                    let c2 = Arc::new(c2);
                    split_actions_op(spec, body, &e, name.clone(), opdef, &c2, depth, out);
                }
                return;
            }
        }
        // An operator overridden by the user (an `OpValue`): `new
        // Action(this, next, con, (OpDefNode) opNode)`.
        IrKind::Builtin(b, _) if b.user_level().is_some() => {
            let u = crate::overrides::user_op(spec, *b);
            out.push(Action {
                name: Some(u.name().to_string()),
                params: vec![],
                ir: ir.clone(),
                env: env.clone(),
                loc: None,
                op: u.fallback,
                dbg_ctx: dctx.clone(),
            });
            return;
        }
        IrKind::Let(defs, body) => {
            // The action's env outlives a single state: LET slots must not cache.
            let e2 = crate::eval::push_let_nocache(env, defs);
            split_actions_op(spec, body, &e2, name, opdef, dctx, depth, out);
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

/// Compiled symmetry permutation with fixed points removed and O(1) lookup
/// when model-value `IStr` IDs fall in a compact range.
#[derive(Clone)]
pub(crate) struct FastPerm {
    /// Direct lookup table indexed by `name.0 - base` when compact.
    base: u32,
    table: Vec<Option<Value>>,
    /// Fallback list when `IStr` IDs are sparse.
    sparse: Vec<(crate::value::IStr, Value)>,
}

impl FastPerm {
    fn from_pairs(pairs: &[(Value, Value)]) -> Option<Self> {
        let mut entries: Vec<(crate::value::IStr, Value)> = Vec::new();
        for (k, r) in pairs {
            if let Value::Model(km) = k {
                // Skip identity mappings (fixed points).
                if matches!(r, Value::Model(rm) if rm.name == km.name) {
                    continue;
                }
                r.make_immortal();
                entries.push((km.name, r.clone()));
            }
        }
        if entries.is_empty() {
            return None;
        }
        let min_id = entries.iter().map(|(k, _)| k.0.tok).min().unwrap();
        let max_id = entries.iter().map(|(k, _)| k.0.tok).max().unwrap();
        let span = (max_id - min_id) as usize + 1;
        if span <= 256 {
            let mut table = vec![None; span];
            for (k, v) in entries {
                table[(k.0.tok - min_id) as usize] = Some(v);
            }
            Some(FastPerm {
                base: min_id,
                table,
                sparse: Vec::new(),
            })
        } else {
            Some(FastPerm {
                base: 0,
                table: Vec::new(),
                sparse: entries,
            })
        }
    }

    #[inline]
    fn get(&self, name: crate::value::IStr) -> Option<&Value> {
        if !self.table.is_empty() {
            let idx = name.0.tok.wrapping_sub(self.base) as usize;
            return self.table.get(idx).and_then(|o| o.as_ref());
        }
        for (k, v) in &self.sparse {
            if *k == name {
                return Some(v);
            }
        }
        None
    }
}

#[derive(Default, Clone)]
pub struct Features {
    pub alias: Option<IrRef>,
    pub view: Option<IrRef>,
    /// Symmetry permutations: each maps model values to values.
    pub perms: Vec<Vec<(Value, Value)>>,
    /// Compiled non-identity permutations built by `set_features`.
    pub(crate) fast_perms: Vec<FastPerm>,
    pub post_conditions: Vec<PostCond>,
    /// Postconditions given on the command line (`-postCondition`,
    /// `-dumpTrace`; Java: `ParameterizedSpecObj.getPostConditionSpecs`),
    /// checked before `_POSSIBLE` and the configuration's POSTCONDITIONs.
    pub cli_post_conditions: Vec<PostCond>,
    pub possible: Vec<Possible>,
    /// `-continue` (`TLCGlobals.continuation`).
    pub cont: bool,
    /// `-debugger`: TLC uses `TLCStateMutExt`, which labels initial states
    /// with the initial predicate's name and location.
    pub debugger: bool,
    /// Label of initial states under `-debugger`.
    pub init_label: Option<String>,
    /// `RecordValue(Action)` of the initial predicate (the action of initial
    /// states under `-debugger`), built when first needed (its strings take
    /// their `UniqueString` tokens then, as in Java).
    pub init_action: Option<Arc<dyn Fn() -> Value + Send + Sync>>,
    /// `-view`: states are printed through the VIEW.
    pub use_view: bool,
}

static FEATURES: std::sync::RwLock<Option<Arc<Features>>> = std::sync::RwLock::new(None);
/// Bumped by `set_features`; lets `features()` serve a per-thread cache.
static FEATURES_GEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
/// Hot-path flags derived from the features: plain state fingerprints (no
/// symmetry/VIEW) and the presence of `_POSSIBLE` predicates.
static PLAIN_FP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
static HAS_POSSIBLE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// State fingerprints are plain (no symmetry reduction, no VIEW): equal
/// fingerprints mean equal states.
#[inline]
pub(crate) fn plain_fp() -> bool {
    PLAIN_FP.load(std::sync::atomic::Ordering::Relaxed)
}

#[inline]
pub(crate) fn has_possible() -> bool {
    HAS_POSSIBLE.load(std::sync::atomic::Ordering::Relaxed)
}

thread_local! {
    static FEATURES_CACHE: std::cell::RefCell<(u64, Arc<Features>)> = std::cell::RefCell::new((0, Arc::default()));
}

pub fn set_features(mut f: Features) {
    use std::sync::atomic::Ordering::SeqCst;
    f.fast_perms = f
        .perms
        .iter()
        .filter_map(|p| FastPerm::from_pairs(p))
        .collect();
    PLAIN_FP.store(f.fast_perms.is_empty() && f.view.is_none(), SeqCst);
    HAS_POSSIBLE.store(!f.possible.is_empty(), SeqCst);
    *FEATURES.write().unwrap_or_else(|e| e.into_inner()) = Some(Arc::new(f));
    FEATURES_GEN.fetch_add(1, SeqCst);
}

fn with_features<R>(f: impl FnOnce(&Features) -> R) -> R {
    let g = FEATURES_GEN.load(std::sync::atomic::Ordering::Acquire);
    FEATURES_CACHE.with(|c| {
        let mut c = c.borrow_mut();
        if c.0 != g {
            let cur = FEATURES
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .clone()
                .unwrap_or_default();
            *c = (g, cur);
        }
        f(&c.1)
    })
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

type PossibleCounts = Vec<(String, i64)>;

/// `_POSSIBLE` witness counts in first-seen order, per worker: the value of
/// each worker's `TLCGet("s:_possible")` register.
static POSSIBLE_COUNTS: std::sync::Mutex<Vec<PossibleCounts>> = std::sync::Mutex::new(Vec::new());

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
        // TLCSet("s:_possible", Op(TLCGetOrDefault("s:_possible", <<>>), b)):
        // a worker updates its own register; another thread reads worker
        // 0's and writes every worker's.
        let w = crate::modules::worker_id();
        let mut all = POSSIBLE_COUNTS.lock().unwrap_or_else(|e| e.into_inner());
        let i = w.unwrap_or(0);
        if all.len() <= i {
            all.resize(i + 1, Vec::new());
        }
        let mut c = all[i].clone();
        match c.iter_mut().find(|(n, _)| *n == p.name) {
            Some(e) => {
                if b {
                    e.1 += 1;
                }
            }
            None => c.push((p.name.clone(), if b { 1 } else { 0 })),
        }
        match w {
            Some(i) => all[i] = c.clone(),
            None => {
                let n = all.len().max(crate::modules::num_workers());
                all.clear();
                all.resize(n, c.clone());
            }
        }
        drop(all);
        crate::modules::set_named_register("s:_possible", counts_value(&c));
    }
    Ok(())
}

/// `_Counts`: the witness counts summed over the workers.
fn possible_counts() -> PossibleCounts {
    let all = POSSIBLE_COUNTS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    let mut out: PossibleCounts = vec![];
    for c in all {
        for (n, k) in c {
            match out.iter_mut().find(|(m, _)| *m == n) {
                Some(e) => e.1 += k,
                None => out.push((n, k)),
            }
        }
    }
    out
}

/// Counts as a TLA+ function.
fn counts_value(c: &PossibleCounts) -> Value {
    let dom: Vec<Value> = c.iter().map(|(n, _)| Value::str(n)).collect();
    let vals: Vec<Value> = c.iter().map(|(_, k)| Value::Int(*k as i32)).collect();
    if dom.is_empty() {
        return Value::tuple(vec![]);
    }
    make_fcn(dom, vals).unwrap_or_else(|_| Value::tuple(vec![]))
}

/// The `_Counts` function as a TLA+ value.
fn possible_counts_value() -> Value {
    counts_value(&possible_counts())
}

/// `Tool.checkPostCondition`: POSTCONDITIONs, then `_POSSIBLE` checks.
/// Returns the error code if one fails.
/// `Spec.getPostConditionSpecs` throws (`TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT`)
/// if a configured POSTCONDITION names a definition that
/// `processConstantDefns` turned into a value: its name.
pub fn constant_post_condition(spec: &Spec) -> Option<String> {
    features()
        .post_conditions
        .iter()
        .find_map(|pc| match &pc.ir.kind {
            IrKind::Call(id, a)
                if a.is_empty()
                    && spec.ops[*id]
                        .startup_value
                        .load(std::sync::atomic::Ordering::Relaxed) =>
            {
                Some(pc.name.clone())
            }
            _ => None,
        })
}

/// The report of [`constant_post_condition`] where TLC's main thread
/// checks the postconditions: `MP.printError(EC.GENERAL, e)` of the
/// `TLCRuntimeException`.
pub fn report_constant_post_condition(name: &str) -> i32 {
    let msg = mp::get_message(
        mp::NONE,
        ec::TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT,
        &["post condition".to_string(), name.to_string()],
    );
    mp::print_error_throwable(ec::GENERAL, "java.lang.RuntimeException", Some(&msg));
    ec::GENERAL
}

/// `Tool.checkPostCondition`; `Some(TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT)`
/// (nothing printed, nothing evaluated) for [`constant_post_condition`].
pub fn check_post_conditions(spec: &Arc<Spec>) -> Option<i32> {
    if constant_post_condition(spec).is_some() {
        return Some(ec::TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT);
    }
    let f = features();
    // SpecProcessor.getPostConditionSpecs: the command line's postconditions,
    // then the _POSSIBLE predicates, then the configuration's POSTCONDITIONs.
    if let Some(code) = check_post_condition_list(spec, &f.cli_post_conditions) {
        return Some(code);
    }
    for p in &f.possible {
        // _CheckName(name): (name \notin DOMAIN counts \/ counts[name] = 0) => (PrintT(counts) /\ FALSE)
        let counts = possible_counts();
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
    check_post_condition_list(spec, &f.post_conditions)
}

fn check_post_condition_list(spec: &Arc<Spec>, pcs: &[PostCond]) -> Option<i32> {
    // EvalControl.Const: TLCGet("level") is 0 in a POSTCONDITION.
    use std::sync::atomic::Ordering::Relaxed;
    let saved = runtime().level.swap(0, Relaxed);
    let r = check_post_condition_list0(spec, pcs);
    runtime().level.store(saved, Relaxed);
    r
}

fn check_post_condition_list0(spec: &Arc<Spec>, pcs: &[PostCond]) -> Option<i32> {
    for pc in pcs {
        let ctx = Ctx::new(spec, StateView::None, StateView::None);
        // Tool.eval(post, Context.Empty): DebugTool's constant mode.
        crate::debug::set_mode(crate::debug::Mode::Const);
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
    get_trace(spec, init, actions, fp64, fps)
        .map(|v| v.into_iter().map(|r| (r.vals, r.label)).collect())
}

/// A state reconstructed from its fingerprint (`TLCStateInfo` of a new
/// `TLCState` object: `id` is its identity for the random generator).
pub(crate) struct ReState {
    pub vals: Vec<Value>,
    pub label: String,
    /// The index of the action that generated it (None: an initial state).
    pub ai: Option<usize>,
    pub id: u64,
}

impl ReState {
    fn cur(&self, fp: u64) -> crate::modules::CurState {
        crate::modules::CurState { fp, id: self.id }
    }
}

/// [`reconstruct_path`] with the index of the action of each state (None
/// for the initial state).
fn reconstruct_path_actions(
    spec: &Arc<Spec>,
    init: &IrRef,
    actions: &[Action],
    fp64: &Fp64,
    fps: &[u64],
) -> VResult<Vec<(Vec<Value>, String, Option<usize>)>> {
    get_trace(spec, init, actions, fp64, fps)
        .map(|v| v.into_iter().map(|r| (r.vals, r.label, r.ai)).collect())
}

/// `TLCTrace.getTrace(fps)`: the states with the fingerprints `fps`
/// regenerated with a fresh random generator (`RandomEnumerableValues.reset`,
/// the thread's own restored afterwards): the initial state by
/// `Tool.getState(fp)` (in the thread's current state, which seeds the
/// generator if set), each successor by `Tool.getState(fp, prev)` (which
/// makes `prev` the current state, left so afterwards).
pub(crate) fn get_trace(
    spec: &Arc<Spec>,
    init: &IrRef,
    actions: &[Action],
    fp64: &Fp64,
    fps: &[u64],
) -> VResult<Vec<ReState>> {
    // `TLCGet("level")` is the level of the state being explored (Java keeps
    // it in `TLCStateMut`): 0 while evaluating the initial predicate, the
    // predecessor's level while generating successors, and the state's own
    // level while fingerprinting it (a VIEW may refer to it).
    use std::sync::atomic::Ordering::Relaxed;
    let saved_level = runtime().level.load(Relaxed);
    let snap = crate::modules::reset_random_snapshot();
    let r = crate::debug::without(|| get_trace0(spec, init, actions, fp64, fps));
    crate::modules::restore_random_snapshot(snap);
    runtime().level.store(saved_level, Relaxed);
    r
}

fn get_trace0(
    spec: &Arc<Spec>,
    init: &IrRef,
    actions: &[Action],
    fp64: &Fp64,
    fps: &[u64],
) -> VResult<Vec<ReState>> {
    let mut out: Vec<ReState> = vec![];
    if fps.is_empty() {
        return Ok(out);
    }
    let first = get_state_init(spec, init, fp64, fps[0])?.ok_or_else(|| {
        EvalError::new("Failed to recover the initial state from its fingerprint.")
    })?;
    out.push(ReState {
        vals: first,
        label: init_label(),
        ai: None,
        id: crate::modules::fresh_state_id(),
    });
    for k in 1..fps.len() {
        let prev = out.last().unwrap();
        let found = get_state_next_fp(
            spec,
            actions,
            fp64,
            &prev.vals,
            prev.cur(fps[k - 1]),
            k,
            fps[k],
        )?;
        // ConcurrentTLCTrace/TLCTrace.getTrace: no successor of the previous
        // state has the fingerprint (e.g. per-worker nondeterminism, as in
        // Github866): TLC_FAILED_TO_RECOVER_INIT, TLC_BUG "2 <fp>" and
        // System.exit(1).
        let Some((vals, ai)) = found else {
            fail_recover(spec, &format!("2 {}", fps[k] as i64), None)
        };
        out.push(ReState {
            vals,
            label: actions[ai].location(spec),
            ai: Some(ai),
            id: crate::modules::fresh_state_id(),
        });
    }
    Ok(out)
}

/// `Tool.getState(fp)`: the first initial state with fingerprint `fp` (all
/// initial states are generated; the current state is left as it is).
pub(crate) fn get_state_init(
    spec: &Arc<Spec>,
    init: &IrRef,
    fp64: &Fp64,
    fp: u64,
) -> VResult<Option<Vec<Value>>> {
    use std::sync::atomic::Ordering::Relaxed;
    let mut cands = vec![];
    let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
        if let Some(s) = complete(st) {
            cands.push(s);
        }
        Ok(true)
    };
    let saved_level = runtime().level.load(Relaxed);
    runtime().level.store(0, Relaxed);
    let r = recon_init_states(spec, init, &mut sink);
    runtime().level.store(1, Relaxed);
    let r = r.and_then(|()| {
        for s in cands {
            if state_fingerprint(spec, fp64, &s)? == fp {
                return Ok(Some(s));
            }
        }
        Ok(None)
    });
    runtime().level.store(saved_level, Relaxed);
    r
}

/// `Tool.getState(fp, s)`: the successor of `prev` (the `level`-th state of
/// its behavior, the current state `cur` while its successors are
/// generated) with fingerprint `fp`, and the index of the first action
/// generating it (all its successors are generated).
pub(crate) fn get_state_next_fp(
    spec: &Arc<Spec>,
    actions: &[Action],
    fp64: &Fp64,
    prev: &[Value],
    cur: crate::modules::CurState,
    level: usize,
    fp: u64,
) -> VResult<Option<(Vec<Value>, usize)>> {
    use std::sync::atomic::Ordering::Relaxed;
    let saved_level = runtime().level.load(Relaxed);
    crate::modules::set_current_state(Some(cur));
    let r = (|| {
        for ai in 0..actions.len() {
            let mut cands = vec![];
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                if let Some(s) = complete(st) {
                    cands.push(s);
                }
                Ok(true)
            };
            runtime().level.store(level as i64, Relaxed);
            recon_next_states(spec, actions, ai, prev, &mut sink)?;
            runtime().level.store(level as i64 + 1, Relaxed);
            for s in cands {
                if state_fingerprint(spec, fp64, &s)? == fp {
                    return Ok(Some((s, ai)));
                }
            }
        }
        Ok(None)
    })();
    runtime().level.store(saved_level, Relaxed);
    r
}

/// `Tool.getInitStates` while a trace is reconstructed (`Tool.getState(fp)`):
/// with coverage, counted like during the search.
pub(crate) fn recon_init_states(
    spec: &Arc<Spec>,
    init: &IrRef,
    sink: &mut dyn FnMut(&[Option<Value>]) -> VResult<bool>,
) -> VResult<()> {
    if crate::coverage::on() {
        let preds = cov_init_preds(init);
        return crate::enumerate::init_states_cov(spec, &preds, sink);
    }
    init_states(spec, init, sink)
}

/// `Tool.getNextStates(action, s)` while a trace is reconstructed: with
/// coverage, the action's cost model counts the generated states
/// (`action.cm.incInvocations(nss.size())`). `ai` indexes the model's actions.
pub(crate) fn recon_next_states(
    spec: &Arc<Spec>,
    actions: &[Action],
    ai: usize,
    prev: &[Value],
    sink: &mut dyn FnMut(&[Option<Value>]) -> VResult<bool>,
) -> VResult<()> {
    let a = &actions[ai];
    if !crate::coverage::on() {
        return next_states(spec, &a.ir, &a.env, prev, sink);
    }
    let root = crate::coverage::with_model(|m| m.actions.get(ai).copied())
        .flatten()
        .unwrap_or(crate::coverage::NONE);
    let mut n = 0u64;
    let mut counting = |st: &[Option<Value>]| -> VResult<bool> {
        if st.iter().all(|v| v.is_some()) {
            n += 1;
        }
        sink(st)
    };
    crate::coverage::clear_values();
    let r = crate::coverage::with_cur(root, || {
        next_states(spec, &a.ir, &a.env, prev, &mut counting)
    });
    crate::coverage::inc_by(root, n);
    r
}

/// What `TLCExt!Trace` needs to rebuild the behavior up to the current state.
struct TraceCtx {
    spec: Arc<Spec>,
    init: IrRef,
    actions: Vec<Action>,
    fp: Fp64,
    /// (parent index, fingerprint) per trace record (mirror of `Checker.trace`).
    recs: Vec<(u64, u64)>,
    /// With several workers: the shared trace and fingerprint set (`recs`
    /// is then unused).
    shared: Option<Arc<Shared>>,
    /// Trace record of the state being checked, and whether that record is
    /// the state itself (true) or its predecessor (false).
    cur: Option<(u64, bool)>,
    pick: Arc<PickSet>,
}

impl TraceCtx {
    /// (parent index, fingerprint) of trace record `i`.
    fn rec(&self, i: u64) -> (u64, u64) {
        match &self.shared {
            Some(sh) => {
                let r = sh.trace_rec(i);
                (r.parent, r.fp)
            }
            None => self.recs[i as usize],
        }
    }

    /// Is `fp` in the fingerprint set?
    fn seen(&self, fp: u64) -> bool {
        self.pick.contains(fp)
            || match &self.shared {
                Some(sh) => sh.seen.contains(fp),
                None => self.recs.iter().any(|r| r.1 == fp),
            }
    }
}

thread_local! {
    static TRACE_CTX: std::cell::RefCell<Option<TraceCtx>> = const { std::cell::RefCell::new(None) };
    /// Explicit behavior for `Trace` (ALIAS evaluation on a printed trace).
    static TRACE_OVERRIDE: std::cell::RefCell<Option<Vec<VArc<Vec<Value>>>>> = const { std::cell::RefCell::new(None) };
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
            if t.shared.is_none() {
                t.recs.push((parent, fp));
            }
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
        let seen = fp1.map(|f| t.seen(f));
        // s0.getLevel(): the length of s0's trace-record chain.
        let mut level = 0;
        if let Some((mut i, _)) = t.cur {
            loop {
                level += 1;
                let parent = t.rec(i).0;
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

/// Fingerprints of states that `TLCExt!PickSuccessor` marked explored
/// (`theFPSet.put`); shared by all workers of a run like Java's fingerprint set.
#[derive(Default)]
pub(crate) struct PickSet {
    /// Fast check: is `set` non-empty?
    any: std::sync::atomic::AtomicBool,
    set: std::sync::Mutex<std::collections::HashSet<u64>>,
}

impl PickSet {
    #[inline]
    fn contains(&self, fp: u64) -> bool {
        self.any.load(std::sync::atomic::Ordering::Relaxed)
            && self
                .set
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .contains(&fp)
    }
    fn insert(&self, fp: u64) {
        self.set
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(fp);
        self.any.store(true, std::sync::atomic::Ordering::Relaxed);
    }
}

/// `PickSuccessor`'s "explored" answer: put `s1` into the fingerprint set
/// (false if not model checking).
pub fn pick_mark_explored(s1: &[Value]) -> VResult<bool> {
    let Some((fp, pick)) = TRACE_CTX.with(|t| {
        let t = t.borrow();
        let t = t.as_ref()?;
        Some((state_fingerprint(&t.spec, &t.fp, s1), t.pick.clone()))
    }) else {
        return Ok(false);
    };
    pick.insert(fp?);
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

/// The debugger's trace of the state being explored (`getTraceInfo`): the
/// states from an initial state to it, with their `TLCStateInfo.info` and
/// the location of the action that produced them.
pub fn debug_trace(_s: &Arc<crate::debug::Snap>) -> Option<Vec<crate::debug::frame::TraceState>> {
    use crate::debug::frame::{Node, TraceState};
    TRACE_CTX.with(|t| {
        let t = t.borrow();
        let t = t.as_ref()?;
        let (idx, _) = t.cur?;
        let mut fps = vec![];
        let mut cur = idx;
        loop {
            let (parent, fp) = t.rec(cur);
            fps.push(fp);
            if parent == u64::MAX {
                break;
            }
            cur = parent;
        }
        fps.reverse();
        let states = reconstruct_path_actions(&t.spec, &t.init, &t.actions, &t.fp, &fps).ok()?;
        let init_node = crate::debug::instance()
            .and_then(|d| d.spec_info())
            .and_then(|i| i.init_action)
            .unwrap_or_else(|| Node::at("", Default::default()));
        Some(
            states
                .into_iter()
                .enumerate()
                .map(|(i, (vals, info, a))| TraceState {
                    vals: vals.into_iter().map(Some).collect(),
                    level: i as i64 + 1,
                    info,
                    node: match a {
                        Some(ai) => action_node(&t.spec, &t.actions[ai]),
                        None => init_node.clone(),
                    },
                    ctx: match a {
                        Some(ai) => action_info(&t.spec, &t.actions[ai]).ctx.clone(),
                        None => vec![],
                    },
                })
                .collect(),
        )
    })
}

/// The location of an action's predicate (`Action.pred`) for the debugger.
pub fn action_node(spec: &Spec, a: &Action) -> crate::debug::frame::Node {
    match a.loc {
        Some((sp, m)) => crate::debug::frame::Node::at(
            spec.module_names
                .get(m as usize)
                .map(|s| s.as_str())
                .unwrap_or(""),
            sp,
        ),
        None => crate::debug::frame::Node::of(spec, &a.ir),
    }
}

/// The debugger's `TLCStateMutExt.getAction()` of a state produced by `a`.
pub fn action_info(spec: &Spec, a: &Action) -> Arc<crate::debug::frame::ActInfo> {
    thread_local! {
        static CACHE: std::cell::RefCell<Vec<(usize, usize, Arc<crate::debug::frame::ActInfo>)>> =
            const { std::cell::RefCell::new(Vec::new()) };
    }
    let env_key = a.env.raw_ptr();
    let key = (
        Arc::as_ptr(&a.ir) as usize ^ env_key.rotate_left(17),
        spec as *const Spec as usize ^ Arc::as_ptr(&a.dbg_ctx) as usize,
    );
    if let Some(i) = CACHE.with(|c| {
        c.borrow()
            .iter()
            .find(|(k, s, _)| *k == key.0 && *s == key.1)
            .map(|x| x.2.clone())
    }) {
        return i;
    }
    let i = Arc::new(crate::debug::frame::ActInfo {
        label: a.location(spec),
        node: action_node(spec, a),
        env: Some(a.env.clone()),
        ctx: a
            .dbg_ctx
            .iter()
            .map(|(n, v)| crate::debug::frame::CtxEntry {
                name: n.clone(),
                val: crate::debug::frame::CtxVal::Val(v.clone()),
            })
            .collect(),
    });
    CACHE.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() > 4096 {
            c.clear();
        }
        c.push((key.0, key.1, i.clone()));
    });
    i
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
            let (parent, fp) = t.rec(cur);
            fps.push(fp);
            if parent == u64::MAX {
                break;
            }
            cur = parent;
        }
        fps.reverse();
        let whole = is_self && s0.is_empty();
        if is_self && !whole {
            // getTraceInfo(s0): the states before s0 (s0 itself is not
            // regenerated); an initial s0 is the whole trace.
            if fps.len() == 1 {
                return Ok(None);
            }
            fps.pop();
        }
        let states = reconstruct_path(&t.spec, &t.init, &t.actions, &t.fp, &fps)?;
        let mut out: Vec<Value> = states
            .iter()
            .map(|(s, _)| state_record(&t.spec, s))
            .collect();
        if !whole {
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

/// `Tool.checkPostConditionWithCounterExample`: the postconditions with
/// `TLCExt!CounterExample` bound to `ce`.
pub fn check_post_conditions_ce(spec: &Arc<Spec>, ce: Value) -> Option<i32> {
    crate::ce::with_counter_example(ce, || check_post_conditions(spec))
}

/// Are there postconditions (`Tool.getPostConditionSpecs()` non-empty)? If
/// not, the counterexample of a violation is not built.
pub fn has_post_conditions() -> bool {
    let f = features();
    !f.post_conditions.is_empty() || !f.cli_post_conditions.is_empty() || !f.possible.is_empty()
}

/// The states of a counterexample with their ALIAS (`Tool.evalAlias` on each
/// step, the last state on itself) as `CounterExample` trace steps.
/// `curs`: the identities of the state objects (`Tool.evalAlias` makes each
/// the current state, which seeds the random generator).
pub fn ce_steps(
    spec: &Arc<Spec>,
    actions: &[Action],
    states: &[(VArc<Vec<Value>>, String)],
    curs: Option<&[crate::modules::CurState]>,
) -> Vec<crate::ce::Step> {
    let n = states.len();
    let alias = features().alias.is_some();
    (0..n)
        .map(|k| {
            let cur = &states[k].0;
            let succ = if k + 1 < n { &states[k + 1].0 } else { cur };
            if let (true, Some(c)) = (alias, curs) {
                crate::modules::set_current_state(Some(c[k]));
            }
            let prefix: Vec<VArc<Vec<Value>>> = states[..=k].iter().map(|x| x.0.clone()).collect();
            let shown = eval_alias_trace(spec, cur, succ, k + 1, &prefix);
            crate::ce::Step {
                num: k + 1,
                state: crate::ce::shown_record(spec, &shown),
                action: if k == 0 {
                    crate::ce::unknown_action()
                } else {
                    crate::ce::label_action(spec, actions, &states[k].1)
                },
            }
        })
        .collect()
}

/// Copy-on-write `Value.permute(IMVPerm)`: returns `Ok(None)` when `v` is
/// unchanged under `perm`, avoiding allocations for unaffected subvalues.
fn permute_fast(v: &Value, perm: &FastPerm) -> VResult<Option<Value>> {
    match v {
        Value::Model(m) => Ok(perm.get(m.name).cloned()),
        Value::Set(elems) => {
            let mut out: Option<Vec<Value>> = None;
            for (i, e) in elems.iter().enumerate() {
                if let Some(p) = permute_fast(e, perm)? {
                    let vec = out.get_or_insert_with(|| {
                        let mut v = Vec::with_capacity(elems.len());
                        v.extend_from_slice(&elems[..i]);
                        v
                    });
                    vec.push(p);
                } else if let Some(vec) = out.as_mut() {
                    vec.push(e.clone());
                }
            }
            match out {
                None => Ok(None),
                Some(vec) => Ok(Some(Value::set_from(vec)?)),
            }
        }
        Value::Lazy(_) => {
            // SubsetValue & co.: convertAndCache().permute(perm).
            let elems = v.convert_and_cache()?;
            let mut out: Option<Vec<Value>> = None;
            for (i, e) in elems.iter().enumerate() {
                if let Some(p) = permute_fast(e, perm)? {
                    let vec = out.get_or_insert_with(|| {
                        let mut v = Vec::with_capacity(elems.len());
                        v.extend_from_slice(&elems[..i]);
                        v
                    });
                    vec.push(p);
                } else if let Some(vec) = out.as_mut() {
                    vec.push(e.clone());
                }
            }
            match out {
                None => Ok(None),
                Some(vec) => Ok(Some(Value::set_from(vec)?)),
            }
        }
        Value::Tuple(t) => {
            let mut out: Option<Vec<Value>> = None;
            for (i, e) in t.iter().enumerate() {
                if let Some(p) = permute_fast(e, perm)? {
                    let vec = out.get_or_insert_with(|| {
                        let mut v = Vec::with_capacity(t.len());
                        v.extend_from_slice(&t[..i]);
                        v
                    });
                    vec.push(p);
                } else if let Some(vec) = out.as_mut() {
                    vec.push(e.clone());
                }
            }
            Ok(out.map(Value::tuple))
        }
        Value::Record(r) => {
            let mut vals: Option<Vec<Value>> = None;
            for (i, x) in r.values.iter().enumerate() {
                if let Some(p) = permute_fast(x, perm)? {
                    let vec = vals.get_or_insert_with(|| {
                        let mut v = Vec::with_capacity(r.values.len());
                        v.extend_from_slice(&r.values[..i]);
                        v
                    });
                    vec.push(p);
                } else if let Some(vec) = vals.as_mut() {
                    vec.push(x.clone());
                }
            }
            Ok(vals.map(|values| {
                Value::Record(VArc::new(crate::value::Record {
                    names: r.names.clone(),
                    order: r.order.clone(),
                    fcn: r.fcn,
                    values,
                }))
            }))
        }
        Value::Fcn(f) => {
            let mut vals: Option<Vec<Value>> = None;
            for (i, x) in f.values.iter().enumerate() {
                if let Some(p) = permute_fast(x, perm)? {
                    let vec = vals.get_or_insert_with(|| {
                        let mut v = Vec::with_capacity(f.values.len());
                        v.extend_from_slice(&f.values[..i]);
                        v
                    });
                    vec.push(p);
                } else if let Some(vec) = vals.as_mut() {
                    vec.push(x.clone());
                }
            }
            match &f.domain {
                FcnDomain::Interval(lo, _) => Ok(vals.map(|v| make_interval_fcn(*lo, v))),
                FcnDomain::Values(d) => {
                    let mut dom: Option<Vec<Value>> = None;
                    for (i, x) in d.iter().enumerate() {
                        if let Some(p) = permute_fast(x, perm)? {
                            let vec = dom.get_or_insert_with(|| {
                                let mut v = Vec::with_capacity(d.len());
                                v.extend_from_slice(&d[..i]);
                                v
                            });
                            vec.push(p);
                        } else if let Some(vec) = dom.as_mut() {
                            vec.push(x.clone());
                        }
                    }
                    match (dom, vals) {
                        (None, None) => Ok(None),
                        (None, Some(values)) => {
                            Ok(Some(Value::Fcn(VArc::new(crate::value::Fcn {
                                domain: f.domain.clone(),
                                values,
                            }))))
                        }
                        (Some(d), Some(v)) => Ok(Some(make_fcn(d, v)?)),
                        (Some(d), None) => Ok(Some(make_fcn(d, f.values.clone())?)),
                    }
                }
            }
        }
        Value::FcnLambda(_) => {
            let exp = v.to_explicit_fcn()?;
            Ok(Some(permute_fast(&exp, perm)?.unwrap_or(exp)))
        }
        _ => Ok(None),
    }
}

/// `Value.permute(IMVPerm)`.
pub fn permute(v: &Value, perm: &[(Value, Value)]) -> VResult<Value> {
    match FastPerm::from_pairs(perm) {
        None => Ok(v.clone()),
        Some(fp) => Ok(permute_fast(v, &fp)?.unwrap_or_else(|| v.clone())),
    }
}

/// Fast path for comparing `permute(x, perm)` against `cur` when both are
/// `Value::Fcn` sharing the same sorted domain `d` (`n <= 32`) that `perm` maps
/// bijectively onto itself. Rejects `Ordering::Greater` with zero allocations;
/// otherwise returns `Some((cmp, permuted_fcn))` sharing `d` without sorting.
fn try_permute_cmp_bijective_fcn(
    x: &Value,
    cur: &Value,
    perm: &FastPerm,
) -> VResult<Option<(std::cmp::Ordering, Option<Value>)>> {
    let (Value::Fcn(f), Value::Fcn(g)) = (x, cur) else {
        return Ok(None);
    };
    let (FcnDomain::Values(fd), FcnDomain::Values(gd)) = (&f.domain, &g.domain) else {
        return Ok(None);
    };
    let n = fd.len();
    if n == 0 || n > 32 || !VArc::ptr_eq(fd, gd) {
        return Ok(None);
    }
    // Check whether `perm` is a bijection on `fd` and compute `src[k] = i` where
    // `perm(fd[i]) == fd[k]`.
    let mut src = [u8::MAX; 32];
    for i in 0..n {
        let Value::Model(dm) = &fd[i] else {
            return Ok(None);
        };
        match perm.get(dm.name) {
            None => {
                if src[i] != u8::MAX {
                    return Ok(None);
                }
                src[i] = i as u8;
            }
            Some(Value::Model(pm)) => {
                let mut found = None;
                for j in 0..n {
                    if matches!(&fd[j], Value::Model(m) if m.name == pm.name) {
                        found = Some(j);
                        break;
                    }
                }
                let Some(j) = found else {
                    return Ok(None);
                };
                if src[j] != u8::MAX {
                    return Ok(None);
                }
                src[j] = i as u8;
            }
            Some(_) => return Ok(None),
        }
    }
    // Pass 1: compare permuted values against `g.values` in sorted domain order,
    // rejecting on the first `Greater` with zero heap allocations.
    let mut cmp = std::cmp::Ordering::Equal;
    for k in 0..n {
        let si = src[k] as usize;
        let pv = permute_fast(&f.values[si], perm)?;
        let p_ref = pv.as_ref().unwrap_or(&f.values[si]);
        cmp = p_ref.cmp_tlc(&g.values[k])?;
        if cmp == std::cmp::Ordering::Greater {
            return Ok(Some((std::cmp::Ordering::Greater, None)));
        }
        if cmp == std::cmp::Ordering::Less {
            break;
        }
    }
    // Pass 2: only reached on `Equal` or `Less` — build the permuted Fcn sharing `f.domain`.
    let mut values = Vec::with_capacity(n);
    for k in 0..n {
        let si = src[k] as usize;
        values.push(permute_fast(&f.values[si], perm)?.unwrap_or_else(|| f.values[si].clone()));
    }
    Ok(Some((
        cmp,
        Some(Value::Fcn(VArc::new(crate::value::Fcn {
            domain: f.domain.clone(),
            values,
        }))),
    )))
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
    // Compute symmetry-reduced minimum state (and clone `view` IR if present)
    // while borrowing `&Features` directly from TLS without cloning `Arc<Features>`.
    let (min, view) = with_features(|f| -> VResult<(Option<Vec<Value>>, Option<IrRef>)> {
        if f.fast_perms.is_empty() {
            return Ok((None, f.view.clone()));
        }
        let mut min: Option<Vec<Value>> = None;
        let mut cand: Vec<Value> = Vec::with_capacity(s.len());
        'next: for perm in &f.fast_perms {
            cand.clear();
            let mut cmp = std::cmp::Ordering::Equal;
            for (j, x) in s.iter().enumerate() {
                if cmp == std::cmp::Ordering::Equal {
                    let cur = min.as_ref().map(|m| &m[j]).unwrap_or(x);
                    if let Some((c, p_opt)) = try_permute_cmp_bijective_fcn(x, cur, perm)? {
                        cmp = c;
                        if cmp == std::cmp::Ordering::Greater {
                            continue 'next;
                        }
                        cand.push(p_opt.unwrap_or_else(|| x.clone()));
                        continue;
                    }
                }
                let p_opt = permute_fast(x, perm)?;
                if cmp == std::cmp::Ordering::Equal {
                    match (&p_opt, &min) {
                        (None, None) => {
                            // `x` is unchanged and current min is `s`: equal without comparing.
                        }
                        _ => {
                            let p_ref = p_opt.as_ref().unwrap_or(x);
                            let cur = min.as_ref().map(|m| &m[j]).unwrap_or(x);
                            cmp = p_ref.cmp_tlc(cur)?;
                            if cmp == std::cmp::Ordering::Greater {
                                continue 'next;
                            }
                        }
                    }
                }
                cand.push(p_opt.unwrap_or_else(|| x.clone()));
            }
            if cmp == std::cmp::Ordering::Less {
                match &mut min {
                    Some(m) => std::mem::swap(m, &mut cand),
                    None => {
                        let mut m = Vec::with_capacity(s.len());
                        std::mem::swap(&mut m, &mut cand);
                        min = Some(m);
                    }
                }
            }
        }
        Ok((min, f.view.clone()))
    })?;
    let vals: &[Value] = min.as_deref().unwrap_or(s);
    let mut fp = fp64.new_fp();
    match &view {
        None => {
            for v in vals {
                fp = v.fingerprint(fp64, fp)?;
            }
        }
        Some(view) => {
            let ctx = Ctx::new(spec, StateView::Full(vals), StateView::None);
            // Tool.eval(view, Context.Empty, state): DebugTool's state mode.
            crate::debug::set_mode(crate::debug::Mode::State);
            let v = eval(&ctx, view, &Env::empty())?;
            fp = v.fingerprint(fp64, fp)?;
        }
    }
    Ok(fp)
}

/// A state as printed in an error trace (`TLCStateInfo` after `evalAlias`).
#[derive(Clone)]
pub struct Shown {
    pub state: VArc<Vec<Value>>,
    /// The ALIAS record (field order as constructed), if the ALIAS evaluated
    /// to a record (or failed: then the state's variables plus
    /// `_ALIASEvalError`).
    pub alias: Option<Vec<(String, Value)>>,
}

impl Shown {
    pub fn plain(state: VArc<Vec<Value>>) -> Self {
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
pub fn eval_alias(spec: &Arc<Spec>, cur: &VArc<Vec<Value>>, succ: &[Value], level: usize) -> Shown {
    eval_alias_inner(spec, cur, Some(succ), level, None, false)
}

/// `TLCState.toString()` of `TLCState.evalStateLevelAlias()`: the state
/// through the ALIAS evaluated without a successor (`TLCState.Empty`).
pub fn state_level_alias_string(spec: &Arc<Spec>, s: &[Value], level: usize) -> String {
    if features().alias.is_none() {
        return state_to_string(spec, s);
    }
    let cur = VArc::new(s.to_vec());
    let shown = eval_alias_inner(spec, &cur, None, level, None, false);
    shown_to_string(spec, &shown, None)
}

/// `evalAlias` with `TLCExt!Trace` bound to the given behavior prefix.
pub fn eval_alias_trace(
    spec: &Arc<Spec>,
    cur: &VArc<Vec<Value>>,
    succ: &[Value],
    level: usize,
    trace: &[VArc<Vec<Value>>],
) -> Shown {
    eval_alias_inner(spec, cur, Some(succ), level, Some(trace), true)
}

/// [`eval_alias_trace`] where Java calls `Tool.evalAlias(TLCState,
/// TLCState)` (an initial state's violation), which does not look up
/// TLCExt.
pub fn eval_alias_initial(spec: &Arc<Spec>, s: &VArc<Vec<Value>>) -> Shown {
    eval_alias_inner(spec, s, Some(s), 1, Some(std::slice::from_ref(s)), false)
}

fn eval_alias_inner(
    spec: &Arc<Spec>,
    cur: &VArc<Vec<Value>>,
    succ: Option<&[Value]>,
    level: usize,
    trace: Option<&[VArc<Vec<Value>>]>,
    tlcext_lookup: bool,
) -> Shown {
    let f = features();
    let alias = match &f.alias {
        None => return Shown::plain(cur.clone()),
        Some(a) => a.clone(),
    };
    use std::sync::atomic::Ordering::Relaxed;
    let saved = runtime().level.load(Relaxed);
    runtime().level.store(level as i64, Relaxed);
    let ctx = Ctx::new(
        spec,
        StateView::Full(cur),
        succ.map(StateView::Full).unwrap_or(StateView::None),
    );
    TRACE_OVERRIDE.with(|t| *t.borrow_mut() = trace.map(|t| t.to_vec()));
    if tlcext_lookup {
        // `UniqueString.of("TLCExt")` (and "Trace", if TLCExt is loaded).
        crate::value::intern("TLCExt");
        if spec.module_names.iter().any(|m| m == "TLCExt") {
            crate::value::intern("Trace");
        }
    }
    // Tool.evalAlias(current, successor, prefix): TLCExt!Trace is bound to
    // a LazySupplierValue in the alias' context (if TLCExt is loaded).
    let root = match trace {
        Some(_) if crate::debug::attached() && spec.module_names.iter().any(|m| m == "TLCExt") => {
            crate::debug::expr::def_location("TLCExt", "Trace").map(|loc| {
                vec![crate::debug::frame::CtxEntry {
                    name: "Trace".into(),
                    val: crate::debug::frame::CtxVal::Node(format!("<LAZY {}>", loc)),
                }]
            })
        }
        _ => None,
    };
    let eval_it = || eval(&ctx, &alias, &Env::empty());
    let r = match root {
        Some(root) => crate::debug::with_root_ctx(root, eval_it),
        None => eval_it(),
    };
    let r = r.and_then(|v| match v {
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
    if matches!(r, Ok(Value::Record(_)) | Err(_)) {
        // `RecordValue.toState()` loads `RecordValue.PrintTLCState`.
        tla_front::intern::intern_all(tla_front::intern_java::PRINT_TLC_STATE);
    }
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

/// Whether the printing of the last error trace was aborted by an exception
/// (see [`print_shown`]); clears the flag.
#[cold]
pub fn take_trace_aborted() -> bool {
    TRACE_ABORTED.with(|c| c.replace(false))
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
                &[mp::ec_general_msg("", e.exception_class(), Some(&e.msg))],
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

/// `ModelChecker.modelCheck`'s `msg` for an exception of the initial
/// states' computation: `e.getMessage()` (in -tool mode `MP.getMessage`
/// wraps a coded exception's message in its own STARTMSG/ENDMSG), or LL's
/// text for a `StackOverflowError` (whose message is null).
#[cold]
fn init_error_msg(e: &EvalError) -> String {
    if e.is_stack_overflow() {
        mp::get_message_tool(mp::NONE, ec::SYSTEM_STACK_OVERFLOW, &[], false)
    } else {
        error_text(e)
    }
}

/// A failed recovery: an I/O error (reported like Java's exceptions) or an
/// evaluation error while the initial states are regenerated.
enum RecoverError {
    Io(std::io::Error),
    Eval(EvalError),
}

impl From<std::io::Error> for RecoverError {
    fn from(e: std::io::Error) -> Self {
        RecoverError::Io(e)
    }
}

/// The search was stopped by [`crate::checkpoint::set_test_stop_after_distinct`].
static TEST_STOPPED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `MP.printError(EC.GENERAL, e)` for an I/O error while checkpointing or
/// recovering ("TLC threw an unexpected exception").
pub fn report_io_error(e: &std::io::Error) -> i32 {
    if e.kind() == std::io::ErrorKind::InvalidData {
        // Assert.fail(EC.SYSTEM_CHECKPOINT_RECOVERY_CORRUPT, "")
        return mp::print_error(ec::SYSTEM_CHECKPOINT_RECOVERY_CORRUPT, &[String::new()]);
    }
    let (class, msg) = crate::checkpoint::java_exception(e);
    mp::print_error(ec::GENERAL, &[mp::ec_general_msg("", class, Some(&msg))]);
    ec::GENERAL
}

pub struct Stats {
    pub generated: u64,
    pub distinct: u64,
    pub left: u64,
    pub depth: u64,
    /// Out-degree histogram. Java's Worker uses a
    /// `FixedSizedBucketStatistics(32)`: out-degrees above 31 land in the
    /// last (overflow) bucket, so the reported maximum is at most 31.
    outdegree_small: [u64; 32],
}

impl Stats {
    #[inline]
    fn record_outdegree(&mut self, k: u32) {
        let i = (k as usize).min(self.outdegree_small.len() - 1);
        self.outdegree_small[i] += 1;
    }

    fn outdegree_iter(&self) -> impl Iterator<Item = (u32, u64)> + '_ {
        self.outdegree_small
            .iter()
            .enumerate()
            .filter(|&(_, &v)| v > 0)
            .map(|(k, &v)| (k as u32, v))
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Outcome {
    Success,
    /// Error with EC code.
    Error(i32),
}

/// A trace record (`Worker.writeState`).
pub(crate) type TraceRec = crate::checkpoint::Rec;

/// A state on the queue: the state, its trace record and its level.
/// A state to explore: its values, trace index, level and fingerprint (kept so that
/// exploring it needs no look-up in the trace, which is locked while its worker appends).
type QItem = (VArc<Vec<Value>>, u64, u32, u64);

/// Per-worker counters published for the other threads.
#[derive(Default)]
struct WorkerCounts {
    /// `Worker.statesGenerated`.
    generated: std::sync::atomic::AtomicU64,
    /// Fingerprints this worker added to the set.
    distinct: std::sync::atomic::AtomicU64,
}

/// The reported error of a run with several workers.
struct ParError {
    outcome: Outcome,
    summary_as_success: bool,
    skip_summary: bool,
}

/// The structures the workers of a run share (`ModelChecker`'s state queue,
/// fingerprint set, trace and error state).
pub(crate) struct Shared {
    seen: crate::parallel::FpShards,
    /// One trace per worker (`Worker.raf`); worker 0's also holds the
    /// initial states. See [`crate::parallel::TRACE_WORKER_SHIFT`].
    traces: Vec<crate::parallel::Padded<std::sync::Mutex<Vec<TraceRec>>>>,
    queue: crate::parallel::StateQueue<QItem>,
    counts: Vec<crate::parallel::Padded<WorkerCounts>>,
    /// Initial states generated / distinct initial states.
    init_generated: u64,
    init_distinct: u64,
    /// `ConcurrentTLCTrace.getLevel` (maximum of the workers' levels).
    depth: std::sync::atomic::AtomicU64,
    /// An error was reported (`AbstractChecker.done` after `setErrState`).
    done: std::sync::atomic::AtomicBool,
    /// The worker that holds the error lock (`synchronized (tlc)` while an
    /// error and its trace are reported).
    err_owner: std::sync::Mutex<Option<usize>>,
    err_cv: std::sync::Condvar,
    result: std::sync::Mutex<Option<ParError>>,
    /// The behavior graph (`ModelChecker.liveCheck`).
    live: std::sync::Mutex<Option<crate::liveness::LiveCheck>>,
    /// Immutable liveness predicates shared lock-free across workers so
    /// `prepare_next_state` runs outside the `live` mutex.
    live_oss: Option<Arc<Vec<crate::liveness::OrderOfSolution>>>,
    has_live: bool,
    /// Number of workers that terminated.
    finished: std::sync::Mutex<usize>,
    finished_cv: std::sync::Condvar,
    /// `AbstractChecker.errState != null` (a worker called `setErrState`).
    err_state: std::sync::atomic::AtomicBool,
}

impl Shared {
    fn trace_rec(&self, idx: u64) -> TraceRec {
        let w = (idx >> crate::parallel::TRACE_WORKER_SHIFT) as usize;
        crate::parallel::lock(&self.traces[w].0)[(idx & crate::parallel::TRACE_INDEX_MASK) as usize]
    }

    fn generated(&self) -> u64 {
        use std::sync::atomic::Ordering::Relaxed;
        self.init_generated
            + self
                .counts
                .iter()
                .map(|c| c.0.generated.load(Relaxed))
                .sum::<u64>()
    }

    fn distinct(&self) -> u64 {
        use std::sync::atomic::Ordering::Relaxed;
        self.init_distinct
            + self
                .counts
                .iter()
                .map(|c| c.0.distinct.load(Relaxed))
                .sum::<u64>()
    }

    /// Acquire the error lock for worker `w` (reentrant).
    fn lock_errors(&self, w: usize) {
        let mut o = crate::parallel::lock(&self.err_owner);
        while matches!(*o, Some(x) if x != w) {
            o = self.err_cv.wait(o).unwrap_or_else(|e| e.into_inner());
        }
        *o = Some(w);
    }

    fn unlock_errors(&self, w: usize) {
        let mut o = crate::parallel::lock(&self.err_owner);
        if *o == Some(w) {
            *o = None;
            self.err_cv.notify_all();
        }
    }
}

/// A worker's view of a run with several workers.
struct Par {
    sh: Arc<Shared>,
    /// `IdThread.myGetId()`.
    wid: usize,
    /// Successors of the current state, enqueued once it is explored.
    out: Vec<QItem>,
    /// This worker reported the error (`setErrState` returned true).
    claimed: std::cell::Cell<bool>,
    /// States explored since the TLCGet statistics were last published.
    tick: std::cell::Cell<u32>,
    /// A worker thread (false for the main thread's view after the search).
    is_worker: bool,
    /// True while this worker holds a batch [`crate::fpset::Pin`] in `worker_loop`.
    fp_pinned: std::cell::Cell<bool>,
    /// Worker-local trace records buffered until flushed to `sh.traces[wid]`
    /// (always flushed before pushing `out` to `sh.queue` or on error).
    trace_buf: Vec<TraceRec>,
    /// Length of `sh.traces[wid]` as of the last flush (only this worker appends).
    trace_base: u64,
    /// True when `TLCExt!Trace` is active and may read `sh.traces` mid-state.
    tlcext: bool,
    /// The test seam [`crate::parallel::QueueHook`] (`IStateQueue.Factory.sq`).
    hook: Option<Arc<dyn crate::parallel::QueueHook>>,
}

/// An action whose first conjunct is `f[k] = "L"`, `f` a state variable and `k`, `"L"`
/// constants: the label guard of a PlusCal-like process step (`pc[self] = "L"`). In a state
/// where `f[k]` is another string, the conjunct is false (without error), so the action has
/// no successor and is skipped without being evaluated (see [`guard_false`]).
struct LabelGuard {
    var: usize,
    key: Value,
    label: IStr,
}

fn label_guard(spec: &Arc<Spec>, a: &Action) -> Option<LabelGuard> {
    let IrKind::And(items) = &a.ir.kind else {
        return None;
    };
    let IrKind::Eq(app, lit) = &items.first()?.kind else {
        return None;
    };
    let IrKind::FunApp(f, x) = &app.kind else {
        return None;
    };
    let IrKind::Var(var) = f.kind else {
        return None;
    };
    let IrKind::Lit(Value::Str(label)) = &lit.kind else {
        return None;
    };
    if x.uses_state() || x.is_primed() {
        return None;
    }
    let ctx = Ctx::new(spec, StateView::None, StateView::None);
    let key = crate::debug::without(|| eval(&ctx, x, &a.env)).ok()?;
    key.make_immortal();
    Some(LabelGuard {
        var,
        key,
        label: *label,
    })
}

/// Whether the action of `g` certainly has no successor from `s`: `f[k]` is a string other
/// than the label. `false` whenever that is not certain (another kind of value, `k` not in
/// the domain, ...): the action is then evaluated, with TLC's errors.
#[inline]
fn guard_false(g: &LabelGuard, s: &[Value]) -> bool {
    let v = match s.get(g.var) {
        Some(Value::Fcn(f)) => match &f.domain {
            FcnDomain::Values(d) => match find_in_sorted(d, &g.key) {
                Ok(Some(i)) => &f.values[i],
                _ => return false,
            },
            FcnDomain::Interval(lo, _) => match g.key {
                Value::Int(k) if k >= *lo => match f.values.get((k as i64 - *lo as i64) as usize) {
                    Some(v) => v,
                    None => return false,
                },
                _ => return false,
            },
        },
        Some(Value::Tuple(t)) => match g.key {
            Value::Int(k) if k >= 1 => match t.get(k as usize - 1) {
                Some(v) => v,
                None => return false,
            },
            _ => return false,
        },
        _ => return false,
    };
    matches!(v, Value::Str(t) if *t != g.label)
}

/// The initial states (the first this many) whose values are made immortal (see
/// [`crate::varc`]); more would keep too much memory alive.
const IMMORTAL_INIT_STATES: u64 = 10_000;

/// Maximum number of states a worker takes from (or adds to) the shared
/// queue at once.
const DEQUEUE_BATCH: usize = 64;

/// Stack size of the worker threads (deeply recursive specs).
const WORKER_STACK: usize = crate::stack::EVAL_STACK;

/// Placeholder outcome of a worker that found an error after another worker
/// had reported one (Java's `setErrState` returns false; nothing is printed).
const LOST: Outcome = Outcome::Error(ec::GENERAL);

/// See [`Checker::succ_fingerprint`].
#[derive(Default)]
struct ParentFp {
    /// `prefix`/`ends` belong to the state being explored.
    valid: bool,
    /// `prefix[i]`: the fingerprint after the state's first `i` variables.
    prefix: Vec<u64>,
    /// `ends[i]`: the bytes absorbed by then.
    ends: Vec<u64>,
    /// Per variable: the same over its entries (see
    /// [`Checker::entry_fingerprint`]), starting at `prefix[j]`; filled on
    /// demand.
    entries: Vec<EntryFp>,
    /// The variables whose `entries` are valid.
    entries_used: Vec<usize>,
}

#[derive(Default)]
struct EntryFp {
    valid: bool,
    /// `prefix[0]`: after the header; `prefix[i + 1]`: after entry `i`.
    prefix: Vec<u64>,
    /// Bytes absorbed within the variable, matching `prefix`.
    ends: Vec<u64>,
}

impl ParentFp {
    /// A new state is explored.
    fn reset(&mut self) {
        self.valid = false;
        for j in self.entries_used.drain(..) {
            self.entries[j].valid = false;
        }
    }
}

pub struct Checker {
    pub m: Model,
    /// The fingerprint prefixes of the state being explored (see
    /// [`Checker::succ_fingerprint`]).
    parent_fp: ParentFp,
    seen: FpSet,
    trace: Vec<TraceRec>,
    queue: VecDeque<QItem>,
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
    /// Number of workers (`-workers`).
    workers: usize,
    /// With several workers: the shared structures (`seen`, `trace` and
    /// `queue` are then only used for the initial states).
    par: Option<Par>,
    /// States marked explored by `TLCExt!PickSuccessor`.
    pick: Arc<PickSet>,
    /// `m.actions`, shared with the states being explored.
    bfs_actions: Arc<Vec<Action>>,
    /// The spec and `bfs_actions`, in an `Arc` of this checker's own: `process_state` takes
    /// a reference per state without updating the counts of the shared ones.
    bfs_ctx: Arc<(Arc<Spec>, Arc<Vec<Action>>, Arc<Vec<Option<LabelGuard>>>)>,
    /// The initial state that violated an invariant or property
    /// (`DoInitFunctor.errState`).
    init_err: Option<VArc<Vec<Value>>>,
    /// `-dump`: the states are written (`allStateWriter`).
    dump: bool,
    /// Checkpoints and recovery (`ModelChecker.metadir`, `fromChkpt`); None
    /// for the workers' views and runs without a metadata directory.
    pub ckpt: Option<Box<crate::checkpoint::Run>>,
    /// `AbstractChecker.errState != null`.
    err_state: std::cell::Cell<bool>,
    /// The trace records of workers 1.. recovered from a checkpoint (worker
    /// 0's are in `trace`).
    recovered_traces: Vec<Vec<TraceRec>>,
    /// True when `TRACE_CTX` is installed (TLCExt or debugger); guards
    /// per-successor TLS updates.
    has_trace_ctx: bool,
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

/// A successor's values, borrowed from the generator's slots as a `&[Value]` without touching
/// their reference counts. Most generated successors are already seen and are dropped right
/// away; cloning every variable for them (and dropping the clones) is an atomic increment and
/// decrement per variable on `Arc`s that many states, on all workers, share, which made the
/// workers contend. A successor is copied ([`Borrowed::get`]`.to_vec()`) only to be kept.
/// Stack-backed buffer for [`Borrowed`] (avoids a heap allocation on every
/// generated successor for specs with `<= 32` state variables).
const BORROWED_INLINE: usize = 32;

enum BorrowedBuf {
    Inline {
        len: usize,
        vals: [std::mem::MaybeUninit<Value>; BORROWED_INLINE],
    },
    Heap(Vec<std::mem::ManuallyDrop<Value>>),
}

struct Borrowed<'a> {
    buf: BorrowedBuf,
    _st: std::marker::PhantomData<&'a [Option<Value>]>,
}

impl<'a> Borrowed<'a> {
    /// `None` if a variable is unassigned.
    #[inline]
    fn new(st: &'a [Option<Value>]) -> Option<Self> {
        let len = st.len();
        if len <= BORROWED_INLINE {
            let mut vals = [const { std::mem::MaybeUninit::uninit() }; BORROWED_INLINE];
            for (slot, v) in vals[..len].iter_mut().zip(st.iter()) {
                // SAFETY: a bitwise copy that is never dropped (MaybeUninit) and lives no
                // longer than the borrow of `st`: it points to the same (immutable,
                // reference-counted) data as the original, which outlives it.
                slot.write(unsafe { std::ptr::read(v.as_ref()?) });
            }
            Some(Self {
                buf: BorrowedBuf::Inline { len, vals },
                _st: std::marker::PhantomData,
            })
        } else {
            let mut vals = Vec::with_capacity(len);
            for v in st {
                vals.push(std::mem::ManuallyDrop::new(unsafe {
                    std::ptr::read(v.as_ref()?)
                }));
            }
            Some(Self {
                buf: BorrowedBuf::Heap(vals),
                _st: std::marker::PhantomData,
            })
        }
    }

    #[inline]
    fn get(&self) -> &[Value] {
        match &self.buf {
            BorrowedBuf::Inline { len, vals } => {
                // SAFETY: `vals[..*len]` were initialized in `Borrowed::new`, and
                // `MaybeUninit<Value>` is `repr(transparent)` over `Value`.
                unsafe { std::slice::from_raw_parts(vals.as_ptr().cast::<Value>(), *len) }
            }
            BorrowedBuf::Heap(vals) => {
                // SAFETY: `ManuallyDrop<Value>` is `repr(transparent)` over `Value`.
                unsafe { std::slice::from_raw_parts(vals.as_ptr().cast::<Value>(), vals.len()) }
            }
        }
    }
}

impl Checker {
    pub fn new(mut m: Model) -> Self {
        for a in &mut m.actions {
            a.env.make_immortal();
        }
        for (_, _, e) in &mut m.invariants {
            e.make_immortal();
        }
        for (_, _, e) in &mut m.implied_actions {
            e.make_immortal();
        }
        for (_, _, e) in &mut m.implied_inits {
            e.make_immortal();
        }
        let bfs_ctx = Arc::new((m.spec.clone(), Arc::default(), Arc::default()));
        Checker {
            parent_fp: ParentFp::default(),
            m,
            seen: FpSet::default(),
            trace: vec![],
            queue: VecDeque::new(),
            stats: Stats {
                generated: 0,
                distinct: 0,
                left: 0,
                depth: 0,
                outdegree_small: [0; 32],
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
            workers: 1,
            par: None,
            pick: Arc::default(),
            bfs_actions: Arc::default(),
            bfs_ctx,
            init_err: None,
            dump: crate::dump::on(),
            ckpt: None,
            err_state: std::cell::Cell::new(false),
            recovered_traces: vec![],
            has_trace_ctx: false,
        }
    }

    /// Check with `n` workers (`TLCGlobals.setNumWorkers`).
    pub fn set_workers(&mut self, n: usize) {
        self.workers = n.max(1);
    }

    // ------------------------------------------------- shared structures

    /// `FPSet.put`: true if `fp` was not seen before.
    #[inline]
    fn seen_insert(&mut self, fp: u64) -> bool {
        match &self.par {
            None => {
                let new = self.seen.insert(fp);
                if new {
                    // TLCGet("distinct") is the fingerprint set's size
                    // (ModelChecker.getDistinctStatesGenerated).
                    runtime()
                        .distinct
                        .store(self.seen.len() as i64, std::sync::atomic::Ordering::Relaxed);
                }
                new
            }
            Some(p) => {
                let new = if p.fp_pinned.get() {
                    // SAFETY: `fp_pinned` is only true while `worker_loop` holds a live `Pin`.
                    unsafe { p.sh.seen.insert_pinned(fp) }
                } else {
                    p.sh.seen.insert(fp)
                };
                if new {
                    p.sh.counts[p.wid]
                        .0
                        .distinct
                        .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                }
                new
            }
        }
    }

    /// `FPSet.size()`.
    fn seen_len(&self) -> u64 {
        match &self.par {
            None => self.seen.len() as u64,
            Some(p) => p.sh.distinct(),
        }
    }

    /// `Worker.writeState`: add a trace record, returning its index.
    #[inline]
    fn trace_add(&mut self, parent: u64, fp: u64) -> u64 {
        match &mut self.par {
            None => {
                self.trace.push(TraceRec { parent, fp });
                self.trace.len() as u64 - 1
            }
            Some(p) if !p.tlcext => {
                let idx = p.trace_base + p.trace_buf.len() as u64;
                p.trace_buf.push(TraceRec { parent, fp });
                ((p.wid as u64) << crate::parallel::TRACE_WORKER_SHIFT) | idx
            }
            Some(p) => {
                let mut t = crate::parallel::lock(&p.sh.traces[p.wid].0);
                t.push(TraceRec { parent, fp });
                p.trace_base = t.len() as u64;
                ((p.wid as u64) << crate::parallel::TRACE_WORKER_SHIFT) | (t.len() as u64 - 1)
            }
        }
    }

    #[inline]
    fn flush_traces(&mut self) {
        if let Some(p) = &mut self.par {
            if !p.trace_buf.is_empty() {
                let mut t = crate::parallel::lock(&p.sh.traces[p.wid].0);
                t.extend_from_slice(&p.trace_buf);
                p.trace_base = t.len() as u64;
                p.trace_buf.clear();
            }
        }
    }

    #[inline]
    fn trace_rec(&self, idx: u64) -> TraceRec {
        match &self.par {
            None => self.trace[idx as usize],
            Some(p) => {
                let w = (idx >> crate::parallel::TRACE_WORKER_SHIFT) as usize;
                let local = idx & crate::parallel::TRACE_INDEX_MASK;
                if w == p.wid && local >= p.trace_base {
                    return p.trace_buf[(local - p.trace_base) as usize];
                }
                p.sh.trace_rec(idx)
            }
        }
    }

    /// `sEnqueue`.
    #[inline]
    fn enqueue(&mut self, item: QItem) {
        match &mut self.par {
            None => self.queue.push_back(item),
            Some(p) => {
                p.out.push(item);
                if p.hook.is_some() {
                    self.hooked_enqueue();
                }
            }
        }
    }

    /// With a [`crate::parallel::QueueHook`]: enqueue the new state right
    /// away (Java's per-successor `sEnqueue`) and tell the hook.
    #[cold]
    #[inline(never)]
    fn hooked_enqueue(&mut self) {
        let Some(p) = &self.par else { return };
        let (Some(hook), Some(item)) = (p.hook.clone(), p.out.last()) else {
            return;
        };
        let state = item.0.clone();
        self.flush_successors();
        let spec = self.m.spec.clone();
        let lookup = |name: &str| {
            let i = spec.vars.iter().position(|v| v.as_str() == name)?;
            state.get(i).cloned()
        };
        hook.s_enqueue(&lookup);
    }

    /// Enqueue the successors of the state just explored.
    fn flush_successors(&mut self) {
        self.flush_traces();
        if let Some(p) = &mut self.par {
            p.sh.queue.enqueue_all(&mut p.out);
        }
    }

    fn queue_len(&self) -> u64 {
        match &self.par {
            None => self.queue.len() as u64,
            Some(p) => p.sh.queue.len(),
        }
    }

    /// `getStatesGenerated()`.
    fn generated_total(&self) -> u64 {
        match &self.par {
            None => self.stats.generated,
            Some(p) => p.sh.generated(),
        }
    }

    /// `trace.getLevelForReporting()` (before `max(1)`).
    fn depth_total(&self) -> u64 {
        match &self.par {
            None => self.stats.depth,
            Some(p) => {
                p.sh.depth
                    .load(std::sync::atomic::Ordering::Relaxed)
                    .max(self.stats.depth)
            }
        }
    }

    /// `Worker.writeState` updates the worker's `maxLevel`.
    #[inline]
    fn note_depth(&mut self, d: u64) {
        if d > self.stats.depth {
            self.stats.depth = d;
            if let Some(p) = &self.par {
                p.sh.depth
                    .fetch_max(d, std::sync::atomic::Ordering::Relaxed);
            }
        }
    }

    fn has_live(&self) -> bool {
        self.live.is_some() || self.par.as_ref().is_some_and(|p| p.sh.has_live)
    }

    /// Run `f` on the behavior graph (shared by the workers).
    fn with_live<R>(&mut self, f: impl FnOnce(&mut crate::liveness::LiveCheck) -> R) -> Option<R> {
        // Liveness checking uses tool.noDebug().
        if let Some(l) = self.live.as_mut() {
            return Some(crate::debug::without(|| f(l)));
        }
        let p = self.par.as_ref()?;
        let mut g = crate::parallel::lock(&p.sh.live);
        crate::debug::without(|| g.as_mut().map(f))
    }

    /// Java's `setErrState` (under `synchronized (tlc)`): with several
    /// workers only the first error is reported (all are with `-continue`).
    /// The reporting worker holds the error lock until it terminates and
    /// stops the other workers (`printTraceAndStop` -> `finishAll`).
    fn claim_error(&self) -> bool {
        self.claim_error_or(|_| {})
    }

    /// [`Self::claim_error`]; a worker that loses the race runs `lost`
    /// while still holding the error lock (same `synchronized (tlc)` block).
    fn claim_error_or(&self, lost: impl FnOnce(&Self)) -> bool {
        let Some(p) = self.par.as_ref() else {
            self.err_state.set(true);
            // setErrState: IdThread.resetCurrentState().
            crate::modules::set_current_state(None);
            return true;
        };
        if p.claimed.get() {
            crate::modules::set_current_state(None);
            return true;
        }
        p.sh.lock_errors(p.wid);
        use std::sync::atomic::Ordering::SeqCst;
        if p.sh.done.load(SeqCst) && !features().cont {
            lost(self);
            p.sh.unlock_errors(p.wid);
            return false;
        }
        p.sh.err_state.store(true, SeqCst);
        p.sh.done.store(true, SeqCst);
        p.claimed.set(true);
        p.sh.queue.finish_all();
        crate::modules::set_current_state(None);
        true
    }

    /// [`Self::claim_error`] for `Worker.doNextSetErr`: a worker that lost
    /// the race (another one reported an error) still runs
    /// `doPostCondition` with `isConsole` false, inside `synchronized
    /// (tlc)`; `post` does that. The check and the claim happen under one
    /// acquisition of the error lock, so a losing worker always runs it.
    #[cold]
    #[inline(never)]
    fn claim_set_err(
        &self,
        cur_idx: u64,
        cur: &[Value],
        succ: Option<(&[Value], Option<u64>)>,
    ) -> bool {
        self.claim_error_or(|me| me.do_post_condition(cur_idx, cur, succ, false))
    }

    /// `synchronized (tlc)` around the report of a `-continue` violation
    /// (`setErrState` with `TLCGlobals.continuation`).
    fn lock_errors(&self) {
        self.err_state.set(true);
        if let Some(p) = &self.par {
            p.sh.err_state
                .store(true, std::sync::atomic::Ordering::SeqCst);
            p.sh.lock_errors(p.wid);
        }
    }

    fn unlock_errors(&self) {
        if let Some(p) = &self.par {
            if !p.claimed.get() {
                p.sh.unlock_errors(p.wid);
            }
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
        if crate::checkpoint::test_stop_due(self.seen.len() as u64) {
            self.test_stop();
        }
        matches!(self.periodic.next, Some(t) if std::time::Instant::now() >= t)
    }

    /// [`crate::checkpoint::set_test_stop_after_distinct`] reached: stop
    /// the search (`ModelChecker.stop()`) as if it was time-bound.
    #[cold]
    fn test_stop(&self) {
        crate::modules::EXIT_REQUESTED.store(true, std::sync::atomic::Ordering::SeqCst);
        if crate::checkpoint::take_test_stop() {
            TEST_STOPPED.store(true, std::sync::atomic::Ordering::SeqCst);
        }
    }

    /// `ModelChecker.doPeriodicWork` followed by the progress report of
    /// `runTLCContinueDoing`. Returns the outcome if a liveness violation (or
    /// an error) was found on the current behavior graph.
    fn do_periodic_work(&mut self) -> Option<Outcome> {
        // Remember if a checkpoint should be taken (TLCGlobals.doCheckPoint
        // restarts its interval).
        let create = self.ckpt.is_some() && crate::checkpoint::do_checkpoint();
        let live_due = self.has_live()
            && self.periodic.runtime_ratio < LIVENESS_RATIO
            && self.with_live(|l| l.do_live_check()).unwrap_or(false);
        if !live_due && !create {
            if self.has_live() {
                self.update_runtime_ratio(0);
            }
        } else {
            // theStateQueue.suspendAll(): with several workers, wait until
            // all of them wait for a state.
            let suspended = self.par.as_ref().is_none_or(|p| p.sh.queue.suspend_all());
            if suspended {
                if self.has_live() && self.periodic.runtime_ratio < LIVENESS_RATIO {
                    self.publish_runtime();
                    let t0 = std::time::Instant::now();
                    match self.with_live(|l| l.periodic_check()) {
                        Some(Ok(crate::liveness::LiveResult::Violated)) => {
                            return Some(Outcome::Error(ec::TLC_TEMPORAL_PROPERTY_VIOLATED));
                        }
                        Some(Err(e)) => {
                            return Some(Outcome::Error(crate::liveness::report_error(&e)))
                        }
                        _ => {}
                    }
                    self.update_runtime_ratio(t0.elapsed().as_millis() as u64);
                } else if self.has_live() && self.periodic.runtime_ratio > LIVENESS_RATIO {
                    self.update_runtime_ratio(0);
                }
                if create {
                    // checkpoint() resumes the workers once the files are
                    // written.
                    if let Err(e) = self.checkpoint() {
                        return Some(Outcome::Error(report_io_error(&e)));
                    }
                } else if let Some(p) = &self.par {
                    p.sh.queue.resume_all();
                }
            }
        }
        if self.par.as_ref().is_some_and(|p| p.sh.queue.is_finished()) {
            // runTLC: no progress report once the workers are done.
            return None;
        }
        // runTLCContinueDoing -> printProgresStats(-1, false): rates per
        // progress interval.
        let factor = PROGRESS_INTERVAL_MS as f64 / 60_000.0;
        let generated = self.generated_total();
        let distinct = self.seen_len();
        let spm = (generated.saturating_sub(self.periodic.old_generated) as f64 / factor) as i64;
        let dspm = (distinct.saturating_sub(self.periodic.old_distinct) as f64 / factor) as i64;
        self.periodic.old_generated = generated;
        self.periodic.old_distinct = distinct;
        mp::print_message(
            ec::TLC_PROGRESS_STATS,
            &[
                self.depth_total().max(1).to_string(),
                mp::format(generated as i64),
                mp::format(distinct as i64),
                mp::format(self.queue_len() as i64),
                mp::format(spm),
                mp::format(dspm),
            ],
        );
        self.periodic.next = Some(
            std::time::Instant::now()
                + std::time::Duration::from_millis(
                    crate::checkpoint::test_periodic_ms().unwrap_or(PROGRESS_INTERVAL_MS),
                ),
        );
        None
    }

    /// `ModelChecker.checkpoint`: write the state queue, the trace, the
    /// intern table, the behavior graphs and the settings sidecar, resume
    /// the (suspended) workers and commit the files.
    fn checkpoint(&mut self) -> std::io::Result<()> {
        let mut ck = self.ckpt.take().expect("checkpointing without a metadir");
        let r = self.checkpoint0(&mut ck);
        self.ckpt = Some(ck);
        if r.is_err() {
            if let Some(p) = &self.par {
                p.sh.queue.resume_all();
            }
        }
        r
    }

    fn checkpoint0(&mut self, ck: &mut crate::checkpoint::Run) -> std::io::Result<()> {
        use crate::checkpoint as cp;
        ck.meta.ensure()?;
        mp::print_message(
            ec::TLC_CHECKPOINT_START,
            std::slice::from_ref(&ck.meta.path),
        );
        let dir = ck.meta.dir();
        // Trace (Worker.beginChkpt): first, the queue refers to its records.
        match &self.par {
            None => ck.trace.begin_chkpt(&dir, &ck.root, &[&self.trace[..]])?,
            Some(p) => {
                let guards: Vec<_> =
                    p.sh.traces
                        .iter()
                        .map(|t| crate::parallel::lock(&t.0))
                        .collect();
                let slices: Vec<&[TraceRec]> = guards.iter().map(|g| &g[..]).collect();
                ck.trace.begin_chkpt(&dir, &ck.root, &slices)?;
            }
        }
        // DiskStateQueue.beginChkpt
        let tf = &ck.trace;
        fn item<'a>(
            tf: &crate::checkpoint::TraceFiles,
            q: &'a QItem,
        ) -> (&'a [Value], i32, i64, i32) {
            let (w, uid) = tf.java_ptr(q.1);
            (&q.0[..], w, uid, q.2 as i32)
        }
        let pools = match &self.par {
            None => cp::queue_begin_chkpt(
                &dir,
                self.queue.len() as i64,
                self.queue.iter().map(|q| item(tf, q)),
                self.queue.len(),
                ck.pools,
            )?,
            Some(p) => p.sh.queue.with_items(|q| {
                cp::queue_begin_chkpt(
                    &dir,
                    q.len() as i64,
                    q.iter().map(|x| item(tf, x)),
                    q.len(),
                    ck.pools,
                )
            })?,
        };
        cp::intern_begin_chkpt(&dir)?;
        if let Some(r) = self.with_live(|l| l.begin_chkpt(&dir)) {
            r?;
        }
        let settings = ck.settings(self.workers);
        settings.begin_chkpt()?;
        // Resume the workers' exploration before committing.
        if let Some(p) = &self.par {
            p.sh.queue.resume_all();
        }
        cp::queue_commit_chkpt(&dir, ck.pools)?;
        ck.pools = pools;
        ck.trace.commit_chkpt(&dir, &ck.root)?;
        cp::intern_commit_chkpt(&dir)?;
        if let Some(r) = self.with_live(|l| l.commit_chkpt(&dir)) {
            r?;
        }
        settings.commit_chkpt()?;
        mp::print_message(ec::TLC_CHECKPOINT_END, &[]);
        crate::checkpoint::note_test_checkpoint();
        Ok(())
    }

    /// `ModelChecker.cleanup`: take a checkpoint if the search did not
    /// finish because of an error or a time bound (and checkpoints are
    /// explicitly enabled), then delete the metadata directory unless
    /// vetoed.
    fn cleanup(&mut self, success: bool) {
        if self.ckpt.is_none() {
            return;
        }
        let mut veto = crate::checkpoint::veto_cleanup();
        let time_bound = crate::checkpoint::is_time_bound()
            || TEST_STOPPED.load(std::sync::atomic::Ordering::SeqCst);
        if crate::checkpoint::explicitly_enabled()
            && self.queue_len() > 0
            && (self.err_state.get() || time_bound)
        {
            if let Err(e) = self.checkpoint() {
                report_io_error(&e);
            }
            veto = true;
        }
        if !veto {
            if let Some(ck) = &self.ckpt {
                ck.meta.cleanup(success);
            }
        }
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

    /// The fingerprint of `s`, a successor of `cur`, without fingerprinting
    /// what it shares with `cur` (most successors change one or two
    /// variables, often one entry of a function such as `pc`).
    ///
    /// A state's fingerprint is FP64 over its variables' bytes in order, and
    /// FP64 is linear: `F(x, b) = shift(x, |b|) ^ F(0, b)`. For the explored
    /// state `cur` we keep `p(Q)`, the fingerprint after its first `Q` bytes,
    /// at the boundaries of its variables (and, on demand, of the entries of
    /// its functions and tuples). The successor is fingerprinted by walking
    /// both states: changed parts are fingerprinted, and an unchanged stretch
    /// of `cur` from `Q` to `R` is absorbed in one step,
    /// `F(x, cur[Q..R]) = shift(x ^ p(Q), R - Q) ^ p(R)` (just `p(R)` while
    /// nothing has changed yet).
    fn succ_fingerprint(&mut self, cur: &[Value], s: &[Value]) -> VResult<u64> {
        if !PLAIN_FP.load(std::sync::atomic::Ordering::Relaxed) || cur.len() != s.len() {
            return self.fingerprint(s);
        }
        let fp64 = &self.m.fp;
        let pf = &mut self.parent_fp;
        let n = s.len();
        if !pf.valid {
            pf.prefix.clear();
            pf.ends.clear();
            let (mut fp, mut end) = (fp64.new_fp(), 0u64);
            pf.prefix.push(fp);
            pf.ends.push(end);
            for v in cur {
                match v.fingerprint_len(fp64, fp) {
                    Ok((f, len)) => {
                        fp = f;
                        end += len;
                    }
                    // (Not expected: `cur` was fingerprinted when it was found.)
                    Err(_) => return state_fingerprint(&self.m.spec, fp64, s),
                }
                pf.prefix.push(fp);
                pf.ends.push(end);
            }
            if pf.entries.len() != n {
                pf.entries.resize_with(n, Default::default);
            }
            pf.valid = true;
        }
        // `x` is the successor's fingerprint so far; the parent's position
        // `(fp, offset)` at which the next unchanged stretch starts, `None`
        // while nothing has changed (then `x` is the parent's fingerprint).
        let mut x = 0u64;
        let mut from: Option<(u64, u64)> = None;
        let skip_to = |x: u64, from: Option<(u64, u64)>, to: (u64, u64)| -> u64 {
            match from {
                None => to.0,
                Some((q, at)) if to.1 == at => {
                    debug_assert_eq!(q, to.0);
                    x
                }
                Some((q, at)) => fp64.shift(x ^ q, to.1 - at) ^ to.0,
            }
        };
        for i in 0..n {
            if s[i].same_object(&cur[i]) {
                continue;
            }
            let start = (pf.prefix[i], pf.ends[i]);
            let Some(m) = s[i].fp_entries_like(&cur[i]) else {
                x = skip_to(x, from, start);
                x = s[i].fingerprint(fp64, x)?;
                from = Some((pf.prefix[i + 1], pf.ends[i + 1]));
                continue;
            };
            let e = &mut pf.entries[i];
            if !e.valid {
                e.prefix.clear();
                e.ends.clear();
                let (mut fp, mut end) = cur[i].fp_header(fp64, pf.prefix[i]);
                e.prefix.push(fp);
                e.ends.push(end);
                for t in 0..m {
                    fp = match cur[i].fp_entry(t, fp64, fp, &mut end) {
                        Ok(fp) => fp,
                        Err(_) => return state_fingerprint(&self.m.spec, fp64, s),
                    };
                    e.prefix.push(fp);
                    e.ends.push(end);
                }
                e.valid = true;
                pf.entries_used.push(i);
            }
            let base = pf.ends[i];
            for t in 0..m {
                if s[i].fp_entry_same(&cur[i], t) {
                    continue;
                }
                x = skip_to(x, from, (e.prefix[t], base + e.ends[t]));
                let mut len = 0;
                x = s[i].fp_entry(t, fp64, x, &mut len)?;
                from = Some((e.prefix[t + 1], base + e.ends[t + 1]));
            }
        }
        let fp = skip_to(x, from, (pf.prefix[n], pf.ends[n]));
        debug_assert_eq!(
            Ok(fp),
            state_fingerprint(&self.m.spec, fp64, s).map_err(|_| ())
        );
        Ok(fp)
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
                let eval = || crate::coverage::with_cur(r, || self.holds_in(&p, &e, s0, s1));
                match crate::coverage::root_subst(r) {
                    Some(inst) => crate::eval::with_subst_frame(inst, eval),
                    None => eval(),
                }
            }
            None => self.holds_in(ir, env, s0, s1),
        }
    }

    fn in_model(&self, s: &[Value]) -> VResult<bool> {
        for (i, c) in self.m.constraints.iter().enumerate() {
            // Tool.isInModel: eval(constraint, Context.Empty, state) (state level).
            crate::debug::set_mode(crate::debug::Mode::State);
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
            if !self.holds(constraint_body(&self.m.spec, c), s, None)? {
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
        let saved = crate::eval::ThreadLevel.swap(level as i64, Relaxed);
        let r = f(self);
        crate::eval::ThreadLevel.store(saved, Relaxed);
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
            if !self.holds(constraint_body(&self.m.spec, c), s0, Some(s1))? {
                return Ok(false);
            }
        }
        track_possible(&self.m.spec, s0, Some(s1), true)?;
        Ok(true)
    }

    /// Run model checking; prints TLC messages and returns the outcome.
    pub fn run(&mut self) -> Outcome {
        let start = std::time::Instant::now();
        TEST_STOPPED.store(false, std::sync::atomic::Ordering::SeqCst);
        runtime()
            .distinct
            .store(0, std::sync::atomic::Ordering::Relaxed);
        // AbstractChecker: scheduleTermination (tlc2.TLC.stopAfter).
        let _timer = if self.ckpt.is_some() {
            crate::checkpoint::StopTimer::start()
        } else {
            None
        };
        if self.m.spec.module_names.iter().any(|m| m == "TLCExt") || crate::debug::configured() {
            self.has_trace_ctx = true;
            TRACE_CTX.with(|t| {
                *t.borrow_mut() = Some(TraceCtx {
                    spec: self.m.spec.clone(),
                    init: self.m.init.clone(),
                    actions: self.m.actions.clone(),
                    fp: self.m.fp.clone(),
                    recs: vec![],
                    shared: None,
                    cur: None,
                    pick: self.pick.clone(),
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
            // ModelChecker.cleanup: checkpoint if an error was found (or the
            // search was time-bound) and states are left.
            self.cleanup(outcome == Outcome::Success || self.summary_as_success);
        }
        let _ = start;
        outcome
    }

    fn update_runtime(&self) {
        let r = runtime();
        use std::sync::atomic::Ordering::Relaxed;
        if let Some(p) = self.par.as_ref().filter(|p| !p.is_worker) {
            let _ = p;
            self.update_runtime_shared();
            return;
        }
        if let Some(p) = &self.par {
            // Publish this worker's count; refresh the TLCGet statistics
            // every 64 states (Java's values are just as racy).
            p.sh.counts[p.wid]
                .0
                .generated
                .store(self.stats.generated, Relaxed);
            let t = p.tick.get().wrapping_add(1);
            p.tick.set(t);
            if t % 64 == 1 {
                self.update_runtime_shared();
                if crate::checkpoint::test_stop_armed()
                    && crate::checkpoint::test_stop_due(p.sh.distinct())
                {
                    self.test_stop();
                }
            }
            return;
        }
        r.generated.store(self.stats.generated as i64, Relaxed);
        r.distinct.store(self.seen.len() as i64, Relaxed);
        r.queue.store(self.queue.len() as i64, Relaxed);
        r.diameter.store(self.stats.depth as i64, Relaxed);
    }

    /// [`Self::update_runtime`] without the sampling of several workers.
    fn publish_runtime(&self) {
        if let Some(p) = self.par.as_ref().filter(|p| p.is_worker) {
            p.sh.counts[p.wid]
                .0
                .generated
                .store(self.stats.generated, std::sync::atomic::Ordering::Relaxed);
            self.update_runtime_shared();
            return;
        }
        self.update_runtime();
    }

    /// The TLCGet statistics with several workers.
    fn update_runtime_shared(&self) {
        let r = runtime();
        use std::sync::atomic::Ordering::Relaxed;
        r.generated.store(self.generated_total() as i64, Relaxed);
        r.distinct.store(self.seen_len() as i64, Relaxed);
        r.queue.store(self.queue_len() as i64, Relaxed);
        r.diameter.store(self.depth_total() as i64, Relaxed);
    }

    /// `ModelChecker.recover`: restore the trace, the state queue, the
    /// fingerprint set (from the trace) and the behavior graphs of the
    /// checkpoint `fromChkpt`.
    fn recover(&mut self) -> Result<(), RecoverError> {
        use crate::checkpoint as cp;
        let ck = self.ckpt.as_ref().expect("recovery without a checkpoint");
        let from = ck.from.clone().expect("recovery without a checkpoint");
        let root = ck.root.clone();
        mp::print_message(
            ec::TLC_CHECKPOINT_RECOVER_START,
            std::slice::from_ref(&from),
        );
        let dir = std::path::PathBuf::from(&from);
        // Warn before the trace, queue and fingerprints are restored.
        ck.settings(self.workers).recover()?;
        let (tf, mut recs) = cp::TraceFiles::recover(&dir, &root, self.workers)?;
        let (len, states, pools) = cp::queue_recover(&dir, self.m.spec.vars.len())?;
        // DiskFPSet.recover(TLCTrace): the fingerprints of the trace.
        for t in &recs {
            for r in t {
                if !self.seen.insert(r.fp) {
                    return Err(RecoverError::Io(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "",
                    )));
                }
            }
        }
        for q in states {
            let Some(idx) = tf.index_of(q.worker, q.uid) else {
                return Err(RecoverError::Io(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "",
                )));
            };
            // The fingerprint is the state's trace record's (worker in the high bits).
            let w = (idx >> crate::parallel::TRACE_WORKER_SHIFT) as usize;
            let i = (idx & crate::parallel::TRACE_INDEX_MASK) as usize;
            let Some(fp) = recs.get(w).and_then(|t| t.get(i)).map(|r| r.fp) else {
                return Err(RecoverError::Io(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "",
                )));
            };
            self.queue
                .push_back((VArc::new(q.values), idx, q.level.max(0) as u32, fp));
        }
        let mut it = recs.drain(..);
        self.trace = it.next().unwrap_or_default();
        self.recovered_traces = it.collect();
        TRACE_CTX.with(|t| {
            if let Some(t) = t.borrow_mut().as_mut() {
                t.recs = self.trace.iter().map(|r| (r.parent, r.fp)).collect();
            }
        });
        if self.live.is_some() {
            // Liveness checking needs the initial states, which are not part
            // of the checkpoint (tool.getInitStates -> liveCheck.addInitState).
            let spec = self.m.spec.clone();
            let init = self.m.init.clone();
            let mut inits: Vec<Vec<Value>> = vec![];
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                if let Some(s) = complete(st) {
                    inits.push(s);
                }
                Ok(true)
            };
            crate::modules::set_current_state_fp(None);
            init_states(&spec, &init, &mut sink).map_err(RecoverError::Eval)?;
            for s in inits {
                let fp = self.fingerprint(&s).map_err(RecoverError::Eval)?;
                let s = VArc::new(s);
                let live = self.live.as_mut().expect("liveness");
                crate::debug::without(|| live.add_init_state(&s, fp))
                    .map_err(RecoverError::Eval)?;
            }
            self.live.as_mut().expect("liveness").recover(&dir)?;
        }
        mp::print_message(
            ec::TLC_CHECKPOINT_RECOVER_END,
            &[self.seen.len().to_string(), len.to_string()],
        );
        // Not all states are true initial states, but who cares at this point?
        self.stats.generated = self.seen.len() as u64;
        crate::modules::INITIAL_STATES.store(
            self.stats.generated as i64,
            std::sync::atomic::Ordering::Relaxed,
        );
        let ck = self.ckpt.as_mut().expect("recovery without a checkpoint");
        ck.trace = tf;
        ck.pools = pools;
        Ok(())
    }

    /// `ModelChecker.doInit` and the report of the initial states. Returns
    /// the outcome if model checking stops.
    fn init_phase(&mut self, spec: &Arc<Spec>) -> Result<Option<Outcome>, EvalError> {
        let spec = spec.clone();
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
            // DebugTool.getInitStates: the debugger's init-states frame.
            let r = crate::debug::init_states(|| {
                if crate::coverage::on() {
                    let preds = cov_init_preds(&init);
                    crate::enumerate::init_states_cov(&spec, &preds, &mut sink)
                } else {
                    init_states(&spec, &init, &mut sink)
                }
            });
            if let Err(e) = r {
                // ModelChecker.modelCheck: report, then re-run the initial
                // predicate with CallStackTool (TLC_NESTED_EXPRESSION).
                // Init failures print the plain message (EC.GENERAL, e.getMessage()).
                let code = ec::GENERAL;
                mp::print_error(ec::GENERAL, &[init_error_msg(&e)]);
                crate::eval::callstack::start();
                let mut sink2 = |_: &[Option<Value>]| -> VResult<bool> { Ok(true) };
                let init_body = java_init_preds(&spec, &init);
                let replay = init_states(&spec, &init_body, &mut sink2);
                if let Err(re) = &replay {
                    // catch (FingerprintException fe): TLC_FINGERPRINT_EXCEPTION.
                    if let Some(c) = self.report_replay_fingerprint(re, None) {
                        return Ok(Some(Outcome::Error(c)));
                    }
                }
                let failed = replay.is_err();
                let stack = crate::eval::callstack::take(&spec);
                if failed {
                    // result = MP.printError(EC.TLC_NESTED_EXPRESSION, ...)
                    mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
                    return Ok(Some(Outcome::Error(ec::TLC_NESTED_EXPRESSION)));
                }
                return Ok(Some(Outcome::Error(code)));
            }
        }
        if let Some(o) = violation {
            // "exiting, because init failed": no statistics.
            self.skip_summary = true;
            // ModelChecker.modelCheckImpl: checkPostConditionWithCounterExample(
            // new CounterExample(errState)) or checkPostCondition().
            match self.init_err.take() {
                Some(s) => {
                    let ce = crate::ce::build(
                        &[crate::ce::Step {
                            num: 1,
                            state: crate::ce::state_record(&spec, &s),
                            action: crate::ce::unknown_action(),
                        }],
                        None,
                        true,
                    );
                    let _ = check_post_conditions_ce(&spec, ce);
                }
                None => {
                    let _ = check_post_conditions(&spec);
                }
            }
            return Ok(Some(o));
        }
        if let Some((e, err_state)) = failure {
            // Initial state computation fails with an exception.
            let mut code = e.code.unwrap_or(ec::GENERAL);
            match (&err_state, e.eval_exception) {
                (Some(s), _) if e.is_stack_overflow() => {
                    // msg: "This was a Java StackOverflowError. ..."; no
                    // TLCRuntimeException, so the result is EC.GENERAL.
                    mp::print_error(
                        ec::TLC_INITIAL_STATE,
                        &[error_text(&e), state_to_string(&spec, s)],
                    );
                    code = ec::GENERAL;
                }
                (Some(s), false) => {
                    // errState.toString() normalizes sets; if that throws, the
                    // exception escapes ModelChecker to TLC's top-level handler.
                    if let Err(mut e2) = s.iter().try_for_each(|v| v.check_to_string_swallow()) {
                        e2.eval_exception = false;
                        report_failure(&e2);
                        self.skip_summary = true;
                        return Ok(Some(Outcome::Error(ec::GENERAL)));
                    }
                    mp::print_error(
                        ec::TLC_INITIAL_STATE,
                        &[error_text(&e), state_to_string(&spec, s)],
                    );
                }
                _ => {
                    // MP.printError(EC.GENERAL, msg) with msg = e.getMessage()
                    // (in -tool mode MP.getMessage wraps a coded exception's
                    // message in its own STARTMSG/ENDMSG), or LL's text for a
                    // StackOverflowError (whose message is null).
                    mp::print_error(ec::GENERAL, &[init_error_msg(&e)]);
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
                            // DoInitFunctor rethrows the exception through the
                            // frames of the initial predicate being enumerated:
                            // CallStackTool freezes the stack with them (an
                            // error inside an evaluation froze it already).
                            // (A FingerprintException is caught by the functor's
                            // `catch (Throwable)`, rethrown only after the init
                            // states: the frames are gone.)
                            let fp_failed = f
                                .1
                                .as_ref()
                                .is_some_and(|s| state_fingerprint(&spec, &self.m.fp, s).is_err());
                            if f.0.is_stateful() && !fp_failed {
                                crate::eval::callstack::freeze();
                            }
                            replay_failed = true;
                            replay_err = Some(f);
                            Ok(false)
                        }
                    }
                };
                let init_body = java_init_preds(&spec, &init);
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
                    return Ok(Some(Outcome::Error(c)));
                }
            }
            let stack = crate::eval::callstack::take(&spec);
            if replay_failed {
                code = mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
            }
            return Ok(Some(Outcome::Error(code)));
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
        Ok(None)
    }

    fn run_inner(&mut self) -> Result<Outcome, EvalError> {
        let spec = self.m.spec.clone();
        self.update_runtime();
        crate::modules::INITIAL_STATES.store(0, std::sync::atomic::Ordering::Relaxed);
        let recovering = self.ckpt.as_ref().is_some_and(|c| c.from.is_some());
        if recovering {
            // ModelChecker.recover()
            match self.recover() {
                Ok(()) => {}
                Err(RecoverError::Io(e)) => {
                    self.skip_summary = true;
                    return Ok(Outcome::Error(report_io_error(&e)));
                }
                Err(RecoverError::Eval(e)) => {
                    self.skip_summary = true;
                    return Err(e);
                }
            }
        } else if let Some(o) = self.init_phase(&spec)? {
            return Ok(o);
        }
        self.update_runtime();

        // Finished if there is no next-state relation (ModelChecker.modelCheckImpl).
        if self.m.actions.is_empty() {
            if self.queue.is_empty() {
                if let Some(code) = check_post_conditions(&spec) {
                    if let Some(n) = constant_post_condition(&spec) {
                        return Ok(Outcome::Error(report_constant_post_condition(&n)));
                    }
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
        self.bfs_actions = Arc::new(self.m.actions.clone());
        let guards: Vec<Option<LabelGuard>> = self
            .bfs_actions
            .iter()
            .map(|a| label_guard(&self.m.spec, a))
            .collect();
        self.bfs_ctx = Arc::new((
            self.m.spec.clone(),
            self.bfs_actions.clone(),
            Arc::new(guards),
        ));
        self.periodic.next = Some(
            std::time::Instant::now()
                + std::time::Duration::from_millis(
                    crate::checkpoint::test_periodic_ms().unwrap_or(FIRST_PERIODIC_MS),
                ),
        );
        // The workers have their own random generators (the first one runs
        // on this thread); the main thread's is used again afterwards and
        // by the call-stack replay.
        struct MainRand;
        impl Drop for MainRand {
            fn drop(&mut self) {
                crate::modules::unpark_main_rand();
            }
        }
        crate::modules::park_main_rand();
        let main_rand = MainRand;
        if self.workers > 1 {
            if let Some(o) = self.run_workers() {
                return Ok(o);
            }
        } else {
            loop {
                if self.periodic_due() {
                    if let Some(o) = self.do_periodic_work() {
                        return Ok(o);
                    }
                }
                let Some((cur, cur_idx, level, cur_fp)) = self.queue.pop_front() else {
                    break;
                };
                if crate::modules::EXIT_REQUESTED.load(std::sync::atomic::Ordering::Relaxed) {
                    // TLCSet("exit", TRUE): stop exploring (ModelChecker.stop()).
                    self.queue.push_front((cur, cur_idx, level, cur_fp));
                    break;
                }
                runtime().queue.store(
                    self.queue.len() as i64,
                    std::sync::atomic::Ordering::Relaxed,
                );
                if let Some(o) = self.process_state(cur, cur_idx, level, cur_fp)? {
                    return Ok(o);
                }
            }
        }
        drop(main_rand);
        // Always check liveness properties at the end.
        let (depth, distinct, queued) = (self.depth_total(), self.seen_len(), self.queue_len());
        if self.live.is_some() {
            // TLCGet statistics of a POSTCONDITION after a violation.
            self.publish_runtime();
        }
        if let Some(live) = &mut self.live {
            mp::print_message(
                ec::TLC_PROGRESS_STATS,
                &[
                    depth.max(1).to_string(),
                    mp::format(self.stats.generated as i64),
                    mp::format(distinct as i64),
                    mp::format(queued as i64),
                ],
            );
            match crate::debug::without(|| live.final_check()) {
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
            if let Some(n) = constant_post_condition(&spec) {
                return Ok(Outcome::Error(report_constant_post_condition(&n)));
            }
            return Ok(Outcome::Error(code));
        }
        self.report_success();
        Ok(Outcome::Success)
    }

    /// `AbstractChecker.runTLC` with several workers: the workers explore
    /// the states queued by the initial-state computation while this thread
    /// does the periodic work; then their statistics are collected. Returns
    /// the outcome if an error stopped the search.
    fn run_workers(&mut self) -> Option<Outcome> {
        use crate::parallel::{lock, Padded};
        use std::sync::atomic::Ordering::{Relaxed, SeqCst};
        let n = self.workers;
        let mut traces: Vec<Padded<std::sync::Mutex<Vec<TraceRec>>>> = (0..n)
            .map(|_| Padded(std::sync::Mutex::new(Vec::new())))
            .collect();
        // DoInitFunctor: the initial states are written to worker 0's trace.
        traces[0] = Padded(std::sync::Mutex::new(std::mem::take(&mut self.trace)));
        // The other workers' records recovered from a checkpoint.
        for (w, t) in std::mem::take(&mut self.recovered_traces)
            .into_iter()
            .enumerate()
        {
            if w + 1 < n {
                traces[w + 1] = Padded(std::sync::Mutex::new(t));
            }
        }
        let sh = Arc::new(Shared {
            init_generated: self.stats.generated,
            init_distinct: self.seen.len() as u64,
            seen: crate::parallel::FpShards::from_set(std::mem::take(&mut self.seen)),
            traces,
            queue: crate::parallel::StateQueue::new(std::mem::take(&mut self.queue), n),
            counts: (0..n).map(|_| Padded::default()).collect(),
            depth: std::sync::atomic::AtomicU64::new(self.stats.depth),
            done: std::sync::atomic::AtomicBool::new(false),
            err_owner: std::sync::Mutex::new(None),
            err_cv: std::sync::Condvar::new(),
            result: std::sync::Mutex::new(None),
            has_live: self.live.is_some(),
            live_oss: self.live.as_ref().map(|l| l.oss.clone()),
            live: std::sync::Mutex::new(self.live.take()),
            finished: std::sync::Mutex::new(0),
            finished_cv: std::sync::Condvar::new(),
            err_state: std::sync::atomic::AtomicBool::new(false),
        });
        let tlcext = TRACE_CTX.with(|t| t.borrow().is_some());
        let hook = crate::parallel::queue_hook();
        let view = |wid: usize, is_worker: bool| Par {
            sh: sh.clone(),
            wid,
            out: Vec::new(),
            claimed: std::cell::Cell::new(false),
            tick: std::cell::Cell::new(0),
            is_worker,
            fp_pinned: std::cell::Cell::new(false),
            trace_buf: Vec::new(),
            trace_base: crate::parallel::lock(&sh.traces[wid].0).len() as u64,
            tlcext,
            hook: hook.clone(),
        };
        self.par = Some(view(0, false));
        TRACE_CTX.with(|t| {
            if let Some(t) = t.borrow_mut().as_mut() {
                t.shared = Some(sh.clone());
            }
        });
        let ctx = mp::ThreadCtx::current();
        let mut periodic_outcome = None;
        let mut results: Vec<std::thread::Result<Stats>> = Vec::with_capacity(n);
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(n);
            // ModelChecker: create all the workers, then start them (a
            // worker started while the next one is still being set up would
            // explore alone).
            let mut workers = Vec::with_capacity(n);
            for w in 0..n {
                let mut wk = Checker::new(self.m.clone());
                wk.workers = n;
                wk.bfs_actions = self.bfs_actions.clone();
                wk.bfs_ctx = Arc::new((
                    wk.m.spec.clone(),
                    wk.bfs_actions.clone(),
                    self.bfs_ctx.2.clone(),
                ));
                wk.pick = self.pick.clone();
                wk.par = Some(view(w, true));
                wk.has_trace_ctx = tlcext;
                let ctx = ctx.clone();
                let sh = sh.clone();
                let trace_ctx = tlcext.then(|| TraceCtx {
                    spec: self.m.spec.clone(),
                    init: self.m.init.clone(),
                    actions: self.m.actions.clone(),
                    fp: self.m.fp.clone(),
                    recs: vec![],
                    shared: Some(sh.clone()),
                    cur: None,
                    pick: self.pick.clone(),
                });
                workers.push((w, wk, ctx, sh, trace_ctx));
            }
            for (w, mut wk, ctx, sh, trace_ctx) in workers {
                let queue_sh = sh.clone();
                let h = std::thread::Builder::new()
                    .name(format!("TLCWorkerThread-{:03}", w))
                    .stack_size(WORKER_STACK)
                    .spawn_scoped(scope, move || {
                        // Also on unwinding: stop the other workers and
                        // count this one as terminated.
                        struct Done(Arc<Shared>);
                        impl Drop for Done {
                            fn drop(&mut self) {
                                self.0.queue.finish_all();
                                *lock(&self.0.finished) += 1;
                                self.0.finished_cv.notify_all();
                            }
                        }
                        let _done = Done(sh);
                        ctx.install();
                        crate::modules::set_worker_id(Some(w));
                        TRACE_CTX.with(|t| *t.borrow_mut() = trace_ctx);
                        if w == 0 && crate::debug::configured() {
                            // ModelChecker: worker 0 runs with DebugTool, the
                            // others with tool.noDebug().
                            crate::debug::activate();
                        }
                        wk.worker_loop();
                        if w == 0 {
                            crate::debug::deactivate();
                        }
                        TRACE_CTX.with(|t| *t.borrow_mut() = None);
                        wk.stats
                    })
                    .unwrap_or_else(|e| {
                        // The started workers wait for this one (StateQueue::start).
                        queue_sh.queue.finish_all();
                        panic!("failed to start a TLC worker thread: {e:?}")
                    });
                handles.push(h);
            }
            // runTLC: periodic work (progress, liveness) until the workers
            // are done.
            loop {
                let next = self.periodic.next.unwrap_or_else(std::time::Instant::now);
                {
                    let mut f = lock(&sh.finished);
                    while *f < n {
                        let now = std::time::Instant::now();
                        if now >= next {
                            break;
                        }
                        f = sh
                            .finished_cv
                            .wait_timeout(f, next - now)
                            .unwrap_or_else(|e| e.into_inner())
                            .0;
                    }
                    if *f >= n {
                        break;
                    }
                }
                if let Some(o) = self.do_periodic_work() {
                    // A liveness violation on the partial graph: stop.
                    sh.done.store(true, SeqCst);
                    sh.queue.finish_all();
                    periodic_outcome = Some(o);
                    break;
                }
                let now = std::time::Instant::now();
                if self.periodic.next.is_none_or(|t| t <= now) {
                    self.periodic.next = Some(
                        now + std::time::Duration::from_millis(
                            crate::checkpoint::test_periodic_ms().unwrap_or(PROGRESS_INTERVAL_MS),
                        ),
                    );
                }
            }
            for h in handles {
                results.push(h.join());
            }
        });
        // Collect the workers' statistics (ModelChecker.getStatesGenerated,
        // printSummary's aggregated out-degree).
        for r in results {
            match r {
                Ok(st) => {
                    self.stats.generated += st.generated;
                    for (i, &v) in st.outdegree_small.iter().enumerate() {
                        self.stats.outdegree_small[i] += v;
                    }
                }
                Err(p) => std::panic::resume_unwind(p),
            }
        }
        self.stats.depth = self.stats.depth.max(sh.depth.load(Relaxed));
        if sh.err_state.load(SeqCst) {
            self.err_state.set(true);
        }
        self.live = lock(&sh.live).take();
        self.update_runtime_shared();
        if let Some(o) = periodic_outcome {
            return Some(o);
        }
        let err = lock(&sh.result).take();
        err.map(|e| {
            self.summary_as_success |= e.summary_as_success;
            self.skip_summary |= e.skip_summary;
            e.outcome
        })
    }

    /// `Worker.run`: explore states from the shared queue until the search
    /// is finished or stopped.
    fn worker_loop(&mut self) {
        let (sh, wid) = {
            let p = self.par.as_ref().expect("worker without shared state");
            (p.sh.clone(), p.wid)
        };
        // States taken from the queue in batches (fewer lock round trips).
        let mut inbox: std::collections::VecDeque<QItem> = std::collections::VecDeque::new();
        // Successors of the last batch were enqueued early (see below).
        let mut flushed = false;
        let mut started = false;
        // A test's QueueHook: one state per sDequeue() (see enqueue).
        let hook = self.par.as_ref().and_then(|p| p.hook.clone());
        let batch = if hook.is_some() { 1 } else { DEQUEUE_BATCH };
        'outer: loop {
            self.flush_traces();
            if let Some(h) = &hook {
                h.s_dequeue();
            }
            let got = if !started {
                started = true;
                sh.queue.start(wid == 0, batch, &mut inbox)
            } else if let Some(p) = &mut self.par {
                p.sh.queue.exchange_batch(&mut p.out, flushed, batch, &mut inbox)
            } else {
                sh.queue.dequeue_batch(batch, &mut inbox)
            };
            flushed = false;
            if !got {
                break;
            }
            // Hold one `FpShards` pin across the whole batch (unpinned before the
            // next blocking `dequeue_batch` so retired tables can be reclaimed).
            let _fp_pin = crate::fpset::pin();
            if let Some(p) = self.par.as_ref() {
                p.fp_pinned.set(true);
            }
            let mut stop_outer = false;
            while !inbox.is_empty() {
                if crate::modules::EXIT_REQUESTED.load(std::sync::atomic::Ordering::Relaxed) {
                    // TLCSet("exit", TRUE): ModelChecker.stop() -> finishAll.
                    sh.queue.finish_all();
                    stop_outer = true;
                    break;
                }
                let (cur, cur_idx, level, cur_fp) = inbox.pop_front().expect("non-empty inbox");
                let r = self.process_state(cur, cur_idx, level, cur_fp);
                // Flush a full buffer, or right away while another worker
                // waits for states (Java enqueues every successor at once).
                if self.par.as_ref().is_some_and(|p| {
                    p.out.len() >= DEQUEUE_BATCH
                        || (!p.out.is_empty() && p.sh.queue.has_waiting())
                }) {
                    self.flush_successors();
                    flushed = true;
                }
                let outcome = match r {
                    Ok(None) => continue,
                    Ok(Some(o)) => o,
                    Err(e) => {
                        if self.claim_error() {
                            report_failure(&e);
                            Outcome::Error(e.code.unwrap_or(ec::GENERAL))
                        } else {
                            LOST
                        }
                    }
                };
                if self.par.as_ref().is_some_and(|p| p.claimed.get()) {
                    *crate::parallel::lock(&sh.result) = Some(ParError {
                        outcome,
                        summary_as_success: self.summary_as_success,
                        skip_summary: self.skip_summary,
                    });
                }
                stop_outer = true;
                break;
            }
            if let Some(p) = self.par.as_ref() {
                p.fp_pinned.set(false);
            }
            drop(_fp_pin);
            if stop_outer {
                break 'outer;
            }
        }
        // Unexplored states go back to the queue ("states left on queue").
        self.flush_successors();
        sh.queue.push_front_all(&mut inbox);
        sh.counts[wid]
            .0
            .generated
            .store(self.stats.generated, std::sync::atomic::Ordering::Relaxed);
        sh.queue.finish_all();
        sh.unlock_errors(wid);
    }

    /// `Worker.run` for one state taken from the queue: generate and check
    /// its successors, check deadlock, and add it to the behavior graph.
    /// Returns the outcome if exploration stops.
    fn process_state(
        &mut self,
        cur: VArc<Vec<Value>>,
        cur_idx: u64,
        level: u32,
        cur_fp: u64,
    ) -> Result<Option<Outcome>, EvalError> {
        let c = self.bfs_ctx.clone();
        self.process_state0(&c.0, &c.1, &c.2, cur, cur_idx, level, cur_fp)
    }

    fn process_state0(
        &mut self,
        spec: &Arc<Spec>,
        actions: &[Action],
        guards: &[Option<LabelGuard>],
        cur: VArc<Vec<Value>>,
        cur_idx: u64,
        level: u32,
        cur_fp: u64,
    ) -> Result<Option<Outcome>, EvalError> {
        self.parent_fp.reset();
        // Worker.run: setCurrentState(curState) (identity: the trace index).
        crate::modules::set_current_state(Some(crate::modules::CurState {
            fp: cur_fp,
            id: cur_idx,
        }));
        if self.has_trace_ctx {
            trace_set_cur(Some((cur_idx, true)));
        }
        crate::eval::ThreadLevel.store(level as i64, std::sync::atomic::Ordering::Relaxed);
        let pre = self.stats.generated;
        let mut unseen_succ: u32 = 0;
        let mut live_set = if self.has_live() {
            Some(crate::liveness::SetOfStates::new(self.live_multiplier * 16))
        } else {
            None
        };
        // DebugTool.getNextStates(functor, state): the next-states frame.
        let _next_frame = if crate::debug::attached() {
            let snap = Arc::new(crate::debug::Snap {
                vals: Arc::new(if crate::debug::need_states() {
                    cur.iter().cloned().map(Some).collect()
                } else {
                    vec![]
                }),
                level: level as i64,
                // An initial state has the initial predicate's action.
                action: if level == 1 {
                    crate::debug::init_act_info()
                } else {
                    None
                },
                pred: None,
            });
            crate::debug::set_current(Some(snap.clone()));
            Some(crate::debug::next_states_begin(&snap))
        } else {
            None
        };
        // Label guards skip actions only when nothing observes their evaluation.
        let prefilter = HOOKS.load(std::sync::atomic::Ordering::Relaxed) == 0
            && !crate::coverage::on()
            && !self.dump
            && !crate::debug::attached();
        for (ai, action) in actions.iter().enumerate() {
            if prefilter {
                if let Some(Some(g)) = guards.get(ai) {
                    if guard_false(g, &cur) {
                        continue;
                    }
                }
            }
            if crate::debug::attached() {
                // DebugTool.getNextStates(functor, state, action): mode
                // Action, the successor's action set eagerly.
                crate::debug::set_mode(crate::debug::Mode::Action);
                crate::debug::set_action(Some(action_info(spec, action)));
            }
            let mut stop: Option<Outcome> = None;
            let mut perr: Option<EvalError> = None;
            let mut extra = 0u64;
            let unsat = self.dump && crate::dump::constrained();
            if unsat {
                self.install_unsatisfied_dump(cur_idx, level, ai);
            }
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
                    crate::coverage::with_model(|m| m.actions[ai]).unwrap_or(crate::coverage::NONE)
                } else {
                    crate::coverage::NONE
                };
                let r = crate::coverage::with_cur(root, || {
                    crate::enumerate::next_states_counted(
                        spec,
                        &action.ir,
                        &action.env,
                        &cur,
                        &mut sink,
                        &mut extra,
                    )
                });
                r
            };
            if unsat {
                crate::enumerate::set_unsatisfied_hook(None);
            }
            // Tool.getNextStates (OPCODE_cdot) counts intermediate states
            // as generated before the composed successors are processed.
            self.stats.generated += extra;
            if perr.is_some() || stop.is_some() || r.is_err() {
                // Worker.run: an exception out of getNextStates (a failed or
                // violated check of a successor is thrown as a
                // WrappingRuntimeException) goes to doNextFailed, which
                // returns normally, so the worker still records this
                // state's outdegree sample (ModelChecker prints it when the
                // call-stack replay does not fail).
                self.stats.record_outdegree(unseen_succ);
            }
            if let Some(e) = perr {
                if e.is_stack_overflow() {
                    // A StackOverflowError is no Exception: Worker.addElement
                    // does not wrap it (with succState), so Worker.run passes
                    // it to doNextFailed(curState, null, e).
                    self.fp_failed = false;
                    self.err_succ = None;
                    return self
                        .next_failed_live(&cur, cur_idx, e, false, live_set)
                        .map(Some);
                }
                if std::mem::take(&mut self.fp_failed) {
                    // Worker: a successor could not be fingerprinted.
                    return self
                        .next_failed_inner(&cur, cur_idx, e, true, None, live_set)
                        .map(Some);
                }
                if let Some(succ) = self.err_succ.take() {
                    // Worker.addElement: a (action) constraint failed on succ.
                    return self
                        .next_failed_inner(&cur, cur_idx, e, false, Some(succ), live_set)
                        .map(Some);
                }
                return Err(e);
            }
            if let Some(o) = stop {
                if let Some(code) = self.replay_code.take() {
                    return self
                        .after_next_failed(&cur, cur_idx, code, live_set)
                        .map(Some);
                }
                return Ok(Some(o));
            }
            if let Err(e) = r {
                let deadlocked = self.m.check_deadlock && pre == self.stats.generated;
                return self
                    .next_failed_live(&cur, cur_idx, e, deadlocked, live_set)
                    .map(Some);
            }
        }
        // popNextStatesFrame (DebugTool.getNextStates' finally block).
        drop(_next_frame);
        if self.m.check_deadlock && pre == self.stats.generated {
            if !self.claim_set_err(cur_idx, &cur[..], None) {
                return Ok(Some(LOST));
            }
            mp::print_error(ec::TLC_DEADLOCK_REACHED, &[]);
            self.print_trace(cur_idx, &cur[..], None)?;
            self.do_post_condition(cur_idx, &cur[..], None, true);
            return Ok(Some(Outcome::Error(ec::TLC_DEADLOCK_REACHED)));
        }
        // Finally, add the state to the behavior graph (Worker.doNextCheckLiveness).
        if let Some(mut ls) = live_set {
            ls.put(cur_fp, cur.clone());
            if self.dump {
                crate::dump::write_stuttering(spec, &cur, cur_fp, level);
            }
            let ls_cap = ls.capacity();
            let items = ls.into_items();
            if has_post_conditions() {
                // A violation found here runs the POSTCONDITIONs: TLCGet
                // statistics include cur's successors (Worker.statesGenerated).
                self.publish_runtime();
            }
            let r = if let Some(oss) = self.par.as_ref().and_then(|p| p.sh.live_oss.clone()) {
                // Evaluate read-only liveness predicates lock-free across workers,
                // then acquire `sh.live` only for the in-memory graph insertion.
                match crate::debug::without(|| {
                    crate::liveness::prepare_next_state(spec, &oss, &cur, &items)
                }) {
                    Ok(prepared) => self
                        .with_live(|l| {
                            l.insert_prepared_next_state(&cur, cur_fp, &items, &prepared)
                        })
                        .unwrap_or(Ok(false)),
                    Err(e) => Err(e),
                }
            } else {
                self.with_live(|l| l.add_next_state(&cur, cur_fp, &items))
                    .unwrap_or(Ok(false))
            };
            match r {
                Ok(false) => {}
                Ok(true) => {
                    // AddAndCheckLiveCheck reported a violation.
                    if !self.claim_error() {
                        return Ok(Some(LOST));
                    }
                    return Ok(Some(Outcome::Error(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR)));
                }
                Err(e) => {
                    // Worker.doNextCheckLiveness: synchronized (tlc), only
                    // the first such error is reported.
                    if !self.claim_error() {
                        return Ok(Some(LOST));
                    }
                    // Re-run with CallStackTool; if that records a call stack
                    // it is printed and ModelChecker skips its own replay.
                    crate::eval::callstack::start();
                    let _ = self.with_live(|l| l.add_next_state(&cur, cur_fp, &items));
                    let had_stack = crate::eval::callstack::has_stack();
                    let stack = crate::eval::callstack::take(spec);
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
                    self.print_trace(cur_idx, &cur[..], None)?;
                    // doNextFailed returns normally: Worker.run still
                    // records this state's outdegree sample.
                    self.stats.record_outdegree(unseen_succ);
                    return Ok(Some(Outcome::Error(code)));
                }
            }
            if ls_cap > self.live_multiplier * 16 {
                self.live_multiplier += 1;
            }
        }
        self.stats.record_outdegree(unseen_succ);
        self.update_runtime();
        Ok(None)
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
        let s = VArc::new(s);
        let mut seen = false;
        if in_model {
            let fp = self.fingerprint(&s).map_err(|e| fail(e, &s))?;
            seen = !self.seen.insert(fp);
            if !seen {
                runtime()
                    .distinct
                    .store(self.seen.len() as i64, std::sync::atomic::Ordering::Relaxed);
            }
            if !seen && !replay {
                let idx = self.trace.len() as u64;
                self.trace.push(TraceRec {
                    parent: u64::MAX,
                    fp,
                });
                trace_push(u64::MAX, fp);
                if self.dump {
                    crate::dump::write_init(&spec, &s, fp, 1);
                }
                self.stats.depth = self.stats.depth.max(1);
                if idx < IMMORTAL_INIT_STATES {
                    // Their values stay in every successor until changed, on all workers.
                    for v in s.iter() {
                        v.make_immortal();
                    }
                    VArc::make_immortal(&s);
                }
                self.queue.push_back((s.clone(), idx, 1, fp));
                if let Some(live) = self.live.as_mut() {
                    // DoInitFunctor: an exception of liveCheck.addInitState is
                    // the initial state's failure (TLC_INITIAL_STATE, replay).
                    if let Err(e) = crate::debug::without(|| live.add_init_state(&s, fp)) {
                        return Err(fail(e, &s));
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
            // DebugTool.isValid(Action, state): state level.
            crate::debug::set_mode(crate::debug::Mode::State);
            let ok = self
                .holds_cov(root, inv, ienv, &s, None)
                .map_err(|e| fail(e, &s))?;
            if !ok {
                let shown = eval_alias_initial(&spec, &s);
                mp::print_error(
                    ec::TLC_INVARIANT_VIOLATED_INITIAL,
                    &[name.clone(), shown_to_string(&spec, &shown, None)],
                );
                if !cont {
                    self.init_err = Some(s.clone());
                    return Ok(Some(Outcome::Error(ec::TLC_INVARIANT_VIOLATED_INITIAL)));
                }
            }
        }
        for (ii, (name, p, penv)) in self.m.implied_inits.iter().enumerate() {
            let root = cov_root(|m| m.implied_inits.get(ii).copied());
            crate::debug::set_mode(crate::debug::Mode::State);
            let ok = self
                .holds_cov(root, p, penv, &s, None)
                .map_err(|e| fail(e, &s))?;
            if !ok {
                let shown = eval_alias_initial(&spec, &s);
                mp::print_error(
                    ec::TLC_PROPERTY_VIOLATED_INITIAL,
                    &[name.clone(), shown_to_string(&spec, &shown, None)],
                );
                self.init_err = Some(s.clone());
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
        cur: &VArc<Vec<Value>>,
        cur_idx: u64,
        level: u32,
        unseen_succ: &mut u32,
        live_set: &mut Option<crate::liveness::SetOfStates>,
    ) -> VResult<Option<Outcome>> {
        use std::sync::atomic::Ordering::Relaxed;
        crate::eval::ThreadLevel.store(level as i64 + 1, Relaxed);
        if self.has_trace_ctx {
            trace_set_cur(Some((cur_idx, false)));
        }
        let r = if crate::coverage::on() {
            crate::coverage::with_cur(crate::coverage::NONE, || {
                self.add_successor_inner(st, ai, cur, cur_idx, level, unseen_succ, live_set)
            })
        } else {
            self.add_successor_inner(st, ai, cur, cur_idx, level, unseen_succ, live_set)
        };
        if self.has_trace_ctx {
            trace_set_cur(Some((cur_idx, true)));
        }
        crate::eval::ThreadLevel.store(level as i64, Relaxed);
        r
    }

    #[allow(clippy::too_many_arguments)]
    fn add_successor_inner(
        &mut self,
        st: &[Option<Value>],
        ai: usize,
        cur: &VArc<Vec<Value>>,
        cur_idx: u64,
        level: u32,
        unseen_succ: &mut u32,
        live_set: &mut Option<crate::liveness::SetOfStates>,
    ) -> VResult<Option<Outcome>> {
        // No clones of shared Arcs (spec, IR) per successor: with several
        // workers their reference counts are contended.
        let action_root = cov_root(|m| m.actions.get(ai).copied());
        if let Some(r) = action_root {
            crate::coverage::inc(r);
        }
        self.stats.generated += 1;
        let borrowed = match Borrowed::new(st) {
            Some(b) => b,
            None => {
                if !self.claim_error() {
                    return Ok(Some(LOST));
                }
                let spec = self.m.spec.clone();
                let actions = &self.m.actions;
                let action = actions[ai].clone();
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
                self.print_trace_partial(cur_idx, &cur[..], st, &action.location(&spec))?;
                return Ok(Some(Outcome::Error(
                    ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT,
                )));
            }
        };
        let s: &[Value] = borrowed.get();
        if crate::debug::need_states() {
            // Worker.addElement: succState.setPredecessor(curState).setAction(action).
            crate::debug::set_successor(Some(Arc::new(crate::debug::Snap {
                vals: Arc::new(s.iter().cloned().map(Some).collect()),
                level: level as i64 + 1,
                action: Some(action_info(&self.m.spec, &self.m.actions[ai])),
                pred: crate::debug::current(),
            })));
        }
        let in_model = if self.m.constraints.is_empty()
            && self.m.action_constraints.is_empty()
            && !HAS_POSSIBLE.load(std::sync::atomic::Ordering::Relaxed)
        {
            true
        } else {
            match self.in_model(&s).and_then(|b| {
                // isInActions(curState, succState): TLCGet("level") is curState's.
                Ok(b && self.at_level(level, |me| me.in_actions(cur, &s))?)
            }) {
                Ok(b) => b,
                Err(e) => {
                    self.err_succ = Some(s.to_vec());
                    return Err(e);
                }
            }
        };
        if !in_model && self.dump && crate::dump::constrained() {
            if let Err(e) = self.dump_not_in_model(cur, cur_idx, level, s, ai) {
                self.err_succ = Some(s.to_vec());
                return Err(e);
            }
        }
        let mut unseen = true;
        let mut fp = 0;
        // The successor, copied out of the generator's slots only if it is kept.
        let mut owned: Option<VArc<Vec<Value>>> = None;
        if in_model {
            fp = match self.succ_fingerprint(cur, s) {
                Ok(fp) => fp,
                Err(e) => {
                    self.fp_failed = true;
                    return Err(e);
                }
            };
            // A state marked explored by TLCExt!PickSuccessor is already in
            // Java's fingerprint set.
            unseen = self.seen_insert(fp) && !self.pick.contains(fp);
            if unseen || live_set.is_some() {
                owned = Some(VArc::new(s.to_vec()));
            }
            if self.dump {
                self.dump_edge(cur_idx, level, &s, fp, !unseen, ai);
            }
            if unseen {
                if let Some(r) = action_root {
                    crate::coverage::inc_secondary(r, 1);
                }
            }
            if let (Some(ls), Some(o)) = (live_set.as_mut(), owned.as_ref()) {
                ls.put(fp, o.clone());
            }
            // Worker.isSeenState under MC_DEBUG: setOfStates.put(fp, succState),
            // the successors the debugger's next-states frame shows.
            if crate::debug::need_states() {
                crate::debug::state_added(Arc::new(crate::debug::Snap {
                    vals: Arc::new(s.iter().cloned().map(Some).collect()),
                    level: level as i64 + 1,
                    action: Some(action_info(&self.m.spec, &self.m.actions[ai])),
                    pred: crate::debug::current(),
                }));
            }
        }
        let mut succ_idx = u64::MAX;
        if unseen && in_model {
            succ_idx = self.trace_add(cur_idx, fp);
            if self.has_trace_ctx {
                trace_push(cur_idx, fp);
                trace_set_cur(Some((succ_idx, true)));
            }
            self.note_depth(level as u64 + 1);
            *unseen_succ += 1;
        }
        if unseen {
            for (ii, (name, inv, ienv)) in self.m.invariants.iter().enumerate() {
                let root = cov_root(|m| m.invariants.get(ii).copied());
                // DebugTool.isValid(Action, state): state level.
                crate::debug::set_mode(crate::debug::Mode::State);
                let ok = match self.holds_cov(root, inv, ienv, &s, None) {
                    Ok(b) => b,
                    Err(e) => {
                        if e.is_stack_overflow() {
                            // Not caught by doNextCheckInvariants' `catch
                            // (Exception e)`.
                            return Err(e);
                        }
                        // ModelChecker.doNextEvalFailed
                        if !self.claim_error() {
                            return Ok(Some(LOST));
                        }
                        mp::print_error(
                            ec::TLC_INVARIANT_EVALUATION_FAILED,
                            &[name.clone(), error_text(&e)],
                        );
                        self.print_trace(cur_idx, &cur[..], Some(&s))?;
                        // doNextEvalFailed keeps the call stack: replay.
                        self.replay_code = Some(ec::TLC_INVARIANT_EVALUATION_FAILED);
                        return Ok(Some(Outcome::Error(ec::TLC_INVARIANT_EVALUATION_FAILED)));
                    }
                };
                if !ok {
                    let cont = features().cont;
                    if cont {
                        self.lock_errors();
                    } else if !self.claim_set_err(
                        cur_idx,
                        &cur[..],
                        Some((&s, in_model.then_some(succ_idx))),
                    ) {
                        return Ok(Some(LOST));
                    }
                    mp::print_error(
                        ec::TLC_INVARIANT_VIOLATED_BEHAVIOR,
                        std::slice::from_ref(name),
                    );
                    if cont {
                        // -continue: print the trace and go on (Worker.doNextCheckInvariants).
                        let r = self.print_trace(cur_idx, &cur[..], Some(&s));
                        self.unlock_errors();
                        r?;
                        break;
                    }
                    if in_model {
                        // ModelChecker.printTraceAndStop: trace.printTrace(curState,
                        // succState), which does not recreate an initial curState
                        // (whose recreation can differ, e.g. if ASSUMEs drew
                        // random numbers before the initial states were computed).
                        self.print_trace(cur_idx, &cur[..], Some(&s))?;
                        self.do_post_condition(cur_idx, &cur[..], Some((&s, Some(succ_idx))), true);
                    } else {
                        self.print_trace(cur_idx, &cur[..], Some(&s))?;
                        self.do_post_condition(cur_idx, &cur[..], Some((&s, None)), true);
                    }
                    // Unlike simulation, Java's DebugTool does not mark an
                    // invariant-violated frame here (checked against Java).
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
                    if e.is_stack_overflow() {
                        return Err(e);
                    }
                    if !self.claim_error() {
                        return Ok(Some(LOST));
                    }
                    mp::print_error(
                        ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED,
                        &[name.clone(), error_text(&e)],
                    );
                    self.print_trace(cur_idx, &cur[..], Some(&s))?;
                    self.replay_code = Some(ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED);
                    return Ok(Some(Outcome::Error(
                        ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED,
                    )));
                }
            };
            if !ok {
                let cont = features().cont;
                if cont {
                    self.lock_errors();
                } else if !self.claim_set_err(
                    cur_idx,
                    &cur[..],
                    Some((&s, (unseen && in_model).then_some(succ_idx))),
                ) {
                    return Ok(Some(LOST));
                }
                mp::print_error(
                    ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR,
                    std::slice::from_ref(name),
                );
                if cont {
                    let r = self.print_trace(cur_idx, &cur[..], Some(&s));
                    self.unlock_errors();
                    r?;
                    break;
                }
                if unseen && in_model {
                    // trace.printTrace(curState, succState) (see above).
                    self.print_trace(cur_idx, &cur[..], Some(&s))?;
                    self.do_post_condition(cur_idx, &cur[..], Some((&s, Some(succ_idx))), true);
                } else {
                    self.print_trace(cur_idx, &cur[..], Some(&s))?;
                    self.do_post_condition(cur_idx, &cur[..], Some((&s, None)), true);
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
            self.enqueue((owned.expect("a new state is kept"), succ_idx, level + 1, fp));
        }
        Ok(None)
    }

    /// `ModelChecker.doNextFailed` for a failed next-state evaluation; `live_set`
    /// holds the successors collected so far for liveness checking.
    /// `deadlocked`: no successor was generated before the failure (and
    /// deadlocks are checked).
    fn next_failed_live(
        &mut self,
        cur: &[Value],
        cur_idx: u64,
        e: EvalError,
        deadlocked: bool,
        live_set: Option<crate::liveness::SetOfStates>,
    ) -> Result<Outcome, EvalError> {
        // ModelChecker.doNextFailed
        if !self.claim_error() {
            return Ok(LOST);
        }
        let code = e.code.unwrap_or(ec::GENERAL);
        report_failure(&e);
        self.print_trace(cur_idx, cur, None)?;
        if e.is_stack_overflow() {
            // doNextFailed: a StackOverflowError is kept (setErrState with
            // keepCallStack = false), so there is no CallStackTool replay.
            return Ok(Outcome::Error(code));
        }
        if deadlocked {
            // Worker.run then finds no successor: doNextSetErr(curState, null,
            // .., TLC_DEADLOCK_REACHED) reports nothing (the error state is
            // set) but runs doPostCondition (isConsole false).
            self.do_post_condition(cur_idx, cur, None, false);
        }
        self.after_next_failed(cur, cur_idx, code, live_set)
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
        // ModelChecker.doNextFailed: synchronized (this) { if (setErrState(..)) ... }
        if !self.claim_error() {
            return Ok(LOST);
        }
        let code = e.code.unwrap_or(ec::GENERAL);
        report_failure(&e);
        self.print_trace(cur_idx, &cur[..], succ.as_deref())?;
        if fp_succ {
            report_failure(&e);
        }
        if e.is_stack_overflow() {
            // doNextFailed: a StackOverflowError is kept (setErrState with
            // keepCallStack = false), so there is no CallStackTool replay.
            return Ok(Outcome::Error(code));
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
        if let (Some(mut ls), true) = (live_set, self.has_live()) {
            let cur_fp = self.trace_rec(cur_idx).fp;
            let cur_st = VArc::new(cur.to_vec());
            ls.put(cur_fp, cur_st.clone());
            let items = ls.items();
            if self
                .with_live(|l| l.add_next_state(&cur_st, cur_fp, &items))
                .is_some_and(|r| r.is_err())
            {
                let spec = self.m.spec.clone();
                crate::eval::callstack::start();
                let _ = self.with_live(|l| l.add_next_state(&cur_st, cur_fp, &items));
                let had_stack = crate::eval::callstack::has_stack();
                let stack = crate::eval::callstack::take(&spec);
                // Under CallStackTool a failure inside a method of a value
                // with a source is a FingerprintException, which
                // doNextCheckLiveness does not catch (only EvalException |
                // TLCRuntimeException): it escapes to Worker.run, nothing is
                // printed, and keepCallStack stays set, so ModelChecker
                // replays the step below.
                let fingerprint_exc = !crate::eval::fpsrc::take_frames().is_empty();
                if had_stack && !fingerprint_exc {
                    mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
                    return Ok(Outcome::Error(code));
                }
            }
        }
        // ModelChecker: re-run the failing step with CallStackTool and report
        // the nested expressions (TLC_NESTED_EXPRESSION). The main thread
        // does this, with its random generator (no current state).
        crate::modules::with_main_rand(|| self.replay_next(cur, cur_idx, code))
    }

    /// The `CallStackTool` replay of `ModelChecker.doNext` on `cur` (see
    /// [`Self::after_next_failed`]).
    fn replay_next(
        &mut self,
        cur: &[Value],
        cur_idx: u64,
        code: i32,
    ) -> Result<Outcome, EvalError> {
        let spec = self.m.spec.clone();
        let fp64 = self.m.fp.clone();
        crate::eval::callstack::start();
        let mut failed: Option<EvalError> = None;
        let mut fp_state: Option<(Vec<Value>, EvalError)> = None;
        let actions = self.m.actions.clone();
        'actions: for ai in 0..actions.len() {
            // ModelChecker.doNext: the successors of an action are computed
            // first; constraints and fingerprints are evaluated afterwards
            // (with only their own frames on the call stack). With coverage,
            // the replay counts like the search (the CallStackTool shares
            // the cost model).
            let mut succs: Vec<Vec<Value>> = vec![];
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                if let Some(s) = complete(st) {
                    succs.push(s);
                }
                Ok(true)
            };
            if let Err(re) = recon_next_states(&spec, &actions, ai, cur, &mut sink) {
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
                let mut succ_idx = u64::MAX;
                let mut succ_fp = 0;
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
                    unseen = self.seen_insert(fp);
                    succ_fp = fp;
                    if unseen {
                        succ_idx = self.trace_add(cur_idx, fp);
                        trace_push(cur_idx, fp);
                    }
                }
                // ModelChecker.doNextCheckInvariants / doNextCheckImplied: an
                // evaluation failure ends the replay with that exception; a
                // violation ends it silently (the error state is already set).
                if unseen {
                    for (ii, (_, inv, ienv)) in self.m.invariants.iter().enumerate() {
                        let root = cov_root(|m| m.invariants.get(ii).copied());
                        match self.holds_cov(root, inv, ienv, &s, None) {
                            Ok(true) => {}
                            Ok(false) => break 'actions,
                            Err(re) => {
                                failed = Some(re);
                                break 'actions;
                            }
                        }
                    }
                }
                for (ii, (_, act, aenv)) in self.m.implied_actions.iter().enumerate() {
                    let root = cov_root(|m| m.implied_actions.get(ii).copied());
                    match self.holds_cov(root, act, aenv, cur, Some(&s)) {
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
                    self.enqueue((VArc::new(s), succ_idx, level as u32 + 1, succ_fp));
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
        let distinct = self.seen_len() as f64;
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
            let mut fps: Vec<u64> = match &self.par {
                None => self.seen.iter().copied().collect(),
                Some(p) => p.sh.seen.all(),
            };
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

    /// `printProgresStats(startTime, true)`: in -tool mode the summary
    /// repeats the last statistics as a progress line (for the Toolbox),
    /// with rates over the whole run.
    #[cold]
    fn print_final_progress(&self) {
        let factor = crate::driver::run_start().elapsed().as_millis() as f64 / 60_000.0;
        let generated = self.stats.generated;
        let distinct = self.seen_len();
        mp::print_message(
            ec::TLC_PROGRESS_STATS,
            &[
                self.depth_total().max(1).to_string(),
                mp::format(generated as i64),
                mp::format(distinct as i64),
                mp::format(self.queue_len() as i64),
                mp::format((generated as f64 / factor) as i64),
                mp::format((distinct as f64 / factor) as i64),
            ],
        );
    }

    fn print_summary(&self, success: bool) {
        crate::coverage::report_now();
        if mp::is_tool() {
            self.print_final_progress();
        }
        mp::print_message(
            ec::TLC_STATS,
            &[
                self.stats.generated.to_string(),
                self.seen_len().to_string(),
                self.queue_len().to_string(),
            ],
        );
        mp::print_message(
            ec::TLC_SEARCH_DEPTH,
            &[if self.stats.generated == 0 {
                "0".into()
            } else {
                self.depth_total().max(1).to_string()
            }],
        );
        if success {
            let obs: u64 = self.stats.outdegree_iter().map(|(_, v)| v).sum();
            if obs > 0 {
                let min = self.stats.outdegree_iter().next().unwrap().0;
                let max = self.stats.outdegree_iter().last().unwrap().0;
                let sum: u64 = self.stats.outdegree_iter().map(|(k, v)| k as u64 * v).sum();
                let mean = sum as f64 / obs as f64;
                let pos = (obs as f64 * 0.95) as u64;
                let mut cnt = 0;
                let mut p95 = 0;
                for (k, v) in self.stats.outdegree_iter() {
                    cnt += v;
                    if cnt > pos {
                        p95 = k;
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

    /// The fingerprints of the path to trace record `idx` (initial state first).
    fn path_fps(&self, idx: u64) -> Vec<u64> {
        let mut fps = vec![];
        let mut cur = idx;
        loop {
            let r = self.trace_rec(cur);
            fps.push(r.fp);
            if r.parent == u64::MAX {
                break;
            }
            cur = r.parent;
        }
        fps.reverse();
        fps
    }

    /// `printTrace(s1, s2)` with an incompletely specified successor `s2`.
    fn print_trace_partial(
        &self,
        idx: u64,
        s1: &[Value],
        st: &[Option<Value>],
        info: &str,
    ) -> VResult<()> {
        let fps = self.path_fps(idx);
        let cur = crate::modules::CurState {
            fp: *fps.last().unwrap(),
            id: idx,
        };
        print_trace_java(&self.m, &fps, Some((s1, cur)), TraceSucc::Partial(st, info))
    }

    /// `ConcurrentTLCTrace.printTrace(s1, s2)`: the path to trace record
    /// `idx` (s1, the state object being explored), optionally followed by
    /// the successor `extra` (s2).
    fn print_trace(&self, idx: u64, s1: &[Value], extra: Option<&[Value]>) -> VResult<()> {
        let fps = self.path_fps(idx);
        let cur = crate::modules::CurState {
            fp: *fps.last().unwrap(),
            id: idx,
        };
        let succ = match extra {
            Some(s) => TraceSucc::Full(s),
            None => TraceSucc::None,
        };
        print_trace_java(&self.m, &fps, Some((s1, cur)), succ)
    }
}

impl Checker {
    /// `-dump`: the transition from trace record `cur_idx` to `s`
    /// (`Worker.isSeenState`).
    #[cold]
    #[inline(never)]
    fn dump_edge(&self, cur_idx: u64, level: u32, s: &[Value], fp: u64, seen: bool, ai: usize) {
        let cur_fp = self.trace_rec(cur_idx).fp;
        crate::dump::write_edge(
            &self.m.spec,
            cur_fp,
            level,
            s,
            fp,
            seen,
            self.m.actions.get(ai),
        );
    }

    /// `Worker.addUnsatisfiedState` with a constrained `-dump` writer:
    /// `writeState(cur, succ, IsNotInModel, action, pred)` for each
    /// successor of action `ai` whose conjunct `pred` is false once all
    /// variables are assigned (`Tool.processUnsatisfied`).
    #[cold]
    #[inline(never)]
    fn install_unsatisfied_dump(&self, cur_idx: u64, level: u32, ai: usize) {
        let spec = self.m.spec.clone();
        let fp64 = self.m.fp.clone();
        let action = self.m.actions.get(ai).cloned();
        let cur_fp = self.trace_rec(cur_idx).fp;
        crate::enumerate::set_unsatisfied_hook(Some(Box::new(
            move |succ: &[Value], pred: &IrRef| {
                if let Ok(sfp) = state_fingerprint(&spec, &fp64, succ) {
                    crate::dump::write_not_in_model(
                        &spec,
                        cur_fp,
                        level,
                        succ,
                        sfp,
                        action.as_ref(),
                        &location(&spec, pred),
                    );
                }
            },
        )));
    }

    /// `Worker.addElement` for a successor `s` the constraints exclude, with
    /// a constrained `-dump` writer: `writeState(cur, s, IsNotInModel,
    /// action, constraint)` for each state constraint `s` violates and each
    /// action constraint `cur -> s` violates.
    #[cold]
    #[inline(never)]
    fn dump_not_in_model(
        &self,
        cur: &[Value],
        cur_idx: u64,
        level: u32,
        s: &[Value],
        ai: usize,
    ) -> VResult<()> {
        let spec = &self.m.spec;
        let cur_fp = self.trace_rec(cur_idx).fp;
        let mut fp = None;
        let mut write = |me: &Self, pred: &IrRef| -> VResult<()> {
            let sfp = match fp {
                Some(f) => f,
                None => {
                    let f = me.fingerprint(s)?;
                    fp = Some(f);
                    f
                }
            };
            crate::dump::write_not_in_model(
                spec,
                cur_fp,
                level,
                s,
                sfp,
                me.m.actions.get(ai),
                &location(spec, pred),
            );
            Ok(())
        };
        for (i, c) in self.m.constraints.iter().enumerate() {
            // tool.isInModel(sConstraints[i], succState)
            crate::debug::set_mode(crate::debug::Mode::State);
            let ok = if crate::coverage::on() {
                let r = crate::coverage::with_model(|m| m.constraints[i]);
                let ok = self.holds_cov(r, c, &Env::empty(), s, None)?;
                if let Some(r) = r {
                    if ok {
                        crate::coverage::inc_secondary(r, 1);
                    } else {
                        crate::coverage::inc(r);
                    }
                }
                ok
            } else {
                self.holds(constraint_body(spec, c), s, None)?
            };
            if !ok {
                write(self, constraint_body(spec, c))?;
            }
        }
        for (i, c) in self.m.action_constraints.iter().enumerate() {
            // tool.isInActions(aConstraints[i], curState, succState)
            let ok = self.at_level(level, |me| -> VResult<bool> {
                if crate::coverage::on() {
                    let r = crate::coverage::with_model(|m| m.action_constraints[i]);
                    let ok = me.holds_cov(r, c, &Env::empty(), cur, Some(s))?;
                    if let Some(r) = r {
                        if ok {
                            crate::coverage::inc_secondary(r, 1);
                        } else {
                            crate::coverage::inc(r);
                        }
                    }
                    Ok(ok)
                } else {
                    me.holds(constraint_body(spec, c), cur, Some(s))
                }
            })?;
            if !ok {
                write(self, constraint_body(spec, c))?;
            }
        }
        Ok(())
    }

    /// `Worker.doPostCondition(curState, succState)`: regenerate the
    /// counterexample ending in `cur` (trace record `cur_idx`) or in its
    /// successor `succ` (with its trace record if it was written to the
    /// trace) and check the postconditions with it. TLC does this after
    /// every violation it reports through `Worker.doNextSetErr`, also
    /// without postconditions (the next-state relation is re-evaluated:
    /// `Print`, random draws). `console`: this worker reported the
    /// violation (`!tlc.done` before `setErrState`).
    fn do_post_condition(
        &self,
        cur_idx: u64,
        cur: &[Value],
        succ: Option<(&[Value], Option<u64>)>,
        console: bool,
    ) {
        let has_post = has_post_conditions();
        if has_post {
            // TLCGet("generated") etc.: the statistics up to this successor
            // (Java's workers count statesGenerated in addElement).
            self.publish_runtime();
        }
        let m = &self.m;
        let spec = &m.spec;
        let fps = self.path_fps(cur_idx);
        let n = fps.len();
        let cur_c = crate::modules::CurState {
            fp: fps[n - 1],
            id: cur_idx,
        };
        // Tool.getState(s, s0) finds no action generating s (random draws
        // can differ from the search's): TLCStateInfo null, the alias loop
        // below throws a NullPointerException and the postconditions are not
        // checked.
        let found = |l: String| -> VResult<String> {
            if l == "<Action>" {
                Err(EvalError::new("NullPointerException"))
            } else {
                Ok(l)
            }
        };
        type Tr = Vec<(VArc<Vec<Value>>, String, crate::modules::CurState)>;
        let fresh = |fp: u64| crate::modules::CurState {
            fp,
            id: crate::modules::fresh_state_id(),
        };
        let r = (|| -> VResult<Tr> {
            let mut all: Tr = vec![];
            // The trace up to cur (Tool.getState(fp) of an initial state:
            // without resetting the random generator).
            let to_cur = |all: &mut Tr| -> VResult<()> {
                if n == 1 {
                    let s = get_state_init(spec, &m.init, &m.fp, fps[0])?.ok_or_else(|| {
                        EvalError::new("Failed to recover the initial state from its fingerprint.")
                    })?;
                    all.push((VArc::new(s), init_label(), fresh(fps[0])));
                    return Ok(());
                }
                // getTraceInfo(curState) + tool.getState(curState, last)
                let prefix = get_trace(spec, &m.init, &m.actions, &m.fp, &fps[..n - 1])?;
                let last = prefix.last().unwrap();
                let label = found(step_label_of(
                    m,
                    &last.vals,
                    last.cur(fps[n - 2]),
                    cur,
                    n - 1,
                )?)?;
                for (k, r) in prefix.into_iter().enumerate() {
                    let c = r.cur(fps[k]);
                    all.push((VArc::new(r.vals), r.label, c));
                }
                all.push((VArc::new(cur.to_vec()), label, fresh(fps[n - 1])));
                Ok(())
            };
            let succ_fp = |s: &[Value]| state_fingerprint(spec, &m.fp, s).unwrap_or(0);
            match succ {
                None => to_cur(&mut all)?,
                Some((s, None)) => {
                    // succState is not in the trace (seen, or excluded by a
                    // constraint).
                    to_cur(&mut all)?;
                    let label = found(step_label_of(m, cur, cur_c, s, n)?)?;
                    all.push((VArc::new(s.to_vec()), label, fresh(succ_fp(s))));
                }
                Some((s, Some(_))) => {
                    // getTraceInfo(succState): the trace up to curState.
                    let prefix = get_trace(spec, &m.init, &m.actions, &m.fp, &fps)?;
                    for (k, r) in prefix.into_iter().enumerate() {
                        let c = r.cur(fps[k]);
                        all.push((VArc::new(r.vals), r.label, c));
                    }
                    let label = found(step_label_of(m, cur, cur_c, s, n)?)?;
                    all.push((VArc::new(s.to_vec()), label, fresh(succ_fp(s))));
                }
            }
            Ok(all)
        })();
        let Ok(all) = r else {
            return;
        };
        // The ALIAS is evaluated on each state (also without postconditions).
        if !has_post && features().alias.is_none() {
            crate::ce::intern_unbuilt();
            return;
        }
        let curs: Vec<crate::modules::CurState> = all.iter().map(|x| x.2).collect();
        let all: Vec<(VArc<Vec<Value>>, String)> = all.into_iter().map(|x| (x.0, x.1)).collect();
        let steps = ce_steps(spec, &m.actions, &all, Some(&curs));
        if !has_post {
            crate::ce::intern_unbuilt();
            return;
        }
        let _ = check_post_conditions_ce(spec, crate::ce::build(&steps, None, console));
    }
}

/// `TLCTrace.printTrace(s1, s2)` with an incompletely specified successor
/// `s2`; `fps` is the path to s1 (initial state first).
pub(crate) fn print_trace_path_partial(
    m: &Model,
    fps: &[u64],
    st: &[Option<Value>],
    info: &str,
) -> VResult<()> {
    print_trace_java(m, fps, None, TraceSucc::Partial(st, info))
}

/// The incompletely specified state `st` (variables without a value print
/// as `null`) as state `num` of an error trace (`TLCStateInfo` of a
/// `TLCStateMut` with null values).
pub(crate) fn print_partial_state(spec: &Spec, num: usize, info: &str, st: &[Option<Value>]) {
    let out = partial_state_to_string(spec, st);
    crate::spec_te::record_partial_state(num, st);
    mp::print_state(
        ec::TLC_STATE_PRINT2,
        &[num.to_string(), info.to_string(), out],
    );
}

/// `TLCStateMut.toString()` of a state some of whose variables have no
/// value (`null`).
pub(crate) fn partial_state_to_string(spec: &Spec, st: &[Option<Value>]) -> String {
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
    out
}

/// `TLCTrace.printTrace(s1, s2)`: the path `fps` to s1 (initial state
/// first), optionally followed by the successor `extra` (s2).
pub(crate) fn print_trace_path(m: &Model, fps: &[u64], extra: Option<&[Value]>) -> VResult<()> {
    let succ = match extra {
        Some(s) => TraceSucc::Full(s),
        None => TraceSucc::None,
    };
    print_trace_java(m, fps, None, succ)
}

/// The successor `s2` of `TLCTrace.printTrace(s1, s2)`.
#[derive(Clone, Copy)]
pub(crate) enum TraceSucc<'a> {
    None,
    Full(&'a [Value]),
    /// An incompletely specified successor (printed plainly, `null` for
    /// the variables without a value) and the label to print if no action
    /// generates it.
    Partial(&'a [Option<Value>], &'a str),
}

/// Prints the states of an error trace one by one (`TLCTrace.printTrace`'s
/// `StatePrinter.printInvariantViolationStateTraceState` calls).
struct TracePrinter<'a> {
    m: &'a Model,
    all: Vec<VArc<Vec<Value>>>,
    last: Option<Shown>,
    /// No ALIAS evaluation: a lone initial state, or a trace ending in an
    /// incompletely specified state.
    plain: bool,
}

impl TracePrinter<'_> {
    /// Print `vals` (labelled `label`) as the next state; `succ` is its
    /// successor in the trace (None: itself), `full`: print all variables
    /// (no `-difftrace` against the previous state).
    /// `cur`: the state object (`Tool.evalAlias` makes it the current state).
    fn print(
        &mut self,
        vals: VArc<Vec<Value>>,
        cur: crate::modules::CurState,
        label: &str,
        succ: Option<&[Value]>,
        full: bool,
    ) {
        let spec = &self.m.spec;
        self.all.push(vals.clone());
        let k = self.all.len();
        let shown = if self.plain {
            Shown::plain(vals.clone())
        } else {
            if features().alias.is_some() {
                crate::modules::set_current_state(Some(cur));
            }
            eval_alias_trace(spec, &vals, succ.unwrap_or(&vals[..]), k, &self.all)
        };
        let prev = if full || k == 1 && self.plain {
            None
        } else {
            self.last.as_ref()
        };
        print_shown(spec, k, label, &shown, prev);
        self.last = Some(shown);
    }
}

/// `TLCTrace.printTrace(s1, s2, prefix)`. `fps` is the path to s1 (initial
/// state first); `s1` the state object being explored and its identity
/// (None: reconstructed like the others). TLC regenerates the prefix
/// (`getTrace`: the states before s1) before it prints "The behavior up to
/// this point is:", then s1's predecessor, regenerates s1 from it
/// (`Tool.getState(fp, s0)`), prints s1, finds the action of s2
/// (`Tool.getState(s2, s1)`) and prints s2: the side effects of the
/// next-state relation (`Print`, random draws) happen in this order. A
/// trace to an initial state s1 is not regenerated.
pub(crate) fn print_trace_java(
    m: &Model,
    fps: &[u64],
    s1: Option<(&[Value], crate::modules::CurState)>,
    s2: TraceSucc<'_>,
) -> VResult<()> {
    let spec = &m.spec;
    let n = fps.len();
    let partial = matches!(s2, TraceSucc::Partial(..));
    let mut p = TracePrinter {
        m,
        all: vec![],
        last: None,
        plain: partial || n == 1 && matches!(s2, TraceSucc::None),
    };
    let fresh = |fp: u64| crate::modules::CurState {
        fp,
        id: crate::modules::fresh_state_id(),
    };
    // Tool.getState(s2, s1); TLC exits if no action generates s2.
    let s2_step =
        |p: &mut TracePrinter, prev: &[Value], cur: crate::modules::CurState| -> VResult<()> {
            match s2 {
                TraceSucc::None => {}
                TraceSucc::Full(s) => {
                    let label = step_label_of(m, prev, cur, s, n)?;
                    if label == "<Action>" {
                        fail_recover(
                            spec,
                            "5",
                            Some(&s.iter().cloned().map(Some).collect::<Vec<_>>()),
                        );
                    }
                    let c = fresh(state_fingerprint(spec, &m.fp, s).unwrap_or(0));
                    p.print(VArc::new(s.to_vec()), c, &label, None, true);
                }
                TraceSucc::Partial(st, info) => {
                    let l = step_label_of_partial(m, prev, cur, st, n)?;
                    let label = if l == "<Action>" { info.to_string() } else { l };
                    print_partial_state(spec, p.all.len() + 1, &label, st);
                }
            }
            Ok(())
        };
    let s2_full = match s2 {
        TraceSucc::Full(s) => Some(s),
        _ => None,
    };
    if n == 1 {
        let (s1v, s1c) = match s1 {
            Some((v, c)) => (v.to_vec(), c),
            None => {
                let v = get_trace(spec, &m.init, &m.actions, &m.fp, fps)?
                    .pop()
                    .map(|r| r.vals)
                    .unwrap_or_default();
                (v, fresh(fps[0]))
            }
        };
        mp::print_error(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT, &[]);
        let s1v = VArc::new(s1v);
        if matches!(s2, TraceSucc::None) {
            p.print(s1v, s1c, &init_label(), None, true);
            return Ok(());
        }
        p.print(s1v.clone(), s1c, &init_label(), s2_full, false);
        if let TraceSucc::Full(s) = s2 {
            // Unlike the general case, TLC does not check that it found s2's
            // action: it prints `null` (a NullPointerException, which
            // printTraceAndStop reports).
            let label = step_label_of(m, &s1v, s1c, s, n)?;
            if label == "<Action>" {
                mp::print_error_throwable(
                    ec::GENERAL,
                    "java.lang.NullPointerException",
                    Some("Cannot read field \"state\" because \"currentStateInfo\" is null"),
                );
                return Ok(());
            }
            let c = fresh(state_fingerprint(spec, &m.fp, s).unwrap_or(0));
            p.print(VArc::new(s.to_vec()), c, &label, None, true);
            return Ok(());
        }
        return s2_step(&mut p, &s1v, s1c);
    }
    let prefix = get_trace(spec, &m.init, &m.actions, &m.fp, &fps[..n - 1])?;
    mp::print_error(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT, &[]);
    for k in 0..prefix.len() - 1 {
        let succ = prefix[k + 1].vals.clone();
        p.print(
            VArc::new(prefix[k].vals.clone()),
            prefix[k].cur(fps[k]),
            &prefix[k].label,
            Some(&succ),
            false,
        );
    }
    let s0 = prefix.last().unwrap();
    let s0_cur = s0.cur(fps[n - 2]);
    if let Some((s1v, _)) = s1 {
        p.print(
            VArc::new(s0.vals.clone()),
            s0_cur,
            &s0.label,
            Some(s1v),
            false,
        );
    }
    // Tool.getState(s1.fingerPrint(), s0.state)
    let Some((s1r, ai)) =
        get_state_next_fp(spec, &m.actions, &m.fp, &s0.vals, s0_cur, n - 1, fps[n - 1])?
    else {
        fail_recover(
            spec,
            "4",
            s1.map(|(v, _)| v.iter().cloned().map(Some).collect::<Vec<_>>())
                .as_deref(),
        );
    };
    if s1.is_none() {
        p.print(
            VArc::new(s0.vals.clone()),
            s0_cur,
            &s0.label,
            Some(&s1r),
            false,
        );
    }
    let s1_label = m.actions[ai].location(spec);
    let s1r = VArc::new(s1r);
    p.print(
        s1r.clone(),
        fresh(fps[n - 1]),
        &s1_label,
        s2_full,
        matches!(s2, TraceSucc::None),
    );
    // Tool.getState(s2, s1): s1 is the explored state object.
    let s1_cur = match s1 {
        Some((_, c)) => c,
        None => fresh(fps[n - 1]),
    };
    s2_step(&mut p, &s1r, s1_cur)
}

/// The initial predicate as Java's init `Action`s evaluate it (for the
/// CallStackTool replay of a failed initial predicate): each conjunct of the
/// specification's initial predicate (the port's synthesized conjunction)
/// that names a zero-arity definition is that definition's body, so neither
/// the reference nor the conjunction is a frame of the nested expressions.
#[cold]
fn java_init_preds(spec: &Spec, init: &IrRef) -> IrRef {
    let unfold = |e: &IrRef| match &e.kind {
        IrKind::Call(id, args) if args.is_empty() => {
            spec.ops[*id].body.clone().unwrap_or_else(|| e.clone())
        }
        _ => e.clone(),
    };
    match &init.kind {
        IrKind::And(items) if items.len() > 1 && items[0].span == init.span => {
            // Java's init Actions are separate predicates: the conjunction
            // has no location and is no frame (`callstack::take`).
            let ir = crate::ir::Ir::new(
                IrKind::And(items.iter().map(unfold).collect()),
                Default::default(),
                init.module,
            );
            ir.primed.store(false, std::sync::atomic::Ordering::Relaxed);
            ir
        }
        _ => unfold(init),
    }
}

/// `TLCTrace.printTrace` cannot regenerate a state of the trace:
/// `TLC_FAILED_TO_RECOVER_INIT`, `TLC_BUG` and (if given) the state, then
/// `System.exit(1)`.
fn fail_recover(spec: &Spec, bug: &str, state: Option<&[Option<Value>]>) -> ! {
    mp::print_error(ec::TLC_FAILED_TO_RECOVER_INIT, &[]);
    mp::print_error(ec::TLC_BUG, &[bug.to_string()]);
    if let Some(st) = state {
        let text = partial_state_to_string(spec, st);
        mp::print_state(ec::TLC_STATE_PRINT1, &[String::new(), text]);
    }
    mp::flush();
    std::process::exit(1)
}

/// `Tool.getState(s, s0)`: the label of the first action that generates `s`
/// from `prev`.
/// `prev` is the `level`-th state of its behavior; like `Tool.getState(s,
/// s0)` (`IdThread.setCurrentState(s0)`), `prev` (the state object `cur`) is
/// the current state, which seeds the random generator (RandomElement & co.).
pub(crate) fn step_label_of(
    m: &Model,
    prev: &[Value],
    cur: crate::modules::CurState,
    s: &[Value],
    level: usize,
) -> VResult<String> {
    let s: Vec<Option<Value>> = s.iter().cloned().map(Some).collect();
    step_label_of_partial(m, prev, cur, &s, level)
}

/// [`step_label_of`] of a state whose variables may lack a value
/// (`TLCStateMut.equals`: null equals null).
pub(crate) fn step_label_of_partial(
    m: &Model,
    prev: &[Value],
    cur: crate::modules::CurState,
    s: &[Option<Value>],
    level: usize,
) -> VResult<String> {
    use std::sync::atomic::Ordering::Relaxed;
    let saved_level = runtime().level.load(Relaxed);
    let r = (|| -> VResult<String> {
        runtime().level.store(level as i64, Relaxed);
        crate::modules::set_current_state(Some(cur));
        step_label_of0(m, prev, s)
    })();
    runtime().level.store(saved_level, Relaxed);
    r
}

fn step_label_of0(m: &Model, prev: &[Value], s: &[Option<Value>]) -> VResult<String> {
    let spec = m.spec.clone();
    for (ai, a) in m.actions.iter().enumerate() {
        let mut hit = false;
        let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
            if !hit
                && st.len() == s.len()
                && st.iter().zip(s.iter()).all(|(a, b)| match (a, b) {
                    (None, None) => true,
                    (Some(a), Some(b)) => a.equals(b).unwrap_or(false),
                    _ => false,
                })
            {
                // Tool.getState(s1, s): all successors are generated.
                hit = true;
            }
            Ok(true)
        };
        recon_next_states(&spec, &m.actions, ai, prev, &mut sink)?;
        if hit {
            return Ok(a.location(&spec));
        }
    }
    Ok("<Action>".to_string())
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

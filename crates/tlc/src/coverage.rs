//! Coverage and cost statistics (`-coverage N`): a port of
//! `tlc2.tool.coverage` (`CostModel`, `CostModelCreator`, `ActionWrapper`,
//! `OpApplNodeWrapper`, `UnchangedOpApplNodeWrapper`,
//! `RecursiveOpApplNodeWrapper`) and of the variable statistics
//! (`CountDistinct.SyncedHyperLogLog`).
//!
//! TLC builds, per action (initial predicate, sub-action of the next-state
//! relation, invariant, constraint, implied property), a tree of wrappers over
//! the `OpApplNode`s reachable from the action's predicate (descending into
//! the definitions of applied operators). Evaluation passes the wrapper of
//! the expression being evaluated along (`cm`); `Tool.evalAppl` increments its
//! count. Here the tree is built over the IR (one node per IR node that is an
//! `OpApplNode` in SANY, plus synthetic nodes for SANY's `$Pair` nodes of
//! CASE/records and for function definitions), and the current wrapper is
//! kept in a thread-local (`cur`) instead of being passed explicitly.
//!
//! Everything here is inert unless coverage is enabled ([`on`]), so the
//! evaluator only pays for one relaxed atomic load per evaluation.

use crate::compile::Spec;
use crate::ir::*;
use crate::value::Value;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicI64, AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Mutex, RwLock};
use tla_front::ast::Span;

/// `CostModel.DO_NOT_RECORD`.
pub const NONE: u32 = u32::MAX;

/// `TLCGlobals.coverageInterval` in minutes (-1: disabled).
static INTERVAL: AtomicI64 = AtomicI64::new(-1);
static MODEL: RwLock<Option<Arc<Model>>> = RwLock::new(None);
static GEN: AtomicU64 = AtomicU64::new(0);

thread_local! {
    static CUR: Cell<u32> = const { Cell::new(NONE) };
    static TL: RefCell<(u64, Option<Arc<Model>>)> = const { RefCell::new((u64::MAX, None)) };
}

/// `TLCGlobals.isCoverageEnabled()`.
#[inline(always)]
pub fn on() -> bool {
    crate::eval::HOOKS.load(Relaxed) & crate::eval::HOOK_COVERAGE != 0
}

/// `-coverage N`: enable coverage (reported every `minutes` and at the end).
pub fn set_interval(minutes: i64) {
    INTERVAL.store(minutes, Relaxed);
    if minutes >= 0 {
        crate::eval::HOOKS.fetch_or(crate::eval::HOOK_COVERAGE, Relaxed);
    } else {
        crate::eval::HOOKS.fetch_and(!crate::eval::HOOK_COVERAGE, Relaxed);
    }
}

pub fn reset() {
    INTERVAL.store(-1, Relaxed);
    crate::eval::HOOKS.fetch_and(!crate::eval::HOOK_COVERAGE, Relaxed);
    *MODEL.write().unwrap_or_else(|e| e.into_inner()) = None;
    GEN.fetch_add(1, Relaxed);
    CUR.with(|c| c.set(NONE));
    clear_values();
}

#[inline]
pub fn cur() -> u32 {
    CUR.with(|c| c.get())
}

#[inline]
pub fn set_cur(c: u32) {
    CUR.with(|x| x.set(c))
}

/// Run `f` with `c` as the current cost model.
#[inline]
pub fn with_cur<R>(c: u32, f: impl FnOnce() -> R) -> R {
    let saved = cur();
    set_cur(c);
    let r = f();
    set_cur(saved);
    r
}

fn model() -> Option<Arc<Model>> {
    TL.with(|t| {
        let g = GEN.load(Relaxed);
        let mut t = t.borrow_mut();
        if t.0 != g {
            t.1 = MODEL.read().unwrap_or_else(|e| e.into_inner()).clone();
            t.0 = g;
        }
        t.1.clone()
    })
}

#[inline]
fn key(ir: &IrRef) -> usize {
    Arc::as_ptr(ir) as *const u8 as usize
}

/// Location of a node (`Location`; `end_col` exclusive like `Span`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Loc {
    pub span: Span,
    pub module: u32,
}

impl Loc {
    fn of(ir: &Ir) -> Loc {
        Loc {
            span: ir.span,
            module: ir.module,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    Init,
    Next,
    Prop,
    Constraint,
}

struct RootInfo {
    relation: Relation,
    /// Action name (`Action.getName()`), `None` if undeclared.
    name: Option<String>,
    /// Location of the declaration (the definition's left-hand side).
    decl: Option<Loc>,
    /// Location of the definition's body.
    body: Option<Loc>,
    /// Location of the action's predicate.
    pred: Loc,
    /// The predicate is a SubstInNode (`Specs.addSubsts`) of the INSTANCE
    /// at this location.
    subst: Option<(Span, u32)>,
}

enum Kind {
    Root(Box<RootInfo>),
    Appl,
    Unchanged,
}

struct Node {
    /// Identity of the wrapped node (`OpApplNodeWrapper.node`).
    key: usize,
    loc: Loc,
    kind: Kind,
    primed: bool,
    level: u32,
    children: Vec<u32>,
    map: HashMap<usize, u32>,
    lets: HashMap<usize, u32>,
    recursive: u32,
    stats: AtomicU64,
    secondary: AtomicU64,
    snap: Mutex<Snap>,
}

#[derive(Default)]
struct Snap {
    eval: u64,
    second: u64,
    child_counts: Vec<(u64, u64)>,
}

impl Node {
    fn new(key: usize, loc: Loc, kind: Kind) -> Node {
        Node {
            key,
            loc,
            kind,
            primed: false,
            level: 0,
            children: vec![],
            map: HashMap::new(),
            lets: HashMap::new(),
            recursive: NONE,
            stats: AtomicU64::new(0),
            secondary: AtomicU64::new(0),
            snap: Mutex::new(Snap::default()),
        }
    }
}

/// An action and the root of its cost model.
pub struct ActionCm {
    pub root: u32,
}

pub struct Model {
    nodes: Vec<Node>,
    root_of: Vec<u32>,
    module_names: Vec<String>,
    /// Literal IR nodes that are `OpApplNode`s in SANY (TRUE, FALSE,
    /// references to constants).
    appl_lits: HashSet<usize>,
    /// Bodies of the LAMBDAs that stand for operator symbols passed as
    /// arguments (`F(UNCHANGED)`): no OpApplNode in SANY.
    synthetic: HashSet<usize>,
    pub inits: Vec<u32>,
    /// Per `Model.actions` index.
    pub actions: Vec<u32>,
    pub invariants: Vec<u32>,
    pub constraints: Vec<u32>,
    pub action_constraints: Vec<u32>,
    pub implied_inits: Vec<u32>,
    pub implied_actions: Vec<u32>,
    /// Variables: (name, declaration location, HyperLogLog registers).
    vars: Vec<(String, Loc, Mutex<Vec<u8>>)>,
    /// The predicate of each root.
    preds: HashMap<u32, IrRef>,
    /// (wrapper, eon) pairs reported as TLC_COVERAGE_MISMATCH.
    mismatches: Mutex<HashSet<(u32, usize)>>,
}

impl Model {
    fn loc_string(&self, l: &Loc) -> String {
        format!(
            "line {}, col {} to line {}, col {} of module {}",
            l.span.line,
            l.span.col,
            l.span.end_line,
            l.span.end_col.saturating_sub(1),
            self.module_names
                .get(l.module as usize)
                .map(|s| s.as_str())
                .unwrap_or("?")
        )
    }
}

// ---------------------------------------------------------------- lookups

/// `CostModel.get(SemanticNode)` for an `OpApplNode` `ir`.
pub fn get(cm: u32, ir: &IrRef) -> u32 {
    if cm == NONE {
        return NONE;
    }
    let Some(m) = model() else { return NONE };
    get_in(&m, cm, key(ir), Some(ir))
}

fn get_in(m: &Model, cm: u32, k: usize, ir: Option<&IrRef>) -> u32 {
    let n = &m.nodes[cm as usize];
    if let Kind::Root(_) = n.kind {
        // ActionWrapper.get: the matching child or this instance.
        return n.map.get(&k).copied().unwrap_or(cm);
    }
    if n.key == k {
        return cm;
    }
    if let Some(c) = n.map.get(&k) {
        return *c;
    }
    if n.recursive != NONE {
        if let Some(c) = m.nodes[n.recursive as usize].map.get(&k) {
            return *c;
        }
    }
    if let Some(c) = n.lets.get(&k) {
        return *c;
    }
    // TODO Not all places in Tool lookup the correct CM yet.
    if crate::mp::is_warn() && !m.synthetic.contains(&k) {
        let first = m
            .mismatches
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert((cm, k));
        if first {
            let eon = ir
                .map(|i| m.loc_string(&Loc::of(i)))
                .unwrap_or_else(|| "?".into());
            crate::mp::print_message(
                crate::ec::TLC_COVERAGE_MISMATCH,
                &[eon, m.loc_string(&n.loc)],
            );
        }
    }
    cm
}

/// `cm.get(pairNode)` for a synthetic node keyed by `tag` on `ir`.
pub fn get_tagged(cm: u32, ir: &IrRef, tag: usize) -> u32 {
    if cm == NONE {
        return NONE;
    }
    let Some(m) = model() else { return NONE };
    get_in(&m, cm, key(ir) | tag, None)
}

/// Synthetic-node tags (IR nodes are at least 8-byte aligned).
pub const TAG_PAIR: usize = 1;
pub const TAG_FCN: usize = 2;
pub const TAG_SUBST: usize = 4;

/// `cm.getSubst(subst)`: the wrapper of the substituted expression `e` in
/// the root of `cm`.
pub fn subst(cm: u32, name: &str, e: &IrRef) -> u32 {
    if cm == NONE {
        return NONE;
    }
    let Some(m) = model() else { return NONE };
    let r = m.root_of[cm as usize];
    m.nodes[r as usize]
        .map
        .get(&subst_key(name, e))
        .copied()
        .unwrap_or(NONE)
}

/// Substitutions are identified by the location of the substituted
/// expression (one `Subst` per instantiation).
pub fn subst_key(name: &str, e: &Ir) -> usize {
    let s = e.span;
    let mut h = (s.line as u64) << 44
        ^ (s.col as u64) << 32
        ^ (s.end_line as u64) << 16
        ^ (s.end_col as u64)
        ^ (e.module as u64) << 56;
    // Implicit substitutions (`x <- x`) all have the INSTANCE's location.
    for b in name.bytes() {
        h = h.rotate_left(5) ^ b as u64;
    }
    ((h as usize) << 3) | TAG_SUBST
}

/// The INSTANCE whose SubstInNode an action root's predicate is.
pub fn root_subst(r: u32) -> Option<(Span, u32)> {
    let m = model()?;
    match &m.nodes[r as usize].kind {
        Kind::Root(i) => i.subst,
        _ => None,
    }
}

/// The predicate of an action root.
pub fn root_pred(r: u32) -> Option<IrRef> {
    let m = model()?;
    m.preds.get(&r).cloned()
}

/// `CostModel.getAndIncrement` for `ir`, which must be an `OpApplNode`.
#[inline]
pub fn get_and_inc(cm: u32, ir: &IrRef) -> u32 {
    if cm == NONE {
        return NONE;
    }
    let Some(m) = model() else { return NONE };
    let k = key(ir);
    let n = &m.nodes[cm as usize];
    if !m.synthetic.is_empty() && n.key != k && !n.map.contains_key(&k) && m.synthetic.contains(&k)
    {
        // The body of an operator symbol passed as argument: TLC applies the
        // operator without a node of its own.
        return cm;
    }
    let c = get_in(&m, cm, k, Some(ir));
    inc(c);
    c
}

#[inline]
pub fn inc(cm: u32) {
    inc_by(cm, 1)
}

pub fn inc_by(cm: u32, n: u64) {
    if cm == NONE || n == 0 {
        return;
    }
    if let Some(m) = model() {
        m.nodes[cm as usize].stats.fetch_add(n, Relaxed);
    }
}

pub fn inc_secondary(cm: u32, n: u64) {
    if cm == NONE || n == 0 {
        return;
    }
    if let Some(m) = model() {
        m.nodes[cm as usize].secondary.fetch_add(n, Relaxed);
    }
}

/// `CostModel.getRoot()`.
pub fn root(cm: u32) -> u32 {
    if cm == NONE {
        return NONE;
    }
    match model() {
        Some(m) => m.root_of[cm as usize],
        None => NONE,
    }
}

/// Is `ir` an `OpApplNode` in SANY's semantic graph?
pub fn is_appl(ir: &IrRef) -> bool {
    use IrKind::*;
    match &ir.kind {
        Lit(_) => model()
            .map(|m| m.appl_lits.contains(&key(ir)))
            .unwrap_or(false),
        Let(..) | Closed(..) | SubstPrime(..) | OpRef(_) | BuiltinRef(_) | LocalOpRef(_)
        | Lambda(..) => false,
        _ => true,
    }
}

/// The counts of an action's cost model (`TLCGet("spec")`).
pub fn counts(cm: u32) -> (u64, u64) {
    match model() {
        Some(m) if cm != NONE => {
            let n = &m.nodes[cm as usize];
            (n.stats.load(Relaxed), n.secondary.load(Relaxed))
        }
        _ => (0, 0),
    }
}

/// `CostModel.getChild()` (some child, or the node itself).
pub fn first_child(cm: u32) -> u32 {
    match model() {
        Some(m) if cm != NONE => m.nodes[cm as usize].children.first().copied().unwrap_or(cm),
        _ => NONE,
    }
}

pub fn with_model<R>(f: impl FnOnce(&Model) -> R) -> Option<R> {
    model().map(|m| f(&m))
}

// ------------------------------------------------- Value.cm (set costs)

/// Remember that `v` was created by the expression whose wrapper is `cm`
/// (`setSource(expr, new XValue(..., cm))`); see [`crate::covcost`].
pub fn register_value(v: &Value, cm: u32) {
    crate::covcost::register(v, cm);
}

/// The wrapper of the expression that created `v` (`Value.cm`).
pub fn value_cm(v: &Value) -> u32 {
    crate::covcost::cm_of(v)
}

pub fn clear_values() {
    crate::covcost::clear();
}

/// The elements of `v` that TLC creates with `v`'s cost model (the subsets
/// of `SUBSET S`).
pub fn elements_created(v: &Value, elems: &[Value]) {
    let cm = value_cm(v);
    if cm == NONE {
        return;
    }
    if let Value::Lazy(l) = v {
        if let crate::value::LazySet::Subset(_) = &**l {
            for e in elems {
                register_value(e, cm);
            }
        }
    }
}

// ------------------------------------------------------------- variables

/// `Worker.addElement`: count the variables' values of a new state.
pub fn count_state(fps: &[u64]) {
    let Some(m) = model() else { return };
    for (i, fp) in fps.iter().enumerate() {
        if let Some((_, _, regs)) = m.vars.get(i) {
            let mut r = regs.lock().unwrap_or_else(|e| e.into_inner());
            hll_add(&mut r, *fp);
        }
    }
}

const HLL_B: u32 = 10;

fn hll_add(m: &mut [u8], x: u64) {
    let j = (x >> (64 - HLL_B)) as usize;
    let w = ((x << HLL_B) | (1u64 << (HLL_B - 1))).leading_zeros() as u8 + 1;
    if m[j] < w {
        m[j] = w;
    }
}

/// `CountDistinct.HyperLogLog.count()`.
fn hll_count(m: &[u8]) -> i64 {
    let mm = m.len() as f64;
    let alpha = match m.len() {
        16 => 0.673,
        32 => 0.697,
        64 => 0.709,
        _ => 0.7213 / (1.0 + 1.079 / mm),
    };
    let mut z = 0.0f64;
    for &r in m {
        z += 1.0 / ((1i64 << r) as f64);
    }
    let mut estimate = alpha * mm * mm / z;
    if estimate <= 2.5 * mm {
        let v = m.iter().filter(|r| **r == 0).count();
        if v != 0 {
            estimate = mm * (mm / v as f64).ln();
        }
    } else if estimate > 1.0 / 30.0 * 2f64.powi(64) {
        estimate = -2f64.powi(64) * (1.0 - estimate / 2f64.powi(64)).ln();
    }
    // `(int) estimate`, widened to long.
    java_d2i(estimate) as i64
}

fn java_d2i(d: f64) -> i32 {
    if d.is_nan() {
        0
    } else if d >= i32::MAX as f64 {
        i32::MAX
    } else if d <= i32::MIN as f64 {
        i32::MIN
    } else {
        d as i32
    }
}

/// `TLCGet("spec").variables[i].coverage.distinct`.
pub fn var_distinct(i: usize) -> Option<i64> {
    let m = model()?;
    let (_, _, regs) = m.vars.get(i)?;
    let r = regs.lock().unwrap_or_else(|e| e.into_inner());
    Some(hll_count(&r))
}

// --------------------------------------------------------------- creation

/// Inputs of `CostModelCreator.create`.
pub struct Actions<'a> {
    pub spec: &'a Arc<Spec>,
    /// The initial predicates (each an `Action` of `getInitStateSpec()`).
    pub inits: Vec<IrRef>,
    /// The sub-actions of the next-state relation: (pred, operator).
    pub actions: Vec<(IrRef, Option<OpId>)>,
    pub invariants: Vec<(IrRef, Option<OpId>)>,
    pub action_constraints: Vec<(IrRef, Option<OpId>)>,
    pub constraints: Vec<(IrRef, Option<OpId>)>,
    pub implied_inits: Vec<(IrRef, Option<OpId>)>,
    pub implied_actions: Vec<(IrRef, Option<OpId>)>,
    /// Locations of undeclared predicates that TLC reports elsewhere (the
    /// INSTANCE of a SubstInNode), by IR node.
    pub pred_locs: HashMap<usize, (Span, u32)>,
    /// Display name of each module in locations (an inner module's
    /// locations name the module of its file).
    pub display_names: Vec<String>,
    /// (name, declaration span, module) of each state variable.
    pub vars: Vec<(String, Span, u32)>,
    /// Source text of each module (by `Spec::module_names` index), for the
    /// locations of definitions' left-hand sides and of `$Pair` nodes.
    pub sources: Vec<Option<String>>,
}

#[derive(Clone)]
enum Sc {
    Opaque,
    /// LET definition `j` of `defs`; the definitions' environment is the
    /// scope up to (and including) the LET group, which starts at `base`.
    Let(Arc<Vec<LetDef>>, usize, usize),
    /// An operator argument (`FormalParamNode` bound to an argument).
    Arg(IrRef),
}

struct Creator<'a> {
    spec: &'a Spec,
    nodes: Vec<Node>,
    root_of: Vec<u32>,
    appl_lits: HashSet<usize>,
    /// Bodies of the LAMBDAs that stand for operator symbols passed as
    /// arguments (`F(UNCHANGED)`): no OpApplNode in SANY.
    synthetic: HashSet<usize>,
    sources: &'a [Option<String>],
    pred_locs: &'a HashMap<usize, (Span, u32)>,
    std_modules: Vec<bool>,
    primed_locs: HashSet<Loc>,
    // per action:
    root: u32,
    stack: Vec<u32>,
    scope: Vec<Sc>,
    /// Operators whose definition is being walked (CoverageHashTable).
    ops_on_path: Vec<OpId>,
    /// Recursive function definitions being walked: (op, def node).
    fcns_on_path: Vec<(OpId, u32)>,
    /// Higher-order operator arguments: body -> wrappers of `Op(s)`.
    node2wrapper: HashMap<usize, Vec<u32>>,
    /// The operator applied by each call wrapper.
    calls: HashMap<u32, OpId>,
    /// LET definitions being walked.
    lets_on_path: Vec<usize>,
    preds: HashMap<u32, IrRef>,
    /// Where substitution wrappers go: (parent, insertion position).
    subst_at: (u32, usize),
    /// LET definitions: definition node key -> key of the LET body.
    let_ins: HashMap<usize, usize>,
    /// Substitutions walked: (wrapper of the instantiation, substitution).
    substs_walked: HashSet<(u32, usize)>,
}

impl<'a> Creator<'a> {
    fn new_node(&mut self, key: usize, loc: Loc, kind: Kind) -> u32 {
        let id = self.nodes.len() as u32;
        let mut n = Node::new(key, loc, kind);
        if self.primed_locs.contains(&loc) {
            n.primed = true;
        }
        if matches!(n.kind, Kind::Unchanged) {
            n.primed = true;
        }
        self.nodes.push(n);
        self.root_of.push(self.root);
        id
    }

    /// `CostModelCreator`: a LET definition's body is also looked up from
    /// the LET's body (`addLets`) when that is on the stack.
    fn register_let(&mut self, id: u32) {
        let k = self.nodes[id as usize].key;
        if let Some(inn) = self.let_ins.get(&k).copied() {
            let ws: Vec<u32> = self
                .stack
                .iter()
                .copied()
                .filter(|w| {
                    self.nodes[*w as usize].key == inn
                        && !matches!(self.nodes[*w as usize].kind, Kind::Root(_))
                })
                .collect();
            for w in ws {
                self.nodes[w as usize].lets.insert(k, id);
            }
        }
    }

    fn add_child(&mut self, parent: u32, child: u32) {
        self.register_let(child);
        let k = self.nodes[child as usize].key;
        let p = &mut self.nodes[parent as usize];
        // A LinkedHashMap: a second child for the same node replaces the
        // first one in place.
        match p.map.insert(k, child) {
            None => p.children.push(child),
            Some(old) => {
                if let Some(x) = p.children.iter_mut().find(|x| **x == old) {
                    *x = child;
                }
            }
        }
    }

    fn top(&self) -> u32 {
        *self.stack.last().unwrap()
    }

    fn new_root(&mut self, pred: &IrRef, op: Option<OpId>, rel: Relation) -> u32 {
        let spec = self.spec;
        let (name, decl, body) = match op {
            Some(id) => {
                let o = &spec.ops[id];
                (
                    Some(action_name(spec, id)),
                    Some(self.lhs_loc(id)),
                    o.body.as_ref().map(|b| Loc::of(b)),
                )
            }
            None => (None, None, None),
        };
        let subst = match self.pred_locs.get(&key(pred)) {
            Some(l) if op.is_none() => Some(*l),
            _ => None,
        };
        let pl = match subst {
            Some((span, module)) => Loc { span, module },
            None => Loc::of(pred),
        };
        let info = RootInfo {
            relation: rel,
            name,
            decl,
            body,
            pred: pl,
            subst,
        };
        self.root = self.nodes.len() as u32;
        let loc = decl.unwrap_or(Loc::of(pred));
        let id = self.new_node(0, loc, Kind::Root(Box::new(info)));
        self.nodes[id as usize].primed = false;
        id
    }

    /// `CostModelCreator.getCM`.
    fn action(&mut self, pred: &IrRef, op: Option<OpId>, rel: Relation) -> u32 {
        let r = self.new_root(pred, op, rel);
        self.stack.clear();
        self.stack.push(r);
        self.scope.clear();
        self.ops_on_path.clear();
        self.fcns_on_path.clear();
        self.node2wrapper.clear();
        self.preds.insert(r, pred.clone());
        self.subst_at = (r, 0);
        self.let_ins.clear();
        self.substs_walked.clear();
        self.visit(pred);
        r
    }

    /// The location of a definition's left-hand side (`Action.getDeclaration`).
    fn lhs_loc(&self, id: OpId) -> Loc {
        let o = &self.spec.ops[id];
        let (mut span, module) = match &o.inst_action {
            Some((_, sp, m)) => (*sp, *m),
            None => (o.span, o.module),
        };
        let src = self.sources.get(module as usize).and_then(|s| s.as_deref());
        if let Some(src) = src {
            if o.fcn.is_some() && o.inst_action.is_none() {
                // `f[x \in S] == e`: the identifier.
                if let Some((l, c)) = scan_ident_end(src, span.line, span.col) {
                    span.end_line = l;
                    span.end_col = c;
                }
            } else if let Some((l, c)) = scan_lhs_end(src, span.line, span.col) {
                span.end_line = l;
                span.end_col = c;
            }
        }
        Loc { span, module }
    }

    fn is_std(&self, module: u32) -> bool {
        self.std_modules
            .get(module as usize)
            .copied()
            .unwrap_or(false)
    }

    fn scope_at(&self, k: usize) -> Sc {
        if k < self.scope.len() {
            self.scope[self.scope.len() - 1 - k].clone()
        } else {
            Sc::Opaque
        }
    }

    fn push_n(&mut self, n: usize) {
        for _ in 0..n {
            self.scope.push(Sc::Opaque);
        }
    }

    fn pop_n(&mut self, n: usize) {
        let l = self.scope.len().saturating_sub(n);
        self.scope.truncate(l);
    }

    fn slots(bounds: &[BoundIr]) -> usize {
        bounds.iter().map(|b| b.slots()).sum()
    }

    /// Walk with a temporary scope.
    fn with_scope(&mut self, scope: Vec<Sc>, f: impl FnOnce(&mut Self)) {
        let saved = std::mem::replace(&mut self.scope, scope);
        f(self);
        self.scope = saved;
    }

    /// The node a literal stands for is an `OpApplNode` (TRUE, FALSE, a
    /// constant) rather than a numeral or string.
    fn lit_is_appl(&self, ir: &Ir) -> bool {
        if ir.span == Span::default() {
            return false;
        }
        let Some(src) = self
            .sources
            .get(ir.module as usize)
            .and_then(|s| s.as_deref())
        else {
            return matches!(ir.kind, IrKind::Lit(Value::Bool(_)));
        };
        match char_at(src, ir.span.line, ir.span.col) {
            Some(c) => !(c.is_ascii_digit() || c == '"' || c == '\\'),
            None => false,
        }
    }

    fn visit_all(&mut self, irs: &[IrRef]) {
        for i in irs {
            self.visit(i);
        }
    }

    fn visit(&mut self, ir: &IrRef) {
        use IrKind::*;
        let appl = match &ir.kind {
            Lit(_) => {
                let a = self.lit_is_appl(ir);
                if a {
                    self.appl_lits.insert(key(ir));
                }
                a
            }
            Let(..) | Closed(..) | SubstPrime(..) | OpRef(_) | BuiltinRef(_) | LocalOpRef(_)
            | Lambda(..) => false,
            _ => true,
        };
        let mut pushed = false;
        if appl && !self.is_std(ir.module) {
            let kind = if matches!(ir.kind, Unchanged(_)) {
                Kind::Unchanged
            } else {
                Kind::Appl
            };
            let id = self.new_node(key(ir), Loc::of(ir), kind);
            if let Some(ws) = self.node2wrapper.get(&key(ir)).cloned() {
                for w in ws {
                    self.add_child(w, id);
                }
            }
            let parent = self.top();
            let lvl = self.nodes[parent as usize].level + 1;
            self.nodes[id as usize].level = lvl;
            self.add_child(parent, id);
            self.stack.push(id);
            pushed = true;
        }
        match &ir.kind {
            Lit(_) | Var(_) | PrimedVar(_) | Fail(_) | StackOverflow(_) | BuiltinRef(_) => {}
            Local(k) => {
                if let Sc::Let(defs, j, base) = self.scope_at(*k) {
                    self.walk_let_def(&defs, j, base);
                }
            }
            CallLocal(k, args) => {
                match self.scope_at(*k) {
                    Sc::Let(defs, j, base) => self.walk_let_def(&defs, j, base),
                    Sc::Arg(a) => {
                        if pushed {
                            if let Some(body) = self.op_arg_body(&a) {
                                let me = self.top();
                                self.node2wrapper.entry(key(&body)).or_default().push(me);
                            }
                        }
                    }
                    Sc::Opaque => {}
                }
                self.visit_all(args);
            }
            Call(id, args) => {
                if pushed {
                    let me = self.top();
                    self.calls.insert(me, *id);
                }
                self.walk_op(*id, args);
                self.visit_all(args);
            }
            RecFcn(id) => self.walk_rec_fcn(*id),
            Builtin(_, args) => self.visit_all(args),
            ApplyOp(f, args) => {
                self.visit(f);
                self.visit_all(args);
            }
            OpRef(id) => {
                let o = &self.spec.ops[*id];
                if let (Some(b), false) = (o.body.clone(), self.is_std(o.module)) {
                    if !self.ops_on_path.contains(id) {
                        let n = o.nargs;
                        self.ops_on_path.push(*id);
                        self.with_scope(vec![Sc::Opaque; n], |s| s.visit(&b));
                        self.ops_on_path.pop();
                    }
                }
            }
            LocalOpRef(k) => {
                if let Sc::Let(defs, j, base) = self.scope_at(*k) {
                    self.walk_let_def(&defs, j, base);
                }
            }
            Lambda(_, body) if body.span == ir.span && body.module == ir.module => {
                // An operator symbol as argument (`F(UNCHANGED)`).
                // The operator's application and its parameters.
                self.synthetic.insert(key(body));
                for a in ir_children(body) {
                    self.synthetic.insert(key(&a));
                }
            }
            Lambda(n, body) => {
                self.push_n(*n);
                self.visit(body);
                self.pop_n(*n);
            }
            Closed(e, _) => self.visit(e),
            SubstRef(n, e) => self.walk_subst(n, e),
            SubstPrime(_, e, None) => self.visit(e),
            SubstPrime(_, e, Some(sr)) => {
                // `v'`: the prime's argument is the reference `v` (the
                // substituted expression is walked at the substitution).
                if self.is_std(e.module) {
                    self.visit(sr);
                } else {
                    let id = self.new_node(key(e), Loc::of(e), Kind::Appl);
                    let parent = self.top();
                    let lvl = self.nodes[parent as usize].level + 1;
                    self.nodes[id as usize].level = lvl;
                    self.add_child(parent, id);
                    self.stack.push(id);
                    self.visit(sr);
                    self.stack.pop();
                }
            }
            Prime(a) | Not(a) | Unchanged(a) | Enabled(a) | Always(a) | Eventually(a) => {
                self.visit(a)
            }
            And(v) | Or(v) | Tuple(v) | SetEnum(v) | Times(v) => self.visit_all(v),
            Implies(a, b)
            | Equiv(a, b)
            | Eq(a, b)
            | Neq(a, b)
            | In(a, b)
            | NotIn(a, b)
            | FunSet(a, b)
            | FunApp(a, b)
            | LeadsTo(a, b)
            | WF(a, b)
            | SF(a, b)
            | BoxAction(a, b)
            | AngleAction(a, b)
            | Cdot(a, b) => {
                self.visit(a);
                self.visit(b);
            }
            If(c, a, b) => {
                self.visit(c);
                self.visit(a);
                self.visit(b);
            }
            Case(arms, other) => {
                for (g, e) in arms {
                    let loc = Loc {
                        span: Span {
                            line: g.span.line,
                            col: g.span.col,
                            end_line: e.span.end_line,
                            end_col: e.span.end_col,
                        },
                        module: g.module,
                    };
                    self.pair(g, loc, |s| {
                        s.visit(g);
                        s.visit(e);
                    });
                }
                if let Some(o) = other {
                    let mut span = o.span;
                    if let Some(src) = self
                        .sources
                        .get(o.module as usize)
                        .and_then(|s| s.as_deref())
                    {
                        if let Some((l, c)) = scan_back_other(src, o.span.line, o.span.col) {
                            span.line = l;
                            span.col = c;
                        }
                    }
                    let loc = Loc {
                        span,
                        module: o.module,
                    };
                    self.pair(o, loc, |s| s.visit(o));
                }
            }
            Let(defs, body) => {
                let base = self.scope.len();
                for j in 0..defs.len() {
                    self.scope.push(Sc::Let(defs.clone(), j, base));
                    let dk = match &defs[j].fcn {
                        Some((_, b)) => key(b) | TAG_FCN,
                        None => key(&defs[j].body),
                    };
                    self.let_ins.insert(dk, key(body));
                }
                // LetInNode.walkGraph: the LET context (a Hashtable), then the body.
                for j in java_hashtable_order(defs.iter().map(|d| d.name.as_str())) {
                    self.walk_let_def(defs, j, base);
                }
                self.visit(body);
                self.scope.truncate(base);
            }
            Forall(bounds, body) | Exists(bounds, body) => {
                let n = Self::slots(bounds);
                self.push_n(n);
                self.visit(body);
                self.pop_n(n);
                for b in bounds {
                    self.visit(b.set());
                }
            }
            Choose(b, body) => {
                let n = b.slots();
                self.push_n(n);
                self.visit(body);
                self.pop_n(n);
                self.visit(b.set());
            }
            ChooseUnbounded(body) => {
                self.push_n(1);
                self.visit(body);
                self.pop_n(1);
            }
            SetFilter(b, p) => {
                let n = b.slots();
                self.push_n(n);
                self.visit(p);
                self.pop_n(n);
                self.visit(b.set());
            }
            SetMap(body, bounds) | FunDef(bounds, body) => {
                let n = Self::slots(bounds);
                self.push_n(n);
                self.visit(body);
                self.pop_n(n);
                for b in bounds {
                    self.visit(b.set());
                }
            }
            Record(_, vals) | RecordSet(_, vals) => {
                for v in vals {
                    let mut span = v.span;
                    if let Some(src) = self
                        .sources
                        .get(v.module as usize)
                        .and_then(|s| s.as_deref())
                    {
                        if let Some((l, c)) = scan_back_field(src, v.span.line, v.span.col) {
                            span.line = l;
                            span.col = c;
                        }
                    }
                    let loc = Loc {
                        span,
                        module: v.module,
                    };
                    self.pair(v, loc, |s| s.visit(v));
                }
            }
            Except(f, upds) => {
                self.visit(f);
                for (path, v) in upds {
                    for p in path {
                        if let PathElem::Index(i) = p {
                            self.visit(i);
                        }
                    }
                    self.push_n(1);
                    self.visit(v);
                    self.pop_n(1);
                }
            }
            TemporalExists(n, body) | TemporalForall(n, body) => {
                self.push_n(*n);
                self.visit(body);
                self.pop_n(*n);
            }
        }
        if pushed {
            self.stack.pop();
        }
    }

    /// The expression a module instantiation substitutes for a parameter: one
    /// wrapper per action root (`ActionWrapper.putSubst`), walked at the
    /// SubstInNode, i.e. before the action's predicate.
    fn walk_subst(&mut self, name: &str, e: &IrRef) {
        let k = subst_key(name, e);
        let root = self.root;
        let (parent, pos) = self.subst_at;
        // Walked once per SubstInNode (the application of the instantiated
        // definition); the root keeps the last one (`ActionWrapper.putSubst`).
        if !self.substs_walked.insert((parent, k)) {
            return;
        }
        let saved_stack = std::mem::replace(&mut self.stack, vec![parent]);
        let before = self.nodes[parent as usize].children.len();
        let saved_scope = std::mem::take(&mut self.scope);
        self.visit(e);
        self.scope = saved_scope;
        self.stack = saved_stack;
        let p = &mut self.nodes[parent as usize];
        let added: Vec<u32> = p.children.drain(before..).collect();
        let first = added.first().copied().unwrap_or(NONE);
        // Substitutions are walked before the body of the SubstInNode.
        let pos = pos.min(p.children.len());
        for (i, c) in added.iter().enumerate() {
            p.children.insert(pos + i, *c);
        }
        self.subst_at.1 = pos + added.len();
        self.nodes[root as usize].map.insert(k, first);
    }

    /// A synthetic `$Pair` node keyed on `ir`.
    fn pair(&mut self, ir: &IrRef, loc: Loc, f: impl FnOnce(&mut Self)) {
        if self.is_std(ir.module) {
            f(self);
            return;
        }
        let id = self.new_node(key(ir) | TAG_PAIR, loc, Kind::Appl);
        let parent = self.top();
        let lvl = self.nodes[parent as usize].level + 1;
        self.nodes[id as usize].level = lvl;
        self.add_child(parent, id);
        self.stack.push(id);
        f(self);
        self.stack.pop();
    }

    /// The body an operator argument stands for (LAMBDA or operator name).
    fn op_arg_body(&self, a: &IrRef) -> Option<IrRef> {
        match &a.kind {
            IrKind::Lambda(_, body) => Some(body.clone()),
            IrKind::OpRef(id) => self.spec.ops[*id].body.clone(),
            _ => None,
        }
    }

    fn walk_op(&mut self, id: OpId, args: &[IrRef]) {
        let o = &self.spec.ops[id];
        let Some(body) = o.body.clone() else { return };
        if self.is_std(o.module) {
            return;
        }
        if self.ops_on_path.contains(&id) {
            // CoverageHashTable: a RECURSIVE operator is walked once per path;
            // the wrapper of the recursive call looks up the children of the
            // enclosing call (setRecursive).
            if let Some(me) = self.stack.last().copied() {
                let target =
                    self.stack.iter().rev().skip(1).copied().find(|w| {
                        self.nodes[*w as usize].key != 0 && self.call_target(*w) == Some(id)
                    });
                if let Some(t) = target {
                    if self.nodes[me as usize].recursive == NONE {
                        self.nodes[me as usize].recursive = t;
                    }
                }
            }
            return;
        }
        let mut sc = vec![Sc::Opaque; o.nargs.saturating_sub(args.len())];
        for a in args {
            sc.push(Sc::Arg(a.clone()));
        }
        self.ops_on_path.push(id);
        let saved = self.subst_at;
        if o.inst_action.is_some() {
            let top = self.top();
            self.subst_at = (top, self.nodes[top as usize].children.len());
        }
        self.with_scope(sc, |s| s.visit(&body));
        self.subst_at = saved;
        self.ops_on_path.pop();
    }

    fn call_target(&self, w: u32) -> Option<OpId> {
        self.calls.get(&w).copied()
    }

    /// `f[x \in S] == e`: the `RecFcn` node is the definition (OPCODE_rfs);
    /// its children are the body and the bounds.
    fn walk_rec_fcn(&mut self, id: OpId) {
        let o = &self.spec.ops[id];
        let Some((bounds, body)) = o.fcn.clone() else {
            return;
        };
        if self.is_std(o.module) || self.fcns_on_path.iter().any(|(i, _)| *i == id) {
            return;
        }
        let me = self.stack.last().copied().unwrap_or(NONE);
        self.fcns_on_path.push((id, me));
        let n = Self::slots(&bounds);
        self.with_scope(vec![Sc::Opaque; n], |s| s.visit(&body));
        self.with_scope(vec![], |s| {
            for b in &bounds {
                s.visit(b.set());
            }
        });
        self.fcns_on_path.pop();
    }

    fn walk_let_def(&mut self, defs: &Arc<Vec<LetDef>>, j: usize, base: usize) {
        let d = &defs[j];
        let n = defs.len();
        let mut sc: Vec<Sc> = self.scope[..base.min(self.scope.len())].to_vec();
        for i in 0..n {
            sc.push(Sc::Let(defs.clone(), i, base));
        }
        // A LET definition is only walked once per path (recursion).
        let k = key(&d.body);
        if self.lets_on_path.contains(&k) {
            return;
        }
        self.lets_on_path.push(k);
        match &d.fcn {
            Some((bounds, body)) => {
                // The definition `f[x \in S] == e` (OPCODE_rfs) is a node.
                let bounds = bounds.clone();
                let body = body.clone();
                let loc = Loc::of(&d.body);
                let pushed = !self.is_std(d.body.module);
                if pushed {
                    let id = self.new_node(key(&body) | TAG_FCN, loc, Kind::Appl);
                    let parent = self.top();
                    let lvl = self.nodes[parent as usize].level + 1;
                    self.nodes[id as usize].level = lvl;
                    self.add_child(parent, id);
                    self.stack.push(id);
                }
                let ns = Self::slots(&bounds);
                let mut sc2 = sc.clone();
                sc2.extend(std::iter::repeat_n(Sc::Opaque, ns));
                self.with_scope(sc2, |s| s.visit(&body));
                self.with_scope(sc, |s| {
                    for b in &bounds {
                        s.visit(b.set());
                    }
                });
                if pushed {
                    self.stack.pop();
                }
            }
            None => {
                let mut sc2 = sc;
                sc2.extend(std::iter::repeat_n(Sc::Opaque, d.arity));
                let body = d.body.clone();
                self.with_scope(sc2, |s| s.visit(&body));
            }
        }
        self.lets_on_path.pop();
    }
}

/// The direct operands of a synthetic operator application.
fn ir_children(ir: &IrRef) -> Vec<IrRef> {
    use IrKind::*;
    match &ir.kind {
        Prime(a) | Not(a) | Unchanged(a) | Enabled(a) | Always(a) | Eventually(a) => {
            vec![a.clone()]
        }
        And(v) | Or(v) | Builtin(_, v) => v.clone(),
        Implies(a, b)
        | Equiv(a, b)
        | Eq(a, b)
        | Neq(a, b)
        | In(a, b)
        | NotIn(a, b)
        | LeadsTo(a, b)
        | Cdot(a, b) => vec![a.clone(), b.clone()],
        _ => vec![],
    }
}

fn action_name(spec: &Spec, id: OpId) -> String {
    match &spec.ops[id].inst_action {
        Some((n, _, _)) => n.clone(),
        None => spec.ops[id].name.clone(),
    }
}

/// `Spec.getPrimedLocs`: locations of `x' = e` / `x' \in e`, of the
/// variables of `UNCHANGED` tuples, and of the subscript of `[A]_v`.
/// The scope of [`collect_primed`]: an operator's arguments resolve to the
/// argument expressions (`getOpContext`), in the caller's scope.
#[derive(Clone)]
enum PSc {
    Opaque,
    Arg(IrRef, std::rc::Rc<Vec<PSc>>),
}

fn psc_at(scope: &[PSc], k: usize) -> PSc {
    if k < scope.len() {
        scope[scope.len() - 1 - k].clone()
    } else {
        PSc::Opaque
    }
}

/// `Spec.collectPrimedLocs`.
fn collect_primed(
    spec: &Spec,
    ir: &IrRef,
    out: &mut HashSet<Loc>,
    path: &mut Vec<OpId>,
    scope: &mut Vec<PSc>,
) {
    use IrKind::*;
    match &ir.kind {
        FunApp(f, _) => collect_primed(spec, f, out, path, scope),
        If(_, a, b) => {
            collect_primed(spec, a, out, path, scope);
            collect_primed(spec, b, out, path, scope);
        }
        Case(arms, other) => {
            for (_, e) in arms {
                collect_primed(spec, e, out, path, scope);
            }
            if let Some(o) = other {
                collect_primed(spec, o, out, path, scope);
            }
        }
        Eq(l, _) | In(l, _) => {
            if is_primed_var(spec, l, scope) {
                out.insert(Loc::of(ir));
            }
        }
        And(v) | Or(v) => {
            for i in v {
                collect_primed(spec, i, out, path, scope);
            }
        }
        Implies(a, b) => {
            collect_primed(spec, a, out, path, scope);
            collect_primed(spec, b, out, path, scope);
        }
        Exists(bs, b) | Forall(bs, b) => {
            let n: usize = bs.iter().map(|x| x.slots()).sum();
            let l = scope.len();
            scope.extend(std::iter::repeat_n(PSc::Opaque, n));
            collect_primed(spec, b, out, path, scope);
            scope.truncate(l);
        }
        Unchanged(e) => collect_unchanged(spec, e, out),
        AngleAction(a, _) => collect_primed(spec, a, out, path, scope),
        BoxAction(a, v) => {
            collect_primed(spec, a, out, path, scope);
            out.insert(Loc::of(v));
        }
        Let(defs, b) => {
            let l = scope.len();
            scope.extend(std::iter::repeat_n(PSc::Opaque, defs.len()));
            collect_primed(spec, b, out, path, scope);
            scope.truncate(l);
        }
        Closed(b, _) => collect_primed(spec, b, out, path, &mut vec![]),
        Local(k) => {
            if let PSc::Arg(a, sc) = psc_at(scope, *k) {
                collect_primed(spec, &a, out, path, &mut (*sc).clone());
            }
        }
        Call(id, args) => {
            if path.contains(id) {
                return;
            }
            let o = &spec.ops[*id];
            if let Some(b) = &o.body {
                let caller = std::rc::Rc::new(scope.clone());
                let mut sc = vec![PSc::Opaque; o.nargs.saturating_sub(args.len())];
                sc.extend(args.iter().map(|a| PSc::Arg(a.clone(), caller.clone())));
                path.push(*id);
                collect_primed(spec, b, out, path, &mut sc);
                path.pop();
            }
        }
        _ => {}
    }
}

fn is_primed_var(spec: &Spec, l: &IrRef, scope: &[PSc]) -> bool {
    match &l.kind {
        IrKind::PrimedVar(_) => true,
        IrKind::SubstPrime(..) => true,
        IrKind::Prime(e) => unprimed_is_var(spec, e, scope, 0),
        _ => false,
    }
}

fn unprimed_is_var(spec: &Spec, e: &IrRef, scope: &[PSc], depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    match &e.kind {
        IrKind::Var(_) => true,
        IrKind::SubstRef(_, i) => unprimed_is_var(spec, i, &[], depth + 1),
        IrKind::Local(k) => match psc_at(scope, *k) {
            PSc::Arg(a, sc) => unprimed_is_var(spec, &a, &sc, depth + 1),
            PSc::Opaque => false,
        },
        IrKind::Call(id, a) if a.is_empty() => match &spec.ops[*id].body {
            Some(b) => unprimed_is_var(spec, b, &[], depth + 1),
            None => false,
        },
        _ => false,
    }
}

fn collect_unchanged(spec: &Spec, e: &IrRef, out: &mut HashSet<Loc>) {
    match &e.kind {
        IrKind::Var(_) => {
            out.insert(Loc::of(e));
        }
        // `opName.getVarLoc() >= 0`: the name of a state variable.
        IrKind::SubstRef(n, _) if spec.var_index(n).is_some() => {
            out.insert(Loc::of(e));
        }
        IrKind::SubstRef(_, i) => collect_unchanged(spec, i, out),
        IrKind::Tuple(items) => {
            for i in items {
                collect_unchanged(spec, i, out);
            }
        }
        IrKind::Call(id, a) if a.is_empty() => {
            if let Some(b) = &spec.ops[*id].body {
                collect_unchanged(spec, b, out);
            }
        }
        _ => {}
    }
}

/// An action's predicate and operator: the body of a zero-arity definition
/// (`Action(def.getBody(), ..., def)`).
pub fn unwrap_pred(spec: &Spec, ir: &IrRef) -> (IrRef, Option<OpId>) {
    match &ir.kind {
        IrKind::Closed(e, _) => unwrap_pred(spec, e),
        IrKind::Call(id, a) if a.is_empty() && spec.ops[*id].body.is_some() => {
            (spec.ops[*id].body.clone().unwrap(), Some(*id))
        }
        _ => (ir.clone(), None),
    }
}

/// `CostModelCreator.create`.
pub fn create(a: Actions) {
    let spec = a.spec;
    let std_modules = spec
        .module_names
        .iter()
        .map(|n| {
            matches!(
                n.as_str(),
                "FiniteSets"
                    | "Sequences"
                    | "Bags"
                    | "Naturals"
                    | "Integers"
                    | "Reals"
                    | "RealTime"
                    | "Randomization"
                    | "TLC"
            )
        })
        .collect();
    // getPrimedLocs over the next-state relation (its sub-actions).
    let mut primed_locs = HashSet::new();
    for (n, _) in &a.actions {
        collect_primed(spec, n, &mut primed_locs, &mut vec![], &mut vec![]);
    }
    let mut c = Creator {
        spec,
        nodes: vec![],
        root_of: vec![],
        appl_lits: HashSet::new(),
        synthetic: HashSet::new(),
        sources: &a.sources,
        pred_locs: &a.pred_locs,
        std_modules,
        primed_locs,
        root: 0,
        stack: vec![],
        scope: vec![],
        ops_on_path: vec![],
        fcns_on_path: vec![],
        node2wrapper: HashMap::new(),
        calls: HashMap::new(),
        lets_on_path: vec![],
        preds: HashMap::new(),
        subst_at: (0, 0),
        let_ins: HashMap::new(),
        substs_walked: HashSet::new(),
    };
    let mut inits = vec![];
    for i in &a.inits {
        let (p, op) = unwrap_pred(spec, i);
        inits.push(c.action(&p, op, Relation::Init));
    }
    let mut actions = vec![];
    let mut by_pred: HashMap<usize, u32> = HashMap::new();
    for (p, op) in &a.actions {
        let r = match by_pred.get(&key(p)) {
            Some(r) => *r,
            None => {
                let r = c.action(p, *op, Relation::Next);
                by_pred.insert(key(p), r);
                r
            }
        };
        actions.push(r);
    }
    let props = |v: &[(IrRef, Option<OpId>)], rel: Relation, c: &mut Creator| -> Vec<u32> {
        v.iter().map(|(p, op)| c.action(p, *op, rel)).collect()
    };
    let invariants = props(&a.invariants, Relation::Prop, &mut c);
    let action_constraints = props(&a.action_constraints, Relation::Constraint, &mut c);
    let constraints = props(&a.constraints, Relation::Constraint, &mut c);
    let implied_inits = props(&a.implied_inits, Relation::Prop, &mut c);
    let implied_actions = props(&a.implied_actions, Relation::Prop, &mut c);
    let vars = a
        .vars
        .iter()
        .map(|(n, sp, m)| {
            (
                n.clone(),
                Loc {
                    span: *sp,
                    module: *m,
                },
                Mutex::new(vec![0u8; 1 << HLL_B]),
            )
        })
        .collect();
    let model = Model {
        nodes: c.nodes,
        root_of: c.root_of,
        module_names: a.display_names.clone(),
        appl_lits: c.appl_lits,
        synthetic: c.synthetic,
        inits,
        actions,
        invariants,
        constraints,
        action_constraints,
        implied_inits,
        implied_actions,
        vars,
        mismatches: Mutex::new(HashSet::new()),
        preds: c.preds,
    };
    *MODEL.write().unwrap_or_else(|e| e.into_inner()) = Some(Arc::new(model));
    *START.lock().unwrap_or_else(|e| e.into_inner()) = Some(std::time::Instant::now());
    GEN.fetch_add(1, Relaxed);
    clear_values();
}

// -------------------------------------------------------------- reporting

#[derive(Clone, Copy, PartialEq, Eq)]
enum Calc {
    Fresh,
    Cached,
}

fn push_pair(v: &mut Vec<(u64, u64)>, p: (u64, u64)) {
    if !v.contains(&p) {
        v.push(p);
    }
}

impl Model {
    fn snap(&self, id: u32) -> std::sync::MutexGuard<'_, Snap> {
        self.nodes[id as usize]
            .snap
            .lock()
            .unwrap_or_else(|e| e.into_inner())
    }

    fn eval_count(&self, id: u32, c: Calc) -> u64 {
        match c {
            Calc::Fresh => self.nodes[id as usize].stats.load(Relaxed),
            Calc::Cached => self.snap(id).eval,
        }
    }

    fn second_count(&self, id: u32, c: Calc) -> u64 {
        match c {
            Calc::Fresh => self.nodes[id as usize].secondary.load(Relaxed),
            Calc::Cached => self.snap(id).second,
        }
    }

    fn collect_children(&self, id: u32, result: &mut Vec<(u64, u64)>, c: Calc) {
        let children = self.nodes[id as usize].children.clone();
        for ch in children {
            self.collect_and_freeze(ch, result, c);
        }
    }

    fn collect_and_freeze(&self, id: u32, result: &mut Vec<(u64, u64)>, c: Calc) {
        if c == Calc::Fresh {
            let e = self.eval_count(id, Calc::Fresh);
            let s = self.second_count(id, Calc::Fresh);
            let mut cc = vec![];
            if e > 0 || s > 0 || self.nodes[id as usize].primed {
                push_pair(&mut cc, (e, s));
            }
            self.collect_children(id, &mut cc, Calc::Fresh);
            let mut sn = self.snap(id);
            sn.eval = e;
            sn.second = s;
            sn.child_counts = cc;
        }
        let cc = self.snap(id).child_counts.clone();
        for p in cc {
            push_pair(result, p);
        }
    }

    fn print_self_count(&self, id: u32, level: u32, count: u64) {
        crate::mp::print_message(
            crate::ec::TLC_COVERAGE_VALUE,
            &[
                format!(
                    "{}{}",
                    "|".repeat(level as usize),
                    self.loc_string(&self.nodes[id as usize].loc)
                ),
                count.to_string(),
            ],
        );
    }

    fn print_self_cost(&self, id: u32, level: u32, count: u64, cost: u64) {
        crate::mp::print_message(
            crate::ec::TLC_COVERAGE_VALUE_COST,
            &[
                format!(
                    "{}{}",
                    "|".repeat(level as usize),
                    self.loc_string(&self.nodes[id as usize].loc)
                ),
                count.to_string(),
                cost.to_string(),
            ],
        );
    }

    fn print_self(&self, id: u32, level: u32) {
        let n = &self.nodes[id as usize];
        let s = n.secondary.load(Relaxed);
        let e = n.stats.load(Relaxed);
        if s > 0 {
            self.print_self_cost(id, level, e, s);
        } else {
            self.print_self_count(id, level, e);
        }
    }

    fn print_children(&self, id: u32, level: u32) {
        let children = self.nodes[id as usize].children.clone();
        for ch in children {
            self.print(ch, level, Calc::Cached);
        }
    }

    /// `OpApplNodeWrapper.print` / `UnchangedOpApplNodeWrapper.print`.
    fn print(&self, id: u32, mut level: u32, fresh: Calc) {
        let mut collected = vec![];
        self.collect_children(id, &mut collected, fresh);
        let n = &self.nodes[id as usize];
        if let Kind::Unchanged = n.kind {
            collected.retain(|p| *p != (0, 0));
            if collected.is_empty() {
                self.print_self(id, level);
            } else {
                let first = java_hashset_first(&collected);
                self.print_self_count(id, level, n.stats.load(Relaxed).max(first.0));
            }
            return;
        }
        let primed = n.primed;
        if collected.is_empty() {
            if self.eval_count(id, fresh) == 0 && !primed {
                return;
            }
            self.print_self(id, level);
            return;
        }
        let node = (self.eval_count(id, fresh), self.second_count(id, fresh));
        let is_zero = |p: (u64, u64)| p.0 == 0 && p.1 == 0;
        if collected.len() == 1 {
            let cc = collected[0];
            if cc.0 < node.0 {
                self.print_self(id, level);
                level += 1;
                self.print_children(id, level);
                return;
            }
            if !primed && is_zero(node) && !is_zero(cc) {
                if cc.1 == 0 {
                    self.print_self_count(id, level, cc.0);
                } else {
                    self.print_self_cost(id, level, cc.0, cc.1);
                }
                return;
            }
            if is_zero(node) && is_zero(cc) {
                if primed {
                    self.print_self(id, level);
                    level += 1;
                }
                self.print_children(id, level);
                return;
            }
            if node == cc {
                self.print_self(id, level);
                return;
            }
        }
        if !is_zero(node) || primed {
            self.print_self(id, level);
            level += 1;
        }
        self.print_children(id, level);
    }

    fn print_location(&self, info: &RootInfo) -> String {
        match (&info.name, &info.decl) {
            (Some(name), Some(decl)) => {
                if info.body == Some(info.pred) {
                    format!("<{} {}>", name, self.loc_string(decl))
                } else {
                    let a = info.pred.span;
                    format!(
                        "<{} {} ({} {} {} {})>",
                        name,
                        self.loc_string(decl),
                        a.line,
                        a.col,
                        a.end_line,
                        a.end_col.saturating_sub(1)
                    )
                }
            }
            _ => format!("<Action {}>", self.loc_string(&info.pred)),
        }
    }

    /// `ActionWrapper.report`.
    fn report_root(&self, r: u32) {
        use crate::ec;
        let n = &self.nodes[r as usize];
        let Kind::Root(info) = &n.kind else { return };
        let e = n.stats.load(Relaxed);
        let s = n.secondary.load(Relaxed);
        let loc = self.print_location(info);
        match info.relation {
            Relation::Prop => crate::mp::print_message(ec::TLC_COVERAGE_PROPERTY, &[loc]),
            Relation::Init => crate::mp::print_message(
                ec::TLC_COVERAGE_INIT,
                &[loc, e.to_string(), (e + s).to_string()],
            ),
            Relation::Constraint => crate::mp::print_message(
                ec::TLC_COVERAGE_CONSTRAINT,
                &[loc, s.to_string(), (e + s).to_string()],
            ),
            Relation::Next => crate::mp::print_message(
                ec::TLC_COVERAGE_NEXT,
                &[loc, s.to_string(), e.to_string()],
            ),
        }
        let children = n.children.clone();
        for ch in children {
            self.print(ch, 0, Calc::Fresh);
        }
    }

    fn pred_loc(&self, r: u32) -> Loc {
        match &self.nodes[r as usize].kind {
            Kind::Root(i) => i.pred,
            _ => self.nodes[r as usize].loc,
        }
    }
}

static START: Mutex<Option<std::time::Instant>> = Mutex::new(None);

/// `AbstractChecker.reportCoverage`: report if coverage is enabled.
pub fn report_now() {
    if !on() {
        return;
    }
    let start = START
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .unwrap_or_else(std::time::Instant::now);
    report(start);
}

/// `CostModelCreator.report(tool, startTime)`.
pub fn report(start: std::time::Instant) {
    use crate::ec;
    let Some(m) = model() else { return };
    if m.actions.is_empty() {
        return;
    }
    crate::mp::print_message(ec::TLC_COVERAGE_START, &[]);
    for (name, loc, regs) in &m.vars {
        let count = hll_count(&regs.lock().unwrap_or_else(|e| e.into_inner()));
        if count >= 0 {
            crate::mp::print_message(
                ec::TLC_COVERAGE_VAR,
                &[name.clone(), m.loc_string(loc), count.to_string()],
            );
        }
    }
    for r in &m.inits {
        m.report_root(*r);
    }
    // Next-state actions in the order of their location (a TreeSet).
    let mut sorted: Vec<(Loc, u32)> = vec![];
    for r in &m.actions {
        let l = m.pred_loc(*r);
        if !sorted.iter().any(|(x, _)| *x == l) {
            sorted.push((l, *r));
        }
    }
    sorted.sort_by(|a, b| {
        let ma = m
            .module_names
            .get(a.0.module as usize)
            .cloned()
            .unwrap_or_default();
        let mb = m
            .module_names
            .get(b.0.module as usize)
            .cloned()
            .unwrap_or_default();
        ma.cmp(&mb).then(
            (
                a.0.span.line,
                a.0.span.col,
                a.0.span.end_line,
                a.0.span.end_col,
            )
                .cmp(&(
                    b.0.span.line,
                    b.0.span.col,
                    b.0.span.end_line,
                    b.0.span.end_col,
                )),
        )
    });
    let mut reported = HashSet::new();
    for (_, r) in sorted {
        if reported.insert(r) {
            m.report_root(r);
        }
    }
    for r in m
        .invariants
        .iter()
        .chain(&m.action_constraints)
        .chain(&m.constraints)
        .chain(&m.implied_inits)
        .chain(&m.implied_actions)
    {
        m.report_root(*r);
    }
    if start.elapsed().as_millis() > 5 * 60 * 1000 {
        crate::mp::print_message(ec::TLC_COVERAGE_END_OVERHEAD, &[]);
    } else {
        crate::mp::print_message(ec::TLC_COVERAGE_END, &[]);
    }
}

/// The first element in the iteration order of a `java.util.HashSet<Pair>`.
fn java_hashset_first(v: &[(u64, u64)]) -> (u64, u64) {
    let lh = |x: u64| (x ^ (x >> 32)) as u32 as i32;
    let hash = |p: &(u64, u64)| -> i32 {
        let h = 31i32.wrapping_mul(31i32.wrapping_add(lh(p.0)));
        h.wrapping_add(lh(p.1))
    };
    let mut cap = 16usize;
    while v.len() > cap * 3 / 4 {
        cap *= 2;
    }
    let bucket = |p: &(u64, u64)| {
        let h = hash(p) as u32;
        ((h ^ (h >> 16)) as usize) & (cap - 1)
    };
    let mut best = v[0];
    for p in v {
        if bucket(p) < bucket(&best) {
            best = *p;
        }
    }
    best
}

/// Iteration order of the keys of a `java.util.Hashtable<String, _>`
/// populated with `names` in order (default capacity 11, load factor .75).
fn java_hashtable_order<'a>(names: impl Iterator<Item = &'a str>) -> Vec<usize> {
    let names: Vec<&str> = names.collect();
    let hash = |s: &str| -> i32 {
        let mut h: i32 = 0;
        for u in s.encode_utf16() {
            h = h.wrapping_mul(31).wrapping_add(u as i32);
        }
        h
    };
    let mut cap = 11usize;
    let mut table: Vec<Vec<usize>> = vec![vec![]; cap];
    let mut count = 0usize;
    for (i, n) in names.iter().enumerate() {
        let h = hash(n);
        // Hashtable.put replaces an existing key.
        if table.iter().flatten().any(|j| names[*j] == *n) {
            continue;
        }
        if count >= (cap as f64 * 0.75) as usize {
            // rehash: old buckets from the top, each chain in order, inserted at the head.
            let ncap = cap * 2 + 1;
            let mut nt: Vec<Vec<usize>> = vec![vec![]; ncap];
            for b in (0..cap).rev() {
                for &j in &table[b] {
                    let idx = ((hash(names[j]) & 0x7FFF_FFFF) as usize) % ncap;
                    nt[idx].insert(0, j);
                }
            }
            table = nt;
            cap = ncap;
        }
        let idx = ((h & 0x7FFF_FFFF) as usize) % cap;
        table[idx].insert(0, i);
        count += 1;
    }
    let mut out = vec![];
    for b in (0..cap).rev() {
        out.extend(table[b].iter().copied());
    }
    out
}

// ------------------------------------------------------- source scanning

/// The characters of a line with their (tab-expanded, SANY) columns.
fn line_cols(l: &str) -> Vec<(u32, char)> {
    let mut col = 1u32;
    let mut v = vec![];
    for ch in l.chars() {
        v.push((col, ch));
        col = if ch == '\t' {
            (col - 1) / 8 * 8 + 9
        } else {
            col + 1
        };
    }
    v.push((col, '\n'));
    v
}

/// Character at a 1-based (line, column).
fn char_at(src: &str, line: u32, col: u32) -> Option<char> {
    let l = src.split('\n').nth(line.checked_sub(1)? as usize)?;
    line_cols(l)
        .into_iter()
        .find(|(c, _)| *c == col)
        .map(|x| x.1)
}

/// Characters of the source from (line, col) on, with their positions.
fn chars_from(src: &str, line: u32, col: u32) -> impl Iterator<Item = (u32, u32, char)> + '_ {
    src.split('\n')
        .enumerate()
        .skip(line.saturating_sub(1) as usize)
        .flat_map(move |(li, l)| {
            let ln = li as u32 + 1;
            line_cols(l)
                .into_iter()
                .filter(move |(c, _)| ln != line || *c >= col)
                .map(move |(c, ch)| (ln, c, ch))
        })
}

/// End (exclusive column) of a definition's left-hand side: the last
/// non-blank character before `==`.
fn scan_lhs_end(src: &str, line: u32, col: u32) -> Option<(u32, u32)> {
    let mut last: Option<(u32, u32)> = None;
    let mut prev_eq: Option<(u32, u32)> = None;
    let mut depth = 0i32;
    for (l, c, ch) in chars_from(src, line, col) {
        if ch == '=' && depth == 0 {
            if prev_eq.is_some() {
                return last.map(|(l, c)| (l, c + 1));
            }
            prev_eq = Some((l, c));
            continue;
        }
        if let Some(pe) = prev_eq.take() {
            // a single '=' (e.g. in an infix operator name): part of the LHS
            last = Some(pe);
        }
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            _ => {}
        }
        if !ch.is_whitespace() {
            last = Some((l, c));
        }
    }
    None
}

/// End (exclusive column) of the identifier starting at (line, col).
fn scan_ident_end(src: &str, line: u32, col: u32) -> Option<(u32, u32)> {
    let mut end = None;
    for (l, c, ch) in chars_from(src, line, col) {
        if ch.is_alphanumeric() || ch == '_' {
            end = Some((l, c + 1));
        } else {
            break;
        }
    }
    end
}

/// Characters before (line, col), last first.
fn chars_before(src: &str, line: u32, col: u32) -> Vec<(u32, u32, char)> {
    let mut v = vec![];
    for (li, l) in src.split('\n').enumerate() {
        let ln = li as u32 + 1;
        if ln > line {
            break;
        }
        for (c, ch) in line_cols(l) {
            if ln == line && c >= col {
                break;
            }
            v.push((ln, c, ch));
        }
    }
    v.reverse();
    v
}

/// Start of `OTHER -> e` given the start of `e`.
fn scan_back_other(src: &str, line: u32, col: u32) -> Option<(u32, u32)> {
    let v = chars_before(src, line, col);
    let mut it = v.iter().skip_while(|x| x.2.is_whitespace());
    let a = it.next()?;
    let b = it.next()?;
    if !(a.2 == '>' && b.2 == '-') {
        return None;
    }
    let mut it = it.skip_while(|x| x.2.is_whitespace());
    let mut start = None;
    for _ in 0..5 {
        start = it.next();
    }
    start.map(|x| (x.0, x.1))
}

/// Start of `name |-> e` / `name : e` (record field) given the start of `e`.
fn scan_back_field(src: &str, line: u32, col: u32) -> Option<(u32, u32)> {
    let v = chars_before(src, line, col);
    let mut it = v.iter().skip_while(|x| x.2.is_whitespace()).peekable();
    let a = it.next()?;
    match a.2 {
        '>' => {
            it.next()?;
            it.next()?;
        }
        ':' => {}
        _ => return None,
    }
    let it = it.skip_while(|x| x.2.is_whitespace());
    let mut start = None;
    for x in it {
        if x.2.is_alphanumeric() || x.2 == '_' {
            start = Some((x.0, x.1));
        } else {
            break;
        }
    }
    start
}

/// The cost model of a zero-arity LET definition's LazyValue
/// (`cm.get(body)`, where an `ActionWrapper` maps a LetInNode to its body).
pub fn lazy_cm(cm: u32, body: &IrRef) -> u32 {
    if cm == NONE {
        return NONE;
    }
    let Some(m) = model() else { return NONE };
    if is_appl(body) {
        return get_in(&m, cm, key(body), Some(body));
    }
    if let (Kind::Root(_), IrKind::Let(_, b)) = (&m.nodes[cm as usize].kind, &body.kind) {
        if let Some(c) = m.nodes[cm as usize].map.get(&key(b)) {
            return *c;
        }
    }
    cm
}

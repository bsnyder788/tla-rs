//! Resolved intermediate representation evaluated by TLC.

use crate::value::Value;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use tla_front::ast::Span;

pub type OpId = usize;
pub type IrRef = Arc<Ir>;

#[derive(Debug)]
pub struct Ir {
    pub kind: IrKind,
    pub span: Span,
    /// Index into `Spec::modules` names, for error locations.
    pub module: u32,
    /// May (transitively) reference primed variables; set by a post-pass.
    pub primed: AtomicBool,
    /// May (transitively) reference state variables; set by a post-pass.
    pub state: AtomicBool,
    /// The value of a set of literals (`{"Done", "idle"}`), built on its first
    /// evaluation and reused (see [`Ir::literal_set`]).
    pub folded: std::sync::OnceLock<Value>,
}

impl Ir {
    pub fn new(kind: IrKind, span: Span, module: u32) -> IrRef {
        // A literal (e.g. a configuration value substituted for a constant) lives as long
        // as the spec and is cloned at every evaluation. (Literals made while checking are
        // scalars, which have nothing to make immortal.)
        if let IrKind::Lit(v) = &kind {
            v.make_immortal();
        }
        Arc::new(Ir {
            kind,
            span,
            module,
            primed: AtomicBool::new(true),
            state: AtomicBool::new(true),
            folded: std::sync::OnceLock::new(),
        })
    }

    /// For `{a, b, ...}` whose elements are all literals: its value, the same as evaluating
    /// it gives (TLC's unnormalized `SetEnumValue`), built once. Evaluating it again
    /// allocated a set every time (e.g. `pc[p] \notin {"Done", "idle"}` in every state).
    /// Only while nothing observes evaluation (coverage, the debugger: they see the
    /// elements evaluated).
    #[inline]
    pub fn literal_set(&self) -> Option<&Value> {
        let IrKind::SetEnum(items) = &self.kind else { return None };
        if crate::eval::HOOKS.load(Ordering::Relaxed) != 0 || crate::coverage::on() {
            return None;
        }
        if let Some(v) = self.folded.get() {
            return Some(v);
        }
        let mut elems = Vec::with_capacity(items.len());
        for i in items {
            match &i.kind {
                IrKind::Lit(v) => elems.push(v.clone()),
                _ => return None,
            }
        }
        let v = Value::set_enum(elems, false);
        v.make_immortal();
        Some(self.folded.get_or_init(|| v))
    }
    #[inline]
    pub fn is_primed(&self) -> bool {
        self.primed.load(Ordering::Relaxed)
    }
    #[inline]
    pub fn uses_state(&self) -> bool {
        self.state.load(Ordering::Relaxed)
    }
}

#[derive(Debug, Clone)]
pub enum BoundIr {
    /// `n` identifiers bound to elements of `set` (each pushes one slot).
    Names(usize, IrRef),
    /// `<<a, b>> \in S`: pushes `n` slots from tuple components.
    Tuple(usize, IrRef),
}

impl BoundIr {
    pub fn slots(&self) -> usize {
        match self {
            BoundIr::Names(n, _) | BoundIr::Tuple(n, _) => *n,
        }
    }
    pub fn set(&self) -> &IrRef {
        match self {
            BoundIr::Names(_, s) | BoundIr::Tuple(_, s) => s,
        }
    }
}

#[derive(Debug, Clone)]
pub enum PathElem {
    Field(Value),
    Index(IrRef),
}

#[derive(Debug, Clone)]
pub struct LetDef {
    pub name: String,
    pub arity: usize,
    pub body: IrRef,
    /// Recursive function definition `f[x \in S] == e` (bounds, body).
    pub fcn: Option<(Vec<BoundIr>, IrRef)>,
}

#[derive(Debug)]
pub enum IrKind {
    Lit(Value),
    Var(usize),
    PrimedVar(usize),
    /// `e'` for a non-variable expression.
    Prime(IrRef),
    /// `v'` where `v` is a variable of an INSTANCE'd module substituted by an
    /// expression: (instance variable name, compiled `e'`). Evaluates like the
    /// prime; in ENABLED, Java binds `v' = e` by the variable's *name*. The
    /// last field is the reference `v` itself (a `SubstRef`; for coverage,
    /// which counts `v` and the substitution's LazyValue under the prime).
    SubstPrime(String, IrRef, Option<IrRef>),
    /// Reference to a substituted INSTANCE variable/constant (name, compiled
    /// substitution). Evaluates like the substitution, except inside ENABLED
    /// where a primed reference sees name-based bindings (TLCStateFun).
    SubstRef(String, IrRef),
    /// De Bruijn index into the environment (0 = innermost).
    Local(usize),
    /// Call a user-defined operator.
    Call(OpId, Vec<IrRef>),
    /// Call an operator stored in a local slot (operator parameter or LET op).
    CallLocal(usize, Vec<IrRef>),
    /// Apply a builtin operator to eagerly evaluated arguments.
    Builtin(crate::builtins::Bi, Vec<IrRef>),
    /// Operator used as a value (higher-order argument).
    OpRef(OpId),
    BuiltinRef(crate::builtins::Bi),
    LocalOpRef(usize),
    Lambda(usize, IrRef),
    /// Apply an operator-valued expression to arguments.
    ApplyOp(IrRef, Vec<IrRef>),
    /// An expression closed over its own environment (e.g. an initial
    /// predicate obtained by expanding an operator call with arguments).
    Closed(IrRef, crate::eval::Env),
    And(Vec<IrRef>),
    Or(Vec<IrRef>),
    Not(IrRef),
    Implies(IrRef, IrRef),
    Equiv(IrRef, IrRef),
    Eq(IrRef, IrRef),
    Neq(IrRef, IrRef),
    In(IrRef, IrRef),
    NotIn(IrRef, IrRef),
    If(IrRef, IrRef, IrRef),
    Case(Vec<(IrRef, IrRef)>, Option<IrRef>),
    /// LET: pushes one slot per definition (in order) then evaluates body.
    Let(Arc<Vec<LetDef>>, IrRef),
    Forall(Vec<BoundIr>, IrRef),
    Exists(Vec<BoundIr>, IrRef),
    Choose(BoundIr, IrRef),
    /// Unbounded CHOOSE x : P (only usable with special forms).
    ChooseUnbounded(IrRef),
    /// An expression TLC compiles but cannot evaluate (e.g. an unbounded
    /// quantifier): evaluating it raises `Assert.fail(msg)`.
    Fail(String),
    SetEnum(Vec<IrRef>),
    SetFilter(BoundIr, IrRef),
    SetMap(IrRef, Vec<BoundIr>),
    Tuple(Vec<IrRef>),
    FunDef(Vec<BoundIr>, IrRef),
    FunSet(IrRef, IrRef),
    FunApp(IrRef, IrRef),
    Record(crate::value::RecordShape, Vec<IrRef>),
    RecordSet(Vec<crate::value::IStr>, Vec<IrRef>),
    /// EXCEPT: each update evaluates its value with `@` bound as slot 0.
    Except(IrRef, Vec<(Vec<PathElem>, IrRef)>),
    Times(Vec<IrRef>),
    Unchanged(IrRef),
    Enabled(IrRef),
    BoxAction(IrRef, IrRef),
    AngleAction(IrRef, IrRef),
    Always(IrRef),
    Eventually(IrRef),
    LeadsTo(IrRef, IrRef),
    WF(IrRef, IrRef),
    SF(IrRef, IrRef),
    TemporalExists(usize, IrRef),
    TemporalForall(usize, IrRef),
    Cdot(IrRef, IrRef),
    /// Reference to a (possibly recursive) top-level function definition.
    RecFcn(OpId),
}

/// The bound variable names of a function constructor or function
/// definition, by its body (`FcnParams.formals`, for `FcnLambdaValue`'s
/// `-terse` string): per bound, whether it is a tuple pattern and its names.
/// The flag: a recursive function definition (`OPCODE_rfs`).
pub type ParamNames = Arc<(Vec<(bool, Vec<String>)>, bool)>;

static PARAM_NAMES: std::sync::Mutex<
    Option<std::collections::HashMap<usize, (IrRef, ParamNames)>>,
> = std::sync::Mutex::new(None);

/// Record the parameter names of the function whose body is `body`.
pub fn set_param_names(body: &IrRef, names: Vec<(bool, Vec<String>)>, recursive: bool) {
    let mut m = PARAM_NAMES.lock().unwrap();
    m.get_or_insert_with(Default::default).insert(
        Arc::as_ptr(body) as usize,
        (body.clone(), Arc::new((names, recursive))),
    );
}

/// The parameter names recorded by [`set_param_names`].
pub fn param_names(body: &IrRef) -> Option<ParamNames> {
    let m = PARAM_NAMES.lock().unwrap();
    m.as_ref()?
        .get(&(Arc::as_ptr(body) as usize))
        .map(|(_, n)| n.clone())
}

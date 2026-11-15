//! Expression evaluator (port of `tlc2.tool.impl.Tool.eval*` and the builtin
//! modules in `tlc2.module`).

use crate::builtins::Bi;
use crate::compile::Spec;
use crate::ec;
use crate::ir::*;
use crate::value::*;
use std::sync::{Arc, Mutex, OnceLock};

// ------------------------------------------------------------------ env

#[derive(Clone, Default, Debug)]
pub struct Env(pub Option<Arc<EnvNode>>);

/// An environment node holding one or more slots in a single allocation
/// (`Arc<EnvNodeOf<[Slot; K]>>` coerces to `Arc<EnvNode>`). A call's arguments
/// are pushed as one node. `slots[len - 1]` is the innermost slot.
#[derive(Debug)]
pub struct EnvNodeOf<S: ?Sized> {
    pub next: Env,
    pub slots: S,
}
pub type EnvNode = EnvNodeOf<[Slot]>;

#[derive(Debug)]
pub enum Slot {
    Val(Value),
    /// A lazily evaluated operator argument (TLC's `LazyValue`), stored inline
    /// in its environment node.
    Thunk(Thunk),
    /// j-th definition of a LET group (`defs`).
    Let(Arc<Vec<LetDef>>, usize, OnceLock<Value>),
    /// The same argument as the `Thunk` slot it points to (node, index): an
    /// argument passed straight through to another operator, sharing its
    /// cache like a shared `LazyValue`. Never points at a `Fwd`.
    Fwd(Arc<EnvNode>, u32),
}

impl Slot {
    /// The slot, following a `Fwd` to the argument it shares.
    #[inline]
    pub fn resolved(&self) -> &Slot {
        match self {
            Slot::Fwd(n, i) => &n.slots[*i as usize],
            s => s,
        }
    }
}

#[derive(Debug)]
pub struct Thunk {
    pub ir: IrRef,
    pub env: Env,
    pub cache: OnceLock<Value>,
}

impl Env {
    pub fn empty() -> Env {
        Env(None)
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
    #[inline]
    pub fn push(&self, v: Value) -> Env {
        self.push_slot(Slot::Val(v))
    }
    #[inline]
    pub fn push_slot(&self, slot: Slot) -> Env {
        let n: Arc<EnvNode> = Arc::new(EnvNodeOf {
            next: self.clone(),
            slots: [slot],
        });
        Env(Some(n))
    }
    /// Push a prepared multi-slot node (its `next` must be `self`).
    #[inline]
    pub fn push_node<const K: usize>(&self, node: EnvNodeOf<[Slot; K]>) -> Env {
        debug_assert!(
            matches!((&node.next.0, &self.0), (None, None))
                || matches!((&node.next.0, &self.0), (Some(a), Some(b)) if Arc::ptr_eq(a, b))
        );
        let n: Arc<EnvNode> = Arc::new(node);
        Env(Some(n))
    }
    /// Push `slots` (outermost first) as one node (several nodes for long lists).
    pub fn push_slots(&self, mut slots: Vec<Slot>) -> Env {
        let next = self.clone();
        let n: Arc<EnvNode> = match slots.len() {
            0 => return next,
            1 => return next.push_slot(slots.pop().unwrap()),
            2 => {
                let b = slots.pop().unwrap();
                let a = slots.pop().unwrap();
                Arc::new(EnvNodeOf {
                    next,
                    slots: [a, b],
                })
            }
            3 => {
                let c = slots.pop().unwrap();
                let b = slots.pop().unwrap();
                let a = slots.pop().unwrap();
                Arc::new(EnvNodeOf {
                    next,
                    slots: [a, b, c],
                })
            }
            4 => {
                let d = slots.pop().unwrap();
                let c = slots.pop().unwrap();
                let b = slots.pop().unwrap();
                let a = slots.pop().unwrap();
                Arc::new(EnvNodeOf {
                    next,
                    slots: [a, b, c, d],
                })
            }
            _ => {
                let rest = slots.split_off(4);
                return next.push_slots(slots).push_slots(rest);
            }
        };
        Env(Some(n))
    }
    /// Node and index of slot `k` (0 = innermost).
    #[inline]
    fn locate(&self, mut k: usize) -> (&Arc<EnvNode>, usize) {
        let mut cur = self.0.as_ref().expect("env underflow");
        loop {
            let n = cur.slots.len();
            if k < n {
                return (cur, n - 1 - k);
            }
            k -= n;
            cur = cur.next.0.as_ref().expect("env underflow");
        }
    }
    /// Slot `k` (0 = innermost), as stored.
    #[inline]
    pub fn slot(&self, k: usize) -> &Slot {
        let (n, i) = self.locate(k);
        &n.slots[i]
    }
    /// Slot `k`, following a `Fwd` to the argument it shares.
    #[inline]
    pub fn resolved(&self, k: usize) -> &Slot {
        self.slot(k).resolved()
    }
    /// Slot `k` if it exists.
    pub fn try_slot(&self, mut k: usize) -> Option<&Slot> {
        let mut cur = self.0.as_ref()?;
        loop {
            let n = cur.slots.len();
            if k < n {
                return Some(&cur.slots[n - 1 - k]);
            }
            k -= n;
            cur = cur.next.0.as_ref()?;
        }
    }
    /// A slot for re-pushing slot `k` elsewhere (sharing a lazy argument's
    /// cache instead of copying it).
    pub fn share(&self, k: usize) -> Slot {
        let (n, i) = self.locate(k);
        match &n.slots[i] {
            Slot::Val(v) => Slot::Val(v.clone()),
            Slot::Thunk(_) => Slot::Fwd(n.clone(), i as u32),
            Slot::Fwd(t, j) => Slot::Fwd(t.clone(), *j),
            Slot::Let(..) => unreachable!("LET slots are not re-pushed"),
        }
    }
    /// All slots, innermost first.
    pub fn iter_slots(&self) -> impl Iterator<Item = &Slot> {
        let mut cur = self.0.as_ref();
        let mut i = cur.map(|n| n.slots.len()).unwrap_or(0);
        std::iter::from_fn(move || loop {
            let n = cur?;
            if i > 0 {
                i -= 1;
                return Some(&n.slots[i]);
            }
            cur = n.next.0.as_ref();
            i = cur.map(|n| n.slots.len()).unwrap_or(0);
        })
    }
    /// Environment with the top `k` entries dropped. `k` must end on a node
    /// boundary (it does for every use: LET groups are pushed one slot per
    /// node, and argument nodes are only ever dropped as a whole).
    pub fn drop_n(&self, mut k: usize) -> Env {
        let mut cur = self;
        while k > 0 {
            let n = cur.0.as_ref().expect("env underflow");
            assert!(k >= n.slots.len(), "drop_n into the middle of an env node");
            k -= n.slots.len();
            cur = &n.next;
        }
        cur.clone()
    }
}

// --------------------------------------------------------------- states

/// View of a (possibly partial) state.
#[derive(Clone, Copy)]
pub enum StateView<'a> {
    None,
    Full(&'a [Value]),
    Partial(&'a [Option<Value>]),
}

impl<'a> StateView<'a> {
    #[inline]
    pub fn get(&self, i: usize) -> Option<&'a Value> {
        match self {
            StateView::None => None,
            StateView::Full(s) => s.get(i),
            StateView::Partial(s) => s.get(i).and_then(|x| x.as_ref()),
        }
    }
    fn snapshot(&self) -> Option<Arc<Vec<Option<Value>>>> {
        match self {
            StateView::None => None,
            StateView::Full(s) => Some(Arc::new(s.iter().cloned().map(Some).collect())),
            StateView::Partial(s) => Some(Arc::new(s.to_vec())),
        }
    }
}

/// Global TLC registers and runtime statistics accessible via TLCGet/TLCSet.
pub struct Runtime {
    pub registers: Mutex<Vec<Value>>,
    pub level: std::sync::atomic::AtomicI64,
    pub generated: std::sync::atomic::AtomicI64,
    pub distinct: std::sync::atomic::AtomicI64,
    pub queue: std::sync::atomic::AtomicI64,
    pub diameter: std::sync::atomic::AtomicI64,
    pub start: std::time::Instant,
    pub rng: Mutex<u64>,
    /// `TLCGet("config")` record (AbstractChecker.createConfig).
    pub config: Mutex<Option<Value>>,
    /// `TLCGet("spec")` record (TLCGetSet, set by the driver).
    pub spec_info: Mutex<Option<Value>>,
    /// `TLCGlobals.mainChecker != null`: false while the spec is processed
    /// (constant definitions), where checker statistics are undefined.
    pub checker: std::sync::atomic::AtomicBool,
}

pub fn runtime() -> &'static Runtime {
    static R: OnceLock<Runtime> = OnceLock::new();
    R.get_or_init(|| Runtime {
        registers: Mutex::new(vec![]),
        level: 0.into(),
        generated: 0.into(),
        distinct: 0.into(),
        queue: 0.into(),
        diameter: 0.into(),
        start: std::time::Instant::now(),
        rng: Mutex::new(0x2545F4914F6CDD1D),
        config: Mutex::new(None),
        spec_info: Mutex::new(None),
        checker: std::sync::atomic::AtomicBool::new(false),
    })
}

pub struct Ctx<'a> {
    pub spec: &'a Arc<Spec>,
    pub s0: StateView<'a>,
    pub s1: StateView<'a>,
    /// Evaluating inside a prime (`e'`): no caching of lazy values.
    pub primed: bool,
}

impl<'a> Ctx<'a> {
    pub fn new(spec: &'a Arc<Spec>, s0: StateView<'a>, s1: StateView<'a>) -> Self {
        Ctx {
            spec,
            s0,
            s1,
            primed: false,
        }
    }
}

/// Errors raised by the evaluator (Tool) are EvalExceptions in Java.
fn gen_err(msg: impl Into<String>) -> EvalError {
    let mut e = EvalError::new(msg);
    e.eval_exception = true;
    e
}

// ---------------------------------------------------------- closures

#[derive(Debug)]
struct Closure {
    spec: Arc<Spec>,
    kind: ClosureKind,
    s0: Option<Arc<Vec<Option<Value>>>>,
    s1: Option<Arc<Vec<Option<Value>>>>,
}

#[derive(Debug)]
enum ClosureKind {
    Op(OpId),
    Builtin(Bi),
    Lambda(usize, IrRef, Env),
    /// LET operator: (defs, index, definition env).
    Let(Arc<Vec<LetDef>>, usize, Env),
}

impl Closure {
    fn with_ctx<R>(&self, f: impl FnOnce(&Ctx) -> R) -> R {
        let s0 = match &self.s0 {
            Some(s) => StateView::Partial(s),
            None => StateView::None,
        };
        let s1 = match &self.s1 {
            Some(s) => StateView::Partial(s),
            None => StateView::None,
        };
        let ctx = Ctx::new(&self.spec, s0, s1);
        f(&ctx)
    }
}

impl OpFn for Closure {
    fn arity(&self) -> usize {
        match &self.kind {
            ClosureKind::Op(id) => self.spec.ops[*id].own_params,
            ClosureKind::Builtin(b) => b.arity(),
            ClosureKind::Lambda(n, ..) => *n,
            ClosureKind::Let(d, j, _) => d[*j].arity,
        }
    }
    fn call(&self, args: &[Value]) -> VResult<Value> {
        self.with_ctx(|ctx| match &self.kind {
            ClosureKind::Op(id) => {
                let mut env = Env::empty();
                for a in args {
                    env = env.push(a.clone());
                }
                eval(ctx, self.spec.ops[*id].body.as_ref().unwrap(), &env)
            }
            ClosureKind::Builtin(b) => crate::modules::eval_builtin(ctx, *b, args.to_vec()),
            ClosureKind::Lambda(_, body, env) => {
                let mut env = env.clone();
                for a in args {
                    env = env.push(a.clone());
                }
                eval(ctx, body, &env)
            }
            ClosureKind::Let(defs, j, env) => {
                let mut env = env.clone();
                for a in args {
                    env = env.push(a.clone());
                }
                eval(ctx, &defs[*j].body, &env)
            }
        })
    }
    fn name(&self) -> String {
        match &self.kind {
            ClosureKind::Op(id) => self.spec.ops[*id].name.clone(),
            ClosureKind::Builtin(b) => b.name().to_string(),
            ClosureKind::Lambda(..) => "LAMBDA".to_string(),
            ClosureKind::Let(d, j, _) => d[*j].name.clone(),
        }
    }
}

/// Lazily evaluated function `[x \in S |-> e]` / recursive function definition.
#[derive(Debug)]
struct LambdaFcn {
    spec: Arc<Spec>,
    domain: Value,
    bounds: Vec<BoundIr>,
    body: IrRef,
    env: Env,
    s0: Option<Arc<Vec<Option<Value>>>>,
    s1: Option<Arc<Vec<Option<Value>>>>,
    /// EXCEPT overrides (FcnLambdaValue.excepts), latest last.
    excepts: Vec<(Value, Value)>,
}

impl FcnFn for LambdaFcn {
    fn domain(&self) -> &Value {
        &self.domain
    }
    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
    fn apply(&self, arg: &Value) -> VResult<Value> {
        for (k, v) in self.excepts.iter().rev() {
            if k.equals(arg)? {
                return Ok(v.clone());
            }
        }
        let s0 = self
            .s0
            .as_ref()
            .map(|s| StateView::Partial(s))
            .unwrap_or(StateView::None);
        let s1 = self
            .s1
            .as_ref()
            .map(|s| StateView::Partial(s))
            .unwrap_or(StateView::None);
        let ctx = Ctx::new(&self.spec, s0, s1);
        self.check_arg(arg)?;
        let env = bind_fcn_arg(&self.bounds, &self.env, arg)?;
        eval(&ctx, &self.body, &env)
    }
}

/// Tool.getInitStates/getNextStates OPCODE_fa: when `f` is a (not yet
/// materialized) FcnLambdaValue, TLC enumerates the function's body with the
/// parameter bound (`getFcnContext`) instead of evaluating `f[arg]`.
pub(crate) fn lambda_body_env(f: &Value, arg: &Value) -> VResult<Option<(IrRef, Env)>> {
    let Value::FcnLambda(fl) = f else {
        return Ok(None);
    };
    let Some(l) = fl.as_any().downcast_ref::<LambdaFcn>() else {
        return Ok(None);
    };
    l.check_arg(arg)?;
    let env = bind_fcn_arg(&l.bounds, &l.env, arg)?;
    Ok(Some((l.body.clone(), env)))
}

impl LambdaFcn {
    /// `Values.ppr(FcnLambdaValue.toString())`: the expanded function
    /// (`toFcnRcd`), or the symbolic form if it cannot be computed.
    fn java_string(&self) -> String {
        let explicit = (|| -> VResult<Value> {
            let dom = self.domain.elements()?;
            let mut vals = Vec::with_capacity(dom.len());
            for d in dom.iter() {
                vals.push(self.apply(d)?);
            }
            crate::value::make_fcn(dom.to_vec(), vals)
        })();
        match explicit {
            Ok(v) => ppr(&v),
            Err(_) => fcn_desc(&self.domain),
        }
    }

    /// The domain checks of `FcnLambdaValue.apply` (Assert.fail messages).
    fn check_arg(&self, arg: &Value) -> VResult<()> {
        let fail = |what: String| -> VResult<()> {
            Err(EvalError::new(format!(
                "In applying the function\n{},\n{}",
                self.java_string(),
                what
            )))
        };
        let total: usize = self
            .bounds
            .iter()
            .map(|b| match b {
                BoundIr::Names(n, _) => *n,
                BoundIr::Tuple(..) => 1,
            })
            .sum();
        if total == 1 {
            if !fpsrc::wrap(&self.domain, self.domain.member(arg))? {
                return fail(format!(
                    "the first argument is:\n{}\nwhich is not in its domain.\n",
                    ppr(arg)
                ));
            }
            if matches!(self.bounds[0], BoundIr::Tuple(..)) && arg.as_seq()?.is_none() {
                return fail(format!(
                    "the first argument is:\n{}\nwhich does not match its formal parameter.\n",
                    ppr(arg)
                ));
            }
            return Ok(());
        }
        let Some(elems) = arg.as_seq()? else {
            return fail(format!(
                "the argument list is:\n{}\nwhich does not match its formal parameter.\n",
                ppr(arg)
            ));
        };
        let Value::Lazy(l) = &self.domain else {
            return Ok(());
        };
        let LazySet::SetOfTuples(sets) = &**l else {
            return Ok(());
        };
        let mut argn = 0;
        for b in &self.bounds {
            match b {
                BoundIr::Tuple(n, _) => {
                    let Some(e) = elems.get(argn) else {
                        return Ok(());
                    };
                    if !sets[argn].member(e)? {
                        return fail(format!(
                            "the argument number {} is:\n{}\nwhich is not in its domain.\n",
                            argn + 1,
                            ppr(e)
                        ));
                    }
                    argn += 1;
                    match e.as_seq()? {
                        Some(t) if t.len() == *n => {}
                        _ => {
                            return fail(format!(
                                "the argument number {} is:\n{}\nwhich does not match its formal parameter.\n",
                                argn,
                                ppr(e)
                            ))
                        }
                    }
                }
                BoundIr::Names(n, _) => {
                    for _ in 0..*n {
                        let Some(e) = elems.get(argn) else {
                            return Ok(());
                        };
                        if !sets[argn].member(e)? {
                            return fail(format!(
                                "the argument number {} is:\n{}\nwhich is not in the function's domain {}.\n",
                                argn + 1,
                                ppr(e),
                                self.domain
                            ));
                        }
                        argn += 1;
                    }
                }
            }
        }
        Ok(())
    }
}

fn fcn_desc(d: &Value) -> String {
    format!("[x \\in {} |-> ...]", ppr(d))
}

fn bind_fcn_arg(bounds: &[BoundIr], env: &Env, arg: &Value) -> VResult<Env> {
    let total: usize = bounds.iter().map(|b| b.slots()).sum();
    let mut env = env.clone();
    if bounds.len() == 1 {
        match &bounds[0] {
            BoundIr::Names(1, _) => return Ok(env.push(arg.clone())),
            BoundIr::Tuple(n, _) | BoundIr::Names(n, _) => {
                let t = arg.as_seq()?.ok_or_else(|| {
                    gen_err(format!("Expected a tuple argument, got {}", ppr(arg)))
                })?;
                if t.len() != *n {
                    return Err(gen_err(format!("Wrong number of arguments: {}", ppr(arg))));
                }
                for v in t.iter() {
                    env = env.push(v.clone());
                }
                return Ok(env);
            }
        }
    }
    // Each name and each tuple pattern is one component of the argument tuple.
    let components: usize = bounds
        .iter()
        .map(|b| match b {
            BoundIr::Names(n, _) => *n,
            BoundIr::Tuple(..) => 1,
        })
        .sum();
    let _ = total;
    let t = arg
        .as_seq()?
        .ok_or_else(|| gen_err(format!("Expected a tuple argument, got {}", ppr(arg))))?;
    if t.len() != components {
        return Err(gen_err(format!("Wrong number of arguments: {}", ppr(arg))));
    }
    let mut i = 0;
    for b in bounds {
        match b {
            BoundIr::Names(n, _) => {
                for _ in 0..*n {
                    env = env.push(t[i].clone());
                    i += 1;
                }
            }
            BoundIr::Tuple(n, _) => {
                let inner = t[i].as_seq()?.ok_or_else(|| gen_err("Expected tuple"))?;
                i += 1;
                for k in 0..*n {
                    env = env.push(inner[k].clone());
                }
            }
        }
    }
    Ok(env)
}

#[derive(Debug)]
struct FilterPred {
    spec: Arc<Spec>,
    body: IrRef,
    tuple: Option<usize>,
    env: Env,
    s0: Option<Arc<Vec<Option<Value>>>>,
    s1: Option<Arc<Vec<Option<Value>>>>,
}

impl PredFn for FilterPred {
    fn test(&self, v: &Value) -> VResult<bool> {
        let s0 = self
            .s0
            .as_ref()
            .map(|s| StateView::Partial(s))
            .unwrap_or(StateView::None);
        let s1 = self
            .s1
            .as_ref()
            .map(|s| StateView::Partial(s))
            .unwrap_or(StateView::None);
        let ctx = Ctx::new(&self.spec, s0, s1);
        let env = match self.tuple {
            None => self.env.push(v.clone()),
            Some(n) => {
                let t = v.as_seq()?.ok_or_else(|| gen_err("Expected tuple"))?;
                let mut e = self.env.clone();
                for k in 0..n {
                    e = e.push(t[k].clone());
                }
                e
            }
        };
        eval_bool(&ctx, &self.body, &env)
    }
    fn describe(&self) -> String {
        "...".into()
    }
}

// ------------------------------------------------------------- eval

pub fn eval_bool(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<bool> {
    match eval(ctx, ir, env)? {
        Value::Bool(b) => Ok(b),
        v => Err(gen_err(format!(
            "A non-boolean expression ({}) was used as a formula.\n{}",
            v.type_name(),
            ppr(&v)
        ))),
    }
}

#[inline]
fn expect_bool(v: Value, what: &str) -> VResult<bool> {
    match v {
        Value::Bool(b) => Ok(b),
        v => Err(not_bool_err(v, what)),
    }
}

#[cold]
#[inline(never)]
fn not_bool_err(v: Value, what: &str) -> EvalError {
    gen_err(format!(
        "{} should be a boolean, but instead it is:\n{}",
        what,
        ppr(&v)
    ))
}

/// Look up a local slot, forcing thunks / LET definitions.
pub fn lookup(ctx: &Ctx, env: &Env, k: usize) -> VResult<Value> {
    match env.resolved(k) {
        Slot::Val(v) => Ok(v.clone()),
        Slot::Thunk(t) => {
            // Inside a prime the argument must be re-evaluated in the next state.
            if !ctx.primed {
                if let Some(v) = t.cache.get() {
                    if !is_nocache(v) {
                        return Ok(v.clone());
                    }
                }
            }
            let v = eval(ctx, &t.ir, &t.env)?;
            if !t.ir.is_primed() && !ctx.primed {
                let _ = t.cache.set(v.clone());
            }
            Ok(v)
        }
        Slot::Fwd(..) => unreachable!("resolved() never yields Fwd"),
        Slot::Let(defs, j, cache) => {
            if !ctx.primed {
                if let Some(v) = cache.get() {
                    if !is_nocache(v) {
                        return Ok(v.clone());
                    }
                }
            }
            let n = defs.len();
            let def_env = env.drop_n(k - (n - 1 - j));
            let d = &defs[*j];
            let v = match &d.fcn {
                Some((bounds, body)) => make_lambda_fcn(ctx, bounds, body, &def_env)?,
                None => eval(ctx, &d.body, &def_env)?,
            };
            if !d.body.is_primed() && !ctx.primed {
                let _ = cache.set(v.clone());
            }
            Ok(v)
        }
    }
}

fn make_lambda_fcn(ctx: &Ctx, bounds: &[BoundIr], body: &IrRef, env: &Env) -> VResult<Value> {
    let domain = fcn_domain(ctx, bounds, env)?;
    let st = body.uses_state() || env_needs_state(env);
    Ok(Value::FcnLambda(Arc::new(LambdaFcn {
        spec: ctx.spec.clone(),
        domain,
        bounds: bounds.to_vec(),
        body: body.clone(),
        env: env.clone(),
        s0: if st { ctx.s0.snapshot() } else { None },
        s1: if st { ctx.s1.snapshot() } else { None },
        excepts: vec![],
    })))
}

/// Convert lazily represented values into the explicit form stored in states
/// (TLC normalizes values when states are fingerprinted / stored).
pub fn state_value(v: Value) -> VResult<Value> {
    Ok(normalize_deep(&v)?.unwrap_or(v))
}

/// Deeply convert finite lazy sets and lazy functions into explicit values.
/// Returns `None` if `v` is already fully explicit (avoids reallocation).
fn normalize_deep(v: &Value) -> VResult<Option<Value>> {
    Ok(match v {
        Value::Bool(_)
        | Value::Int(_)
        | Value::Str(_)
        | Value::Model(_)
        | Value::Interval(..)
        | Value::Op(_) => None,
        Value::FcnLambda(_) => {
            let e = v.to_explicit_fcn()?;
            Some(normalize_deep(&e)?.unwrap_or(e))
        }
        Value::Lazy(_) => {
            if !v.is_finite_set()? {
                return Ok(None);
            }
            let elems = v.to_set_vec()?;
            let mut out = Vec::with_capacity(elems.len());
            for e in elems.iter() {
                out.push(normalize_deep(e)?.unwrap_or_else(|| e.clone()));
            }
            Some(Value::set_sorted(out))
        }
        Value::Set(elems) => map_changed(elems)?.map(Value::set_sorted),
        Value::Tuple(elems) => map_changed(elems)?.map(Value::tuple),
        // RecordValue.normalize (done in place when TLC fingerprints a
        // state): fields in intern order, which is also how it then prints.
        Value::Record(r) => {
            let changed = map_changed(&r.values)?;
            if changed.is_none() && r.is_normalized() {
                None
            } else {
                let base = crate::value::Record {
                    names: r.names.clone(),
                    values: changed.unwrap_or_else(|| r.values.clone()),
                    order: r.order.clone(),
                };
                Some(Value::Record(Arc::new(base.sorted().into_owned())))
            }
        }
        Value::Fcn(f) => map_changed(&f.values)?.map(|values| {
            let domain = match &f.domain {
                FcnDomain::Interval(a, b) => FcnDomain::Interval(*a, *b),
                FcnDomain::Values(d) => FcnDomain::Values(d.clone()),
            };
            Value::Fcn(Arc::new(Fcn { domain, values }))
        }),
    })
}

fn map_changed(elems: &[Value]) -> VResult<Option<Vec<Value>>> {
    let mut out: Option<Vec<Value>> = None;
    for (i, e) in elems.iter().enumerate() {
        if let Some(n) = normalize_deep(e)? {
            let o = out.get_or_insert_with(|| elems[..i].to_vec());
            o.push(n);
        } else if let Some(o) = out.as_mut() {
            o.push(e.clone());
        }
    }
    Ok(out)
}

/// Domain of `[x \in S, y \in T |-> e]`.
fn fcn_domain(ctx: &Ctx, bounds: &[BoundIr], env: &Env) -> VResult<Value> {
    let mut sets = vec![];
    for b in bounds {
        let s = eval(ctx, b.set(), env)?;
        match b {
            BoundIr::Names(n, _) => {
                for _ in 0..*n {
                    sets.push(s.clone());
                }
            }
            BoundIr::Tuple(..) => sets.push(s),
        }
    }
    // A single bound (`x \in S` or `<<a, b>> \in S`) has domain S itself.
    if sets.len() == 1 && matches!(bounds[0], BoundIr::Names(1, _) | BoundIr::Tuple(..)) {
        return Ok(sets.pop().unwrap());
    }
    Ok(Value::Lazy(Arc::new(LazySet::SetOfTuples(sets))))
}

/// `getNonEnumerableErrorMsg` of Naturals/Integers/Sequences.
fn non_enumerable_bound_msg(ctx: &Ctx, set: &Value, bound: &IrRef) -> Option<String> {
    let Value::Lazy(l) = set else { return None };
    let v = ppr(set);
    let loc = crate::checker::location(ctx.spec, bound);
    let head = format!(
        "TLC encountered the non-enumerable quantifier bound\n{}\n{}\n",
        v, loc
    );
    let body = match &**l {
        LazySet::Seq(_) => format!(
            "In TLA+, Seq(S) represents the set of all finite sequences whose elements come from the set S. Even when S\n\
is a finite set, the number of possible sequences in Seq(S) is unbounded because sequences can have any\n\
finite length (e.g., length 0, 1, 2, and so on). As a result, TLC cannot evaluate expressions that\n\
universally (\\A) or existentially (\\E) quantify over {}, because this would require checking an\n\
infinite number of cases. Note that for a finite set of sequences s, TLC handles s \\subseteq Seq(S).\n\
See https://explain.tlapl.us/seq-unenumerable for additional details.",
            v
        ),
        LazySet::Nat | LazySet::Int => {
            let n = if matches!(**l, LazySet::Nat) { "Nat" } else { "Int" };
            format!(
                "The set {} contains infinitely many elements. As a result, TLC cannot evaluate expressions that\n\
universally (\\A) or existentially (\\E) quantify over {}, because this would require checking an\n\
infinite number of cases. Note that TLC handles set membership like T \\subseteq {} for any finite set T.",
                n, v, n
            )
        }
        _ => return None,
    };
    Some(head + &body)
}

fn force_set(v: &Value, what: &str) -> VResult<Arc<Vec<Value>>> {
    if !v.is_set() {
        return Err(gen_err(format!(
            "{} must be a set, but instead it is:\n{}",
            what,
            ppr(v)
        )));
    }
    v.to_set_vec()
}

/// Enumerate all bindings of `bounds`, calling `f` with the extended env.
/// `f` returns Ok(true) to continue, Ok(false) to stop. Returns false if stopped.
/// Elements of a single bound's set, with the same checks as
/// `for_each_binding` (non-enumerable bounds, non-set bounds).
pub(crate) fn bound_elems(ctx: &Ctx, b: &BoundIr, env: &Env) -> VResult<Arc<Vec<Value>>> {
    let set = eval(ctx, b.set(), env)?;
    if let Some(msg) = non_enumerable_bound_msg(ctx, &set, b.set()) {
        return Err(gen_err(msg));
    }
    force_set(&set, "The bound of a quantifier")
}

pub fn for_each_binding(
    ctx: &Ctx,
    bounds: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
) -> VResult<bool> {
    if bounds.is_empty() {
        return f(env);
    }
    let nvars: usize = bounds
        .iter()
        .map(|b| if let BoundIr::Names(n, _) = b { *n } else { 1 })
        .sum();
    if nvars > 1 {
        return for_each_binding_multi(ctx, bounds, env, f);
    }
    let b = &bounds[0];
    let set = eval(ctx, b.set(), env)?;
    if let Some(msg) = non_enumerable_bound_msg(ctx, &set, b.set()) {
        return Err(gen_err(msg));
    }
    let elems = force_set(&set, "The bound of a quantifier")?;
    match b {
        BoundIr::Names(n, _) => bind_names(ctx, *n, &elems, &bounds[1..], env, f),
        BoundIr::Tuple(n, _) => {
            for e in elems.iter() {
                let t = e.as_seq()?.ok_or_else(|| {
                    gen_err(format!(
                        "Attempted to bind a tuple pattern to non-tuple {}",
                        ppr(e)
                    ))
                })?;
                if t.len() != *n {
                    return Err(gen_err(format!(
                        "Tuple pattern of length {} bound to {}",
                        n,
                        ppr(e)
                    )));
                }
                let mut env2 = env.clone();
                for v in t.iter() {
                    env2 = env2.push(v.clone());
                }
                if !for_each_binding(ctx, &bounds[1..], &env2, f)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

/// Several bound variables (`\E x, y \in S, <<a, b>> \in T : ...`): like
/// TLC's `ContextEnumerator`, all domains are evaluated first and the
/// *first* variable varies fastest.
fn for_each_binding_multi(
    ctx: &Ctx,
    bounds: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
) -> VResult<bool> {
    // (domain, tuple arity or 0 for a plain name)
    let mut doms: Vec<(Arc<Vec<Value>>, usize)> = vec![];
    for b in bounds {
        let set = eval(ctx, b.set(), env)?;
        if let Some(msg) = non_enumerable_bound_msg(ctx, &set, b.set()) {
            return Err(gen_err(msg));
        }
        let elems = force_set(&set, "The bound of a quantifier")?;
        match b {
            BoundIr::Names(n, _) => {
                for _ in 0..*n {
                    doms.push((elems.clone(), 0));
                }
            }
            BoundIr::Tuple(n, _) => doms.push((elems, *n)),
        }
    }
    if doms.iter().any(|(d, _)| d.is_empty()) {
        return Ok(true);
    }
    let mut idx = vec![0usize; doms.len()];
    loop {
        let mut env2 = env.clone();
        for (k, (d, arity)) in doms.iter().enumerate() {
            let e = &d[idx[k]];
            if *arity == 0 {
                env2 = env2.push(e.clone());
            } else {
                let t = e.as_seq()?.ok_or_else(|| {
                    gen_err(format!(
                        "Attempted to bind a tuple pattern to non-tuple {}",
                        ppr(e)
                    ))
                })?;
                if t.len() != *arity {
                    return Err(gen_err(format!(
                        "Tuple pattern of length {} bound to {}",
                        arity,
                        ppr(e)
                    )));
                }
                for v in t.iter() {
                    env2 = env2.push(v.clone());
                }
            }
        }
        if !f(&env2)? {
            return Ok(false);
        }
        let mut k = 0;
        loop {
            idx[k] += 1;
            if idx[k] < doms[k].0.len() {
                break;
            }
            idx[k] = 0;
            k += 1;
            if k == doms.len() {
                return Ok(true);
            }
        }
    }
}

fn bind_names(
    ctx: &Ctx,
    n: usize,
    elems: &Arc<Vec<Value>>,
    rest: &[BoundIr],
    env: &Env,
    f: &mut dyn FnMut(&Env) -> VResult<bool>,
) -> VResult<bool> {
    if n == 0 {
        return for_each_binding(ctx, rest, env, f);
    }
    for e in elems.iter() {
        let env2 = env.push(e.clone());
        if !bind_names(ctx, n - 1, elems, rest, &env2, f)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Bind call arguments lazily (like TLC's LazyValue).
pub fn bind_args(ctx: &Ctx, args: &[IrRef], env: &Env) -> VResult<Env> {
    bind_args_onto(ctx, args, env, &Env::empty(), false)
}

/// Bind call arguments (evaluated in `env`) as one node on top of `base`.
/// With `nocache`, argument thunks never cache their values.
pub fn bind_args_onto(
    ctx: &Ctx,
    args: &[IrRef],
    env: &Env,
    base: &Env,
    nocache: bool,
) -> VResult<Env> {
    let f = |a: &IrRef| arg_slot(ctx, a, env, nocache);
    // Built directly per arity (left to right), without a temporary buffer.
    Ok(match args {
        [] => base.clone(),
        [a] => base.push_slot(f(a)?),
        [a, b] => {
            let (x, y) = (f(a)?, f(b)?);
            base.push_node(EnvNodeOf {
                next: base.clone(),
                slots: [x, y],
            })
        }
        [a, b, c] => {
            let (x, y, z) = (f(a)?, f(b)?, f(c)?);
            base.push_node(EnvNodeOf {
                next: base.clone(),
                slots: [x, y, z],
            })
        }
        [a, b, c, d] => {
            let (x, y, z, w) = (f(a)?, f(b)?, f(c)?, f(d)?);
            base.push_node(EnvNodeOf {
                next: base.clone(),
                slots: [x, y, z, w],
            })
        }
        _ => base.push_slots(args.iter().map(f).collect::<VResult<Vec<_>>>()?),
    })
}

/// The slot for one call argument (see `bind_args_onto`). Inlined so the
/// (large) slot is built in place in the new node.
#[inline(always)]
fn arg_slot(ctx: &Ctx, a: &IrRef, env: &Env, nocache: bool) -> VResult<Slot> {
    let thunk = |ir: &IrRef, cache: OnceLock<Value>| -> Slot {
        let cache = if nocache {
            let c = OnceLock::new();
            let _ = c.set(nocache_marker().clone());
            c
        } else {
            cache
        };
        Slot::Thunk(Thunk {
            ir: ir.clone(),
            env: env.clone(),
            cache,
        })
    };
    Ok(match &a.kind {
        IrKind::Lit(v) => Slot::Val(v.clone()),
        IrKind::Local(k) => match env.resolved(*k) {
            Slot::Val(v) => Slot::Val(v.clone()),
            // Keep thunks and LET definitions lazy (they may denote
            // not-yet-assigned or primed variables); a passed-through
            // argument shares the original's cache.
            Slot::Thunk(t) if nocache => thunk(&t.ir, OnceLock::new()).with_env(t.env.clone()),
            Slot::Thunk(_) | Slot::Fwd(..) => env.share(*k),
            Slot::Let(..) => thunk(a, OnceLock::new()),
        },
        // A state variable argument stays an expression (it may be primed
        // in the body, e.g. `Foo(a) == a' = ...`); its current value is
        // pre-cached for unprimed uses.
        IrKind::Var(i) => {
            let cache = OnceLock::new();
            // Once assigned, a variable's value is fixed for the lifetime of
            // this thunk (also during Init enumeration).
            if let Some(v) = ctx.s0.get(*i) {
                let _ = cache.set(v.clone());
            }
            thunk(a, cache)
        }
        IrKind::OpRef(_) | IrKind::BuiltinRef(_) | IrKind::LocalOpRef(_) | IrKind::Lambda(..) => {
            Slot::Val(eval(ctx, a, env)?)
        }
        _ => thunk(a, OnceLock::new()),
    })
}

impl Slot {
    /// A thunk slot with its environment replaced.
    fn with_env(self, e: Env) -> Slot {
        match self {
            Slot::Thunk(t) => Slot::Thunk(Thunk { env: e, ..t }),
            s => s,
        }
    }
}

/// Port of `tlc2.tool.CallStack` / `CallStackTool`: when enabled (only while
/// re-running a failed evaluation), every evaluated expression is pushed on
/// entry and popped on success, so after an error the stack holds the nested
/// expressions being evaluated.
pub mod callstack {
    use crate::ir::IrRef;
    use std::cell::RefCell;
    use std::sync::atomic::{AtomicBool, Ordering};

    static ON: AtomicBool = AtomicBool::new(false);
    thread_local! {
        static STACK: RefCell<Vec<IrRef>> = const { RefCell::new(Vec::new()) };
        /// CallStack.frozen: set by the first error; later pops are ignored.
        /// (Java stops evaluating once the exception propagates; where the
        /// port swallows an error and continues, pushes are ignored too.)
        static FROZEN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    #[inline]
    pub fn enabled() -> bool {
        ON.load(Ordering::Relaxed)
    }
    pub fn start() {
        STACK.with(|s| s.borrow_mut().clear());
        FROZEN.with(|f| f.set(false));
        super::fpsrc::clear();
        ON.store(true, Ordering::Relaxed);
    }
    /// Is anything on the (frozen) call stack? (`CallStackTool.hasCallStack`)
    pub fn has_stack() -> bool {
        STACK.with(|s| !s.borrow().is_empty())
    }
    #[inline]
    pub fn push(ir: &IrRef) {
        if !FROZEN.with(|f| f.get()) {
            STACK.with(|s| s.borrow_mut().push(ir.clone()));
        }
    }
    #[inline]
    pub fn pop() {
        if !FROZEN.with(|f| f.get()) {
            STACK.with(|s| {
                s.borrow_mut().pop();
            });
        }
    }
    /// CallStack.freeze (on the first error).
    #[inline]
    pub fn freeze() {
        FROZEN.with(|f| f.set(true));
    }
    /// Stop tracking and render the stack like `CallStack.toString()`.
    pub fn take(spec: &crate::compile::Spec) -> String {
        take_with(spec, &[])
    }
    /// Like `take`, with `extra` frames pushed on top
    /// (`CallStack.freeze(FingerprintException)` pushes the exception's trace).
    pub fn take_with(spec: &crate::compile::Spec, extra: &[IrRef]) -> String {
        ON.store(false, Ordering::Relaxed);
        let mut stack = STACK.with(|s| std::mem::take(&mut *s.borrow_mut()));
        stack.extend(extra.iter().cloned());
        if stack.is_empty() {
            return "    The error call stack is empty.\n".into();
        }
        let mut out = String::new();
        let mut depth = 0;
        let mut prev: Option<&IrRef> = None;
        for e in &stack {
            if let Some(p) = prev {
                if std::sync::Arc::ptr_eq(p, e) {
                    continue;
                }
            }
            prev = Some(e);
            let sp = e.span;
            out.push_str(&format!(
                "{}. Line {}, column {} to line {}, column {} in {}\n",
                depth,
                sp.line,
                sp.col,
                sp.end_line,
                sp.end_col.saturating_sub(1),
                spec.module_names
                    .get(e.module as usize)
                    .map(|s| s.as_str())
                    .unwrap_or("?")
            ));
            depth += 1;
        }
        out.push('\n');
        out
    }
}

/// Value sources (`Value.setSource`), which Java only records in the
/// `CallStackTool` replay after an error. A runtime error inside a method of
/// a value that has a source becomes a `FingerprintException` whose trace
/// lists the sources of the values it propagated through.
pub mod fpsrc {
    use super::{IrKind, IrRef, Value};
    use crate::builtins::Bi;
    use std::cell::RefCell;
    use std::collections::HashMap;

    thread_local! {
        static SOURCES: RefCell<HashMap<usize, (Value, IrRef)>> = RefCell::new(HashMap::new());
        static FRAMES: RefCell<Vec<IrRef>> = const { RefCell::new(Vec::new()) };
    }

    pub fn clear() {
        SOURCES.with(|s| s.borrow_mut().clear());
        FRAMES.with(|f| f.borrow_mut().clear());
    }

    fn key(v: &Value) -> Option<usize> {
        Some(match v {
            Value::Set(a) | Value::Tuple(a) => std::sync::Arc::as_ptr(a) as *const u8 as usize,
            Value::Record(r) => std::sync::Arc::as_ptr(r) as *const u8 as usize,
            Value::Fcn(f) => std::sync::Arc::as_ptr(f) as *const u8 as usize,
            Value::Lazy(l) => std::sync::Arc::as_ptr(l) as *const u8 as usize,
            Value::FcnLambda(f) => std::sync::Arc::as_ptr(f) as *const u8 as usize,
            _ => return None,
        })
    }

    /// The expression kinds for which `Tool.eval` calls `setSource`.
    fn sourced(ir: &IrRef) -> bool {
        matches!(
            &ir.kind,
            IrKind::Builtin(
                Bi::Subset | Bi::Union | Bi::Domain | Bi::Cup | Bi::Cap | Bi::SetMinus,
                _
            ) | IrKind::Times(_)
                | IrKind::SetEnum(_)
                | IrKind::SetMap(..)
                | IrKind::SetFilter(..)
                | IrKind::FunDef(..)
                | IrKind::FunSet(..)
                | IrKind::Record(..)
                | IrKind::RecordSet(..)
                | IrKind::Tuple(_)
        )
    }

    /// Record `v`'s source (only called while the call stack is tracked).
    pub fn record(ir: &IrRef, v: &Value) {
        if !sourced(ir) {
            return;
        }
        if let Some(k) = key(v) {
            SOURCES.with(|s| {
                s.borrow_mut()
                    .entry(k)
                    .or_insert_with(|| (v.clone(), ir.clone()));
            });
        }
    }

    pub fn source(v: &Value) -> Option<IrRef> {
        if !super::callstack::enabled() {
            return None;
        }
        let k = key(v)?;
        SOURCES.with(|s| s.borrow().get(&k).map(|(_, ir)| ir.clone()))
    }

    /// A method of `v` failed: like `FingerprintException.getNewHead(v, e)`.
    pub fn wrap<T>(v: &Value, r: super::VResult<T>) -> super::VResult<T> {
        if r.is_err() {
            if let Some(src) = source(v) {
                FRAMES.with(|f| f.borrow_mut().push(src));
            }
        }
        r
    }

    /// Frames recorded by `wrap` (outermost value first, as `asTrace`).
    pub fn take_frames() -> Vec<IrRef> {
        let mut v = FRAMES.with(|f| std::mem::take(&mut *f.borrow_mut()));
        v.reverse();
        v
    }

    fn components(v: &Value) -> Vec<Value> {
        use crate::value::{FcnDomain, LazySet};
        match v {
            Value::Set(a) | Value::Tuple(a) => a.to_vec(),
            Value::Record(r) => r.values.clone(),
            Value::Fcn(f) => {
                let mut out = match &f.domain {
                    FcnDomain::Values(d) => d.to_vec(),
                    _ => vec![],
                };
                out.extend(f.values.iter().cloned());
                out
            }
            Value::Lazy(l) => match &**l {
                LazySet::SetOfFcns(a, b)
                | LazySet::Cup(a, b)
                | LazySet::Cap(a, b)
                | LazySet::Diff(a, b) => {
                    vec![a.clone(), b.clone()]
                }
                LazySet::SetOfRcds(_, vs) | LazySet::SetOfTuples(vs) => vs.clone(),
                LazySet::Subset(a)
                | LazySet::KSubset(_, a)
                | LazySet::Union(a)
                | LazySet::Seq(a) => vec![a.clone()],
                LazySet::Pred(a, _) => vec![a.clone()],
                LazySet::Unnorm(vs) => vs.clone(),
                _ => vec![],
            },
            _ => vec![],
        }
    }

    /// `FingerprintException.getTrace()` for a value whose fingerprint
    /// failed: the sources of the nested values the failure propagated
    /// through (each failing component, outermost first), rendered innermost
    /// first as `N) <location>`.
    pub fn fingerprint_trace(
        spec: &crate::compile::Spec,
        fp64: &crate::fp64::Fp64,
        v: &Value,
    ) -> String {
        let mut frames: Vec<IrRef> = vec![];
        let mut cur = v.clone();
        loop {
            if let Some(src) = source(&cur) {
                if !matches!(frames.last(), Some(l) if std::sync::Arc::ptr_eq(l, &src)) {
                    frames.push(src);
                }
            }
            let next = components(&cur)
                .into_iter()
                .find(|c| c.fingerprint(fp64, 0).is_err());
            match next {
                Some(c) => cur = c,
                None => break,
            }
        }
        let mut out = String::new();
        for (i, f) in frames.iter().enumerate().rev() {
            out.push_str(&format!("{}) {}\n", i, crate::checker::location(spec, f)));
        }
        out
    }
}

pub fn eval(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    if callstack::enabled() {
        callstack::push(ir);
        let r = eval_inner(ctx, ir, env);
        if let Ok(v) = &r {
            fpsrc::record(ir, v);
            callstack::pop();
        } else {
            callstack::freeze();
        }
        return r;
    }
    eval_inner(ctx, ir, env)
}

/// Hot node kinds, kept small so the (recursive) evaluator's stack frame
/// stays small; everything else, and every error path, is in `eval_cold`.
/// Each arm either completes or hands the node to `eval_cold` before
/// evaluating anything, so no subexpression is evaluated twice.
#[inline]
fn eval_inner(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    use IrKind::*;
    match &ir.kind {
        Lit(v) => Ok(v.clone()),
        Var(i) => match ctx.s0.get(*i) {
            Some(v) => Ok(v.clone()),
            None => eval_cold(ctx, ir, env),
        },
        PrimedVar(i) => match ctx.s1.get(*i) {
            Some(v) => Ok(v.clone()),
            None => eval_cold(ctx, ir, env),
        },
        Local(k) => lookup(ctx, env, *k),
        Call(id, args) => eval_call(ctx, *id, args, env),
        Builtin(b, args) => eval_builtin_ir(ctx, ir, *b, args, env),
        And(items) => {
            for i in items {
                if !expect_bool(eval(ctx, i, env)?, "A conjunct of a conjunction")? {
                    return Ok(FALSE);
                }
            }
            Ok(TRUE)
        }
        Or(items) => {
            for i in items {
                if expect_bool(eval(ctx, i, env)?, "A disjunct of a disjunction")? {
                    return Ok(TRUE);
                }
            }
            Ok(FALSE)
        }
        Not(a) => Ok(Value::Bool(!expect_bool(
            eval(ctx, a, env)?,
            "The argument of ~",
        )?)),
        Eq(a, b) => Ok(Value::Bool(eval(ctx, a, env)?.equals(&eval(ctx, b, env)?)?)),
        Neq(a, b) => Ok(Value::Bool(
            !eval(ctx, a, env)?.equals(&eval(ctx, b, env)?)?,
        )),
        In(a, b) => {
            let x = eval(ctx, a, env)?;
            let s = eval(ctx, b, env)?;
            Ok(Value::Bool(s.member(&x)?))
        }
        NotIn(a, b) => {
            let x = eval(ctx, a, env)?;
            let s = eval(ctx, b, env)?;
            Ok(Value::Bool(!s.member(&x)?))
        }
        If(c, a, b) => {
            if expect_bool(eval(ctx, c, env)?, "The condition of IF")? {
                eval(ctx, a, env)
            } else {
                eval(ctx, b, env)
            }
        }
        _ => eval_cold(ctx, ir, env),
    }
}

/// User-defined operator application.
#[inline(never)]
fn eval_call(ctx: &Ctx, id: OpId, args: &[IrRef], env: &Env) -> VResult<Value> {
    let op = &ctx.spec.ops[id];
    if op.constant {
        if let Some(v) = op.cached.get() {
            return Ok(v.clone());
        }
        let v = eval(ctx, op.body.as_ref().unwrap(), &Env::empty())?;
        // SpecProcessor.evalConstantDefn deep-normalizes constant definitions.
        let v = v.deep_normalize().unwrap_or(v);
        let _ = op.cached.set(v.clone());
        return Ok(v);
    }
    let env2 = bind_args(ctx, args, env)?;
    match &op.body {
        Some(b) => eval(ctx, b, &env2),
        None => Err(gen_err(format!("Operator {} has no body", op.name))),
    }
}

#[inline(never)]
fn eval_cold(ctx: &Ctx, ir: &IrRef, env: &Env) -> VResult<Value> {
    use IrKind::*;
    match &ir.kind {
        Lit(v) => Ok(v.clone()),
        Var(i) => match ctx.s0.get(*i) {
            Some(v) => Ok(v.clone()),
            // Tool.evalAppl: an undefined variable under EvalControl.Primed (but
            // not Enabled) is a WF_v(A)/SF_v(A) whose A leaves part of v unspecified.
            None if PRIMED_CONTROL.with(|c| c.get()) => Err(EvalError::assert_code(
                crate::ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE,
                vec![ctx.spec.vars[*i].to_string(), crate::checker::location(ctx.spec, ir)],
            )),
            None => Err(EvalError::assert_code(
                crate::ec::TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR,
                vec![ctx.spec.vars[*i].to_string(), crate::checker::location(ctx.spec, ir)],
            )),
        },
        PrimedVar(i) => match ctx.s1.get(*i) {
            Some(v) => Ok(v.clone()),
            None => Err(EvalError::assert_code(
                crate::ec::TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR,
                vec![ctx.spec.vars[*i].to_string(), crate::checker::location(ctx.spec, ir)],
            )),
        },
        Prime(e) => {
            let c2 = Ctx { spec: ctx.spec, s0: ctx.s1, s1: StateView::None, primed: true };
            eval(&c2, e, env)
        }
        Local(k) => lookup(ctx, env, *k),
        Closed(e, cenv) => eval(ctx, e, cenv),
        SubstPrime(name, e) => match enabled_binding(name) {
            Some(v) => Ok(v),
            None => eval(ctx, e, env),
        },
        SubstRef(name, e) => {
            if ctx.primed {
                if let Some(v) = enabled_binding(name) {
                    return Ok(v);
                }
            }
            eval(ctx, e, env)
        }
        Call(id, args) => {
            let op = &ctx.spec.ops[*id];
            if op.constant {
                if let Some(v) = op.cached.get() {
                    return Ok(v.clone());
                }
                let v = eval(ctx, op.body.as_ref().unwrap(), &Env::empty())?;
                // SpecProcessor.evalConstantDefn deep-normalizes constant definitions.
                let v = v.deep_normalize().unwrap_or(v);
                let _ = op.cached.set(v.clone());
                return Ok(v);
            }
            let env2 = bind_args(ctx, args, env)?;
            match &op.body {
                Some(b) => eval(ctx, b, &env2),
                None => Err(gen_err(format!("Operator {} has no body", op.name))),
            }
        }
        RecFcn(id) => {
            let op = &ctx.spec.ops[*id];
            let (bounds, body) = op.fcn.as_ref().unwrap();
            make_lambda_fcn(ctx, bounds, body, &Env::empty())
        }
        CallLocal(k, args) => call_local(ctx, env, *k, args),
        ApplyOp(f, args) => {
            let fv = eval(ctx, f, env)?;
            let vals = args.iter().map(|a| eval(ctx, a, env)).collect::<VResult<Vec<_>>>()?;
            match fv {
                Value::Op(o) => o.call(&vals),
                v => Err(gen_err(format!("Attempted to apply non-operator {}", ppr(&v)))),
            }
        }
        Builtin(b, args) => eval_builtin_ir(ctx, ir, *b, args, env),
        OpRef(id) => Ok(Value::Op(Arc::new(Closure {
            spec: ctx.spec.clone(),
            kind: ClosureKind::Op(*id),
            s0: ctx.s0.snapshot(),
            s1: ctx.s1.snapshot(),
        }))),
        BuiltinRef(b) => Ok(Value::Op(Arc::new(Closure {
            spec: ctx.spec.clone(),
            kind: ClosureKind::Builtin(*b),
            s0: None,
            s1: None,
        }))),
        LocalOpRef(k) => {
            match env.slot(*k) {
                Slot::Let(defs, j, _) => {
                    let n = defs.len();
                    let def_env = env.drop_n(*k - (n - 1 - j));
                    Ok(Value::Op(Arc::new(Closure {
                        spec: ctx.spec.clone(),
                        kind: ClosureKind::Let(defs.clone(), *j, def_env),
                        s0: ctx.s0.snapshot(),
                        s1: ctx.s1.snapshot(),
                    })))
                }
                _ => lookup(ctx, env, *k),
            }
        }
        Lambda(n, body) => Ok(Value::Op(Arc::new(Closure {
            spec: ctx.spec.clone(),
            kind: ClosureKind::Lambda(*n, body.clone(), env.clone()),
            s0: ctx.s0.snapshot(),
            s1: ctx.s1.snapshot(),
        }))),
        And(items) => {
            for i in items {
                if !expect_bool(eval(ctx, i, env)?, "A conjunct of a conjunction")? {
                    return Ok(FALSE);
                }
            }
            Ok(TRUE)
        }
        Or(items) => {
            for i in items {
                if expect_bool(eval(ctx, i, env)?, "A disjunct of a disjunction")? {
                    return Ok(TRUE);
                }
            }
            Ok(FALSE)
        }
        Not(a) => Ok(Value::Bool(!expect_bool(eval(ctx, a, env)?, "The argument of ~")?)),
        Implies(a, b) => {
            if !expect_bool(eval(ctx, a, env)?, "The left side of =>")? {
                return Ok(TRUE);
            }
            Ok(Value::Bool(expect_bool(eval(ctx, b, env)?, "The right side of =>")?))
        }
        Equiv(a, b) => {
            let x = expect_bool(eval(ctx, a, env)?, "The left side of <=>")?;
            let y = expect_bool(eval(ctx, b, env)?, "The right side of <=>")?;
            Ok(Value::Bool(x == y))
        }
        Eq(a, b) => Ok(Value::Bool(eval(ctx, a, env)?.equals(&eval(ctx, b, env)?)?)),
        Neq(a, b) => Ok(Value::Bool(!eval(ctx, a, env)?.equals(&eval(ctx, b, env)?)?)),
        In(a, b) => {
            let x = eval(ctx, a, env)?;
            let s = eval(ctx, b, env)?;
            Ok(Value::Bool(s.member(&x)?))
        }
        NotIn(a, b) => {
            let x = eval(ctx, a, env)?;
            let s = eval(ctx, b, env)?;
            Ok(Value::Bool(!s.member(&x)?))
        }
        If(c, a, b) => {
            if expect_bool(eval(ctx, c, env)?, "The condition of IF")? {
                eval(ctx, a, env)
            } else {
                eval(ctx, b, env)
            }
        }
        Case(arms, other) => {
            for (c, r) in arms {
                if expect_bool(eval(ctx, c, env)?, "A CASE guard")? {
                    return eval(ctx, r, env);
                }
            }
            match other {
                Some(o) => eval(ctx, o, env),
                None => Err(gen_err(
                    "Attempted to evaluate a CASE with no conditions true.".to_string(),
                )),
            }
        }
        Let(defs, body) => {
            let env2 = push_let(env, defs);
            eval(ctx, body, &env2)
        }
        Forall(bounds, body) => {
            let mut res = true;
            for_each_binding(ctx, bounds, env, &mut |e| {
                if !expect_bool(eval(ctx, body, e)?, "The body of \\A")? {
                    res = false;
                    return Ok(false);
                }
                Ok(true)
            })?;
            Ok(Value::Bool(res))
        }
        Exists(bounds, body) => {
            let mut res = false;
            for_each_binding(ctx, bounds, env, &mut |e| {
                if expect_bool(eval(ctx, body, e)?, "The body of \\E")? {
                    res = true;
                    return Ok(false);
                }
                Ok(true)
            })?;
            Ok(Value::Bool(res))
        }
        Choose(b, body) => {
            let mut found = None;
            for_each_binding(ctx, std::slice::from_ref(b), env, &mut |e| {
                if expect_bool(eval(ctx, body, e)?, "The body of CHOOSE")? {
                    // Recover the bound value(s).
                    found = Some(match b {
                        BoundIr::Names(1, _) => lookup(ctx, e, 0)?,
                        BoundIr::Names(n, _) | BoundIr::Tuple(n, _) => {
                            let mut v = vec![];
                            for k in (0..*n).rev() {
                                v.push(lookup(ctx, e, k)?);
                            }
                            Value::tuple(v)
                        }
                    });
                    return Ok(false);
                }
                Ok(true)
            })?;
            match found {
                Some(v) => Ok(v),
                None => Err(gen_err(format!(
                    "Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no element of S satisfied P.\n{}",
                    crate::checker::location(ctx.spec, ir)
                ))),
            }
        }
        Fail(m) => Err(EvalError::new(m.clone())),
        ChooseUnbounded(_) => Err(gen_err(
            "TLC attempted to evaluate an unbounded CHOOSE.\nMake sure that the expression is of form CHOOSE x \\in S: P(x).",
        )),
        SetEnum(items) => {
            let v = items.iter().map(|i| eval(ctx, i, env)).collect::<VResult<Vec<_>>>()?;
            // Tool OPCODE_se: new SetEnumValue(vals, false).
            Ok(Value::set_enum(v, false))
        }
        SetFilter(b, p) => {
            let set = eval(ctx, b.set(), env)?;
            if !set.is_set() {
                return Err(gen_err(format!(
                    "Attempted to compute the subset of a value that is not a set:\n{}",
                    ppr(&set)
                )));
            }
            // Tool OPCODE_sso: a Reducible S (enumerated set / interval) is
            // filtered eagerly in S's enumeration order; anything else becomes a
            // lazy SetPredValue (membership evaluates P only for that element).
            let reducible = match &set {
                Value::Set(_) | Value::Interval(..) => true,
                Value::Lazy(l) => matches!(&**l, LazySet::Unnorm(_)),
                _ => false,
            };
            if reducible {
                let mut out = vec![];
                for x in set.elements()? {
                    let e = match b {
                        BoundIr::Names(..) => env.push(x.clone()),
                        BoundIr::Tuple(n, _) => {
                            let t = x.as_seq()?.ok_or_else(|| {
                                gen_err(format!("Attempted to bind a tuple pattern to non-tuple {}", ppr(&x)))
                            })?;
                            if t.len() != *n {
                                return Err(gen_err(format!("Tuple pattern of length {} bound to {}", n, ppr(&x))));
                            }
                            let mut e = env.clone();
                            for v in t.iter() {
                                e = e.push(v.clone());
                            }
                            e
                        }
                    };
                    if expect_bool(eval(ctx, p, &e)?, "The predicate of a set filter")? {
                        out.push(x);
                    }
                }
                // Tool OPCODE_sso: new SetEnumValue(vals, inVal.isNormalized()).
                return Ok(Value::set_enum(out, set.is_normalized()));
            }
            let st = p.uses_state() || env_needs_state(env);
            Ok(Value::Lazy(Arc::new(LazySet::Pred(
                set,
                Arc::new(FilterPred {
                    spec: ctx.spec.clone(),
                    body: p.clone(),
                    tuple: match b {
                        BoundIr::Tuple(n, _) => Some(*n),
                        _ => None,
                    },
                    env: env.clone(),
                    s0: if st { ctx.s0.snapshot() } else { None },
                    s1: if st { ctx.s1.snapshot() } else { None },
                }),
            ))))
        }
        SetMap(body, bounds) => {
            let mut out = vec![];
            for_each_binding(ctx, bounds, env, &mut |e| {
                out.push(eval(ctx, body, e)?);
                Ok(true)
            })?;
            // Tool OPCODE_soa: new SetEnumValue(vals, false).
            Ok(Value::set_enum(out, false))
        }
        Tuple(items) => Ok(Value::tuple(items.iter().map(|i| eval(ctx, i, env)).collect::<VResult<Vec<_>>>()?)),
        // TLC represents [x \in S |-> e] lazily (FcnLambdaValue): entries are
        // only computed when applied or when the function is normalized.
        FunDef(bounds, body) => make_lambda_fcn(ctx, bounds, body, env),
        FunSet(a, b) => {
            let d = eval(ctx, a, env)?;
            let r = eval(ctx, b, env)?;
            Ok(Value::Lazy(Arc::new(LazySet::SetOfFcns(d, r))))
        }
        FunApp(f, a) => {
            let arg = eval(ctx, a, env)?;
            // Fast path for recursive function definitions.
            if let RecFcn(id) = &f.kind {
                let (bounds, body) = ctx.spec.ops[*id].fcn.as_ref().unwrap();
                let dom = fcn_domain(ctx, bounds, &Env::empty())?;
                if !dom.member(&arg)? {
                    return Err(gen_err(format!(
                        "Attempted to apply function:\n{}\nto argument {}, which is not in the domain of the function.",
                        ctx.spec.ops[*id].name,
                        ppr(&arg)
                    )));
                }
                let e = bind_fcn_arg(bounds, &Env::empty(), &arg)?;
                return eval(ctx, body, &e);
            }
            let fv = eval(ctx, f, env)?;
            if !fv.is_fcn_like() {
                // Tool.evalAppl OPCODE_fa
                return Err(gen_err(format!(
                    "A non-function ({}) was applied as a function.\n{}",
                    kind_string(&fv),
                    crate::checker::location(ctx.spec, ir)
                )));
            }
            fv.apply(&arg)
        }
        Record(names, vals) => {
            let mut fs = Vec::with_capacity(names.len());
            for (n, v) in names.iter().zip(vals.iter()) {
                fs.push((*n, eval(ctx, v, env)?));
            }
            Ok(Value::record(fs))
        }
        RecordSet(names, vals) => {
            let mut fs: Vec<(IStr, Value)> = Vec::with_capacity(names.len());
            for (n, v) in names.iter().zip(vals.iter()) {
                fs.push((*n, eval(ctx, v, env)?));
            }
            fs.sort_by_key(|a| a.0);
            let (ns, vs) = fs.into_iter().unzip();
            Ok(Value::Lazy(Arc::new(LazySet::SetOfRcds(ns, vs))))
        }
        Except(f, upds) => {
            let mut cur = eval(ctx, f, env)?;
            for (path, val) in upds {
                let keys = path
                    .iter()
                    .map(|p| match p {
                        PathElem::Field(v) => Ok(v.clone()),
                        PathElem::Index(i) => eval(ctx, i, env),
                    })
                    .collect::<VResult<Vec<_>>>()?;
                cur = except_update(ctx, &cur, &keys, val, env)?;
            }
            Ok(cur)
        }
        Times(items) => {
            let sets = items.iter().map(|i| eval(ctx, i, env)).collect::<VResult<Vec<_>>>()?;
            Ok(Value::Lazy(Arc::new(LazySet::SetOfTuples(sets))))
        }
        Unchanged(e) => {
            // Tool OPCODE_unchanged: v0 (current state) first, then v0.equals(v1).
            let before = eval(ctx, e, env)?;
            let c2 = Ctx { spec: ctx.spec, s0: ctx.s1, s1: StateView::None, primed: true };
            let after = eval(&c2, e, env)?;
            Ok(Value::Bool(before.equals(&after)?))
        }
        Enabled(a) => {
            let _g = PrimedControl::set(false);
            let s0 = match ctx.s0 {
                StateView::Full(s) => s.to_vec(),
                StateView::Partial(s) => s.iter().map(|x| x.clone().unwrap_or(FALSE)).collect(),
                StateView::None => return Err(gen_err("ENABLED evaluated without a state")),
            };
            Ok(Value::Bool(crate::enumerate::enabled(ctx.spec, a, env, &s0)?))
        }
        BoxAction(a, v) => {
            if eval_bool(ctx, a, env)? {
                return Ok(TRUE);
            }
            eval(ctx, &Ir::new(Unchanged(v.clone()), ir.span, ir.module), env)
        }
        AngleAction(a, v) => {
            if !eval_bool(ctx, a, env)? {
                return Ok(FALSE);
            }
            let u = eval_bool(ctx, &Ir::new(Unchanged(v.clone()), ir.span, ir.module), env)?;
            Ok(Value::Bool(!u))
        }
        Cdot(a, b) => {
            // A \cdot B holds for (s0, s1) iff A(s0, u) /\ B(u, s1) for some u.
            let s0: Vec<Value> = match ctx.s0 {
                StateView::Full(s) => s.to_vec(),
                StateView::Partial(s) => match s.iter().cloned().collect::<Option<Vec<_>>>() {
                    Some(v) => v,
                    None => return Err(gen_err("\\cdot evaluated with an incomplete state")),
                },
                StateView::None => return Err(gen_err("\\cdot evaluated without a state")),
            };
            // Like Tool.eval OPCODE_cdot: t starts empty; A may leave some
            // variables unassigned, and B is evaluated against the partial t.
            let mut mids: Vec<Vec<Option<Value>>> = vec![];
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                mids.push(st.to_vec());
                Ok(true)
            };
            crate::enumerate::next_states(ctx.spec, a, env, &s0, &mut sink)?;
            for u in mids {
                let c2 = Ctx { spec: ctx.spec, s0: StateView::Partial(&u), s1: ctx.s1, primed: true };
                if eval_bool(&c2, b, env)? {
                    return Ok(TRUE);
                }
            }
            Ok(FALSE)
        }
        Always(_) | Eventually(_) | LeadsTo(..) | WF(..) | SF(..) | TemporalExists(..) | TemporalForall(..) => Err(gen_err(
            "TLC attempted to evaluate a temporal formula as a state or action predicate.",
        )),
    }
}

/// Marker stored in a LET slot's cache to disable caching (the OnceLock can
/// then never be set). Used for LET definitions bound in long-lived action
/// environments (Checker split actions), which are evaluated for many states.
fn nocache_marker() -> &'static Value {
    static M: OnceLock<Value> = OnceLock::new();
    M.get_or_init(|| Value::model("\u{0}nocache"))
}

#[inline]
fn is_nocache(v: &Value) -> bool {
    matches!(v, Value::Model(m) if m.name.as_str() == "\u{0}nocache")
}

/// Like [`bind_args`], for environments that outlive a single state (split
/// actions, liveness formulas): argument thunks never cache their values.
pub fn bind_args_nocache(ctx: &Ctx, args: &[IrRef], env: &Env) -> VResult<Env> {
    bind_args_onto(ctx, args, env, &Env::empty(), true)
}

/// Like [`push_let`], but the slots never cache their values.
pub fn push_let_nocache(env: &Env, defs: &Arc<Vec<LetDef>>) -> Env {
    let mut e = env.clone();
    for j in 0..defs.len() {
        let c = OnceLock::new();
        let _ = c.set(nocache_marker().clone());
        e = e.push_slot(Slot::Let(defs.clone(), j, c));
    }
    e
}

/// `Value.getKindString()` (Value.ValueImage).
pub fn kind_string(v: &Value) -> &'static str {
    match v {
        Value::Bool(_) => "a Boolean value",
        Value::Int(_) => "an integer",
        Value::Str(_) => "a string",
        Value::Model(_) => "a model value",
        Value::Set(_) => "a set of the form {e1, ... ,eN}",
        Value::Interval(..) => "a set of the form i..j",
        Value::Tuple(_) => "a tuple",
        Value::Record(_) => "a record",
        Value::Fcn(_) => "a function  of the form (d1 :> e1 @@ ... @@ dN :> eN)",
        Value::FcnLambda(_) => "a function of the form  [x \\in S |-> expr]",
        Value::Op(_) => "an operator",
        Value::Lazy(l) => match &**l {
            LazySet::Pred(..) => "a set of the form {x \\in S : expr}",
            LazySet::SetOfFcns(..) => "a set of the form [S -> T]",
            LazySet::SetOfRcds(..) => "a set of the form [d1 : S1, ... , dN : SN]",
            LazySet::SetOfTuples(..) => "a cartesian product",
            LazySet::Subset(..) | LazySet::KSubset(..) => "a set of the form SUBSET S",
            LazySet::Diff(..) => "a set of the form S \\ T",
            LazySet::Cap(..) => "a set of the form S \\cap T",
            LazySet::Cup(..) => "a set of the form S \\cup T",
            LazySet::Union(..) => "a set of the form UNION  S",
            LazySet::Nat | LazySet::Int | LazySet::Real | LazySet::StringSet => {
                "a special set constant"
            }
            _ => "a set of the form {e1, ... ,eN}",
        },
    }
}

thread_local! {
    /// Name-keyed next-state bindings of substituted INSTANCE variables while
    /// computing ENABLED (Java's TLCStateFun binds by variable name).
    static ENABLED_NAMES: std::cell::RefCell<Vec<(String, Value)>> = const { std::cell::RefCell::new(Vec::new()) };
}

thread_local! {
    /// Java's `EvalControl.Primed` without `Enabled`: set while Tool.enabled
    /// evaluates the primed side of `<<A>>_v` / `UNCHANGED v` (Tool.java
    /// enabled CHANGED and enabledUnchanged).
    static PRIMED_CONTROL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Scoped setter for [`PRIMED_CONTROL`]; restores the previous value on drop.
pub struct PrimedControl(bool);

impl PrimedControl {
    pub fn set(on: bool) -> Self {
        PrimedControl(PRIMED_CONTROL.with(|c| c.replace(on)))
    }
}

impl Drop for PrimedControl {
    fn drop(&mut self) {
        PRIMED_CONTROL.with(|c| c.set(self.0));
    }
}

pub fn enabled_binding(name: &str) -> Option<Value> {
    ENABLED_NAMES.with(|m| {
        m.borrow()
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone())
    })
}

pub fn push_enabled_binding(name: &str, v: Value) {
    ENABLED_NAMES.with(|m| m.borrow_mut().push((name.to_string(), v)));
}

pub fn pop_enabled_binding() {
    ENABLED_NAMES.with(|m| {
        m.borrow_mut().pop();
    });
}

/// Does a captured environment contain lazily evaluated entries that read the
/// state (argument thunks without a cached value, LET definitions)? Closures
/// capturing such an environment need a state snapshot.
fn env_needs_state(env: &Env) -> bool {
    for slot in env.iter_slots() {
        match slot.resolved() {
            Slot::Val(_) | Slot::Fwd(..) => {}
            Slot::Thunk(t) => {
                let cached = matches!(t.cache.get(), Some(v) if !is_nocache(v));
                if !cached && (t.ir.uses_state() || t.ir.is_primed()) {
                    return true;
                }
            }
            Slot::Let(defs, j, _) => {
                let d = &defs[*j];
                if d.body.uses_state() || d.body.is_primed() {
                    return true;
                }
            }
        }
    }
    false
}

pub fn push_let(env: &Env, defs: &Arc<Vec<LetDef>>) -> Env {
    let mut e = env.clone();
    for j in 0..defs.len() {
        e = e.push_slot(Slot::Let(defs.clone(), j, OnceLock::new()));
    }
    e
}

fn call_local(ctx: &Ctx, env: &Env, k: usize, args: &[IrRef]) -> VResult<Value> {
    match env.slot(k) {
        Slot::Let(defs, j, _) => {
            let n = defs.len();
            let def_env = env.drop_n(k - (n - 1 - j));
            // The arguments, bound on top of the definition env.
            let e = bind_args_onto(ctx, args, env, &def_env, false)?;
            eval(ctx, &defs[*j].body, &e)
        }
        _ => {
            let f = lookup(ctx, env, k)?;
            let vals = args
                .iter()
                .map(|a| eval(ctx, a, env))
                .collect::<VResult<Vec<_>>>()?;
            match f {
                Value::Op(o) => o.call(&vals),
                v => Err(gen_err(format!(
                    "Attempted to apply non-operator {}",
                    ppr(&v)
                ))),
            }
        }
    }
}

fn except_update(ctx: &Ctx, cur: &Value, keys: &[Value], val: &IrRef, env: &Env) -> VResult<Value> {
    if keys.is_empty() {
        return eval(ctx, val, &env.push(cur.clone()));
    }
    let k = &keys[0];
    match cur {
        Value::Tuple(t) => {
            if let Value::Int(i) = k {
                if *i >= 1 && (*i as usize) <= t.len() {
                    let mut v = (**t).clone();
                    let idx = *i as usize - 1;
                    v[idx] = except_update(ctx, &t[idx], &keys[1..], val, env)?;
                    return Ok(Value::tuple(v));
                }
            }
            Ok(cur.clone())
        }
        Value::Record(r) => {
            if let Value::Str(s) = k {
                if let Some(i) = r.names.iter().position(|n| n == s) {
                    let mut values = r.values.clone();
                    values[i] = except_update(ctx, &r.values[i], &keys[1..], val, env)?;
                    return Ok(Value::Record(Arc::new(crate::value::Record {
                        names: r.names.clone(),
                        values,
                        order: r.order.clone(),
                    })));
                }
            }
            Ok(cur.clone())
        }
        Value::Fcn(f) => {
            let idx = match &f.domain {
                FcnDomain::Interval(lo, hi) => match k {
                    Value::Int(i) if i >= lo && i <= hi => Some((*i - *lo) as usize),
                    _ => None,
                },
                // Tool OPCODE_exc: `result.select(lhs)` (FcnRcdValue.selectBinarySearch).
                FcnDomain::Values(d) => crate::value::find_in_sorted(d, k)?,
            };
            match idx {
                Some(i) => {
                    let mut values = f.values.clone();
                    values[i] = except_update(ctx, &f.values[i], &keys[1..], val, env)?;
                    let domain = match &f.domain {
                        FcnDomain::Interval(a, b) => FcnDomain::Interval(*a, *b),
                        FcnDomain::Values(d) => FcnDomain::Values(d.clone()),
                    };
                    Ok(Value::Fcn(Arc::new(Fcn { domain, values })))
                }
                None => Ok(cur.clone()),
            }
        }
        Value::FcnLambda(f) => {
            // Finite domain: materialize (TLC normalizes too). Infinite domain:
            // record the override like FcnLambdaValue.excepts.
            if !f.domain().member(k)? {
                return Ok(cur.clone());
            }
            let old = f.apply(k)?;
            let new = except_update(ctx, &old, &keys[1..], val, env)?;
            match f.as_any().downcast_ref::<LambdaFcn>() {
                Some(l) => {
                    let mut excepts = l.excepts.clone();
                    excepts.push((k.clone(), new));
                    Ok(Value::FcnLambda(Arc::new(LambdaFcn {
                        spec: l.spec.clone(),
                        domain: l.domain.clone(),
                        bounds: l.bounds.clone(),
                        body: l.body.clone(),
                        env: l.env.clone(),
                        s0: l.s0.clone(),
                        s1: l.s1.clone(),
                        excepts,
                    })))
                }
                None => Err(gen_err("EXCEPT on this function value is not supported")),
            }
        }
        _ => Err(gen_err(format!(
            "Attempted to apply EXCEPT to the value\n{}\nwhich is not a function.",
            ppr(cur)
        ))),
    }
}

// ----------------------------------------------------------- builtins

#[inline(never)]
fn eval_builtin_ir(ctx: &Ctx, ir: &IrRef, b: Bi, args: &[IrRef], env: &Env) -> VResult<Value> {
    // Lazy/short-circuit builtins.
    match b {
        Bi::Assert => {
            let c = eval(ctx, &args[0], env)?;
            match c {
                Value::Bool(true) => return Ok(TRUE),
                Value::Bool(false) => {
                    let out = eval(ctx, &args[1], env)?;
                    let s = match &out {
                        Value::Str(s) => format!("\"{}\"", s),
                        v => ppr(v),
                    };
                    return Err(EvalError::code(ec::TLC_VALUE_ASSERT_FAILED, vec![s]));
                }
                v => return Err(crate::modules::arg_err("first", "Assert", "boolean", &v)),
            }
        }
        Bi::AssertError => {
            let expected = eval(ctx, &args[0], env)?;
            return match eval(ctx, &args[1], env) {
                Ok(_) => Ok(FALSE),
                Err(e) => {
                    let msg = crate::checker::error_text(&e);
                    Ok(Value::Bool(
                        Value::str(&msg).equals(&expected).unwrap_or(false),
                    ))
                }
            };
        }
        _ => {}
    }
    if b == Bi::TLCEval && !args[0].uses_state() && env.0.is_none() {
        return crate::modules::tlc_eval_const(eval(ctx, &args[0], env)?);
    }
    // Fast path: integer arithmetic/comparison on two ints, without
    // allocating an argument vector. Anything else (non-ints, overflow,
    // a non-positive modulus) falls back to the general path with the same,
    // already evaluated arguments, so results and errors are unchanged.
    let vals = if args.len() == 2
        && matches!(
            b,
            Bi::Plus
                | Bi::Minus
                | Bi::Times
                | Bi::Lt
                | Bi::Le
                | Bi::Gt
                | Bi::Ge
                | Bi::DotDot
                | Bi::Mod
        ) {
        let x = eval(ctx, &args[0], env)?;
        let y = eval(ctx, &args[1], env)?;
        if let (Value::Int(i), Value::Int(j)) = (&x, &y) {
            let (i, j) = (*i, *j);
            let fast = match b {
                Bi::Plus => i.checked_add(j).map(Value::Int),
                Bi::Minus => i.checked_sub(j).map(Value::Int),
                Bi::Times => i.checked_mul(j).map(Value::Int),
                Bi::Lt => Some(Value::Bool(i < j)),
                Bi::Le => Some(Value::Bool(i <= j)),
                Bi::Gt => Some(Value::Bool(i > j)),
                Bi::Ge => Some(Value::Bool(i >= j)),
                Bi::DotDot => Some(Value::Interval(i, j)),
                Bi::Mod if j > 0 => {
                    let r = i % j;
                    Some(Value::Int(if r < 0 { r + j } else { r }))
                }
                _ => None,
            };
            if let Some(v) = fast {
                return Ok(v);
            }
        }
        vec![x, y]
    } else {
        args.iter()
            .map(|a| eval(ctx, a, env))
            .collect::<VResult<Vec<_>>>()?
    };
    crate::modules::eval_builtin(ctx, b, vals).map_err(|mut e| {
        if let Some(rest) = e.msg.strip_prefix(crate::modules::NEEDS_LOCATION) {
            e.msg = format!("{}\n{}", rest, crate::checker::location(ctx.spec, ir));
        }
        e
    })
}

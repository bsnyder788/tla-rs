//! Initial- and next-state enumeration (port of `Tool.getInitStates` /
//! `Tool.getNextStates`).
//!
//! The action is processed left to right; conjuncts not yet processed are kept
//! in a stack-allocated continuation list (TLC's `ActionItemList`). An
//! assignment `x' = e` / `x' \in S` binds an unassigned variable; disjunctions
//! and existential quantifiers branch. Assignments are undone via a trail when
//! a branch returns.

use crate::compile::Spec;
use crate::eval::*;
use crate::ir::*;
use crate::value::*;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Init,
    Next,
}

/// Receives the successor and the unsatisfied conjunct of
/// `Tool.processUnsatisfied` (`-dump dot,constrained`).
pub type UnsatisfiedHook = Box<dyn FnMut(&[Value], &IrRef)>;

thread_local! {
    static UNSAT_ON: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static UNSAT_HOOK: std::cell::RefCell<Option<UnsatisfiedHook>> = const { std::cell::RefCell::new(None) };
}

/// Install (or remove) this thread's receiver of unsatisfied successors.
pub fn set_unsatisfied_hook(h: Option<UnsatisfiedHook>) {
    UNSAT_ON.with(|c| c.set(h.is_some()));
    UNSAT_HOOK.with(|x| *x.borrow_mut() = h);
}

pub enum ContKind<'c> {
    Items(&'c [IrRef], &'c Env),
    /// `<<A>>_v`: after A, require v' # v.
    Changed(&'c IrRef, &'c Env),
    /// Remaining instances of a `\A` body (TLC OPCODE_bf).
    Forall(&'c IrRef, &'c [Env]),
    /// Leaving an operator-argument expression: restore `no_byname`.
    Flag(bool),
}

pub struct Cont<'c> {
    kind: ContKind<'c>,
    next: Option<&'c Cont<'c>>,
    /// `ActionItemList.cm` (coverage).
    cm: u32,
}

#[inline]
fn cov_cur() -> u32 {
    if crate::coverage::on() {
        crate::coverage::cur()
    } else {
        crate::coverage::NONE
    }
}

/// Callback receiving each generated (possibly partial) state. Return
/// Ok(false) to stop enumeration.
pub type Sink<'s> = dyn FnMut(&[Option<Value>]) -> VResult<bool> + 's;

pub struct Gen<'a, 's> {
    pub spec: &'a Arc<Spec>,
    pub mode: Mode,
    pub s0: &'a [Value],
    /// The state under construction (s1 for Next, s0 for Init).
    pub st: Vec<Option<Value>>,
    pub sink: &'a mut Sink<'s>,
    pub stopped: bool,
    /// States generated internally that count towards "states generated"
    /// (intermediate states of `\cdot`).
    pub extra_generated: u64,
    /// Computing ENABLED (Tool.enabled): substituted instance variables bind
    /// by name.
    pub enabled_mode: bool,
    /// Inside an ENABLED operand reached through an operator argument (a
    /// LazyValue evaluated in its call-site context): substituted instance
    /// variables resolve to the substituted expressions, not by name.
    no_byname: bool,
    /// Number of states passed to the sink (TLC's `copy != s1`).
    emitted: u64,
    /// The node whose call-stack frame [`Self::gen_nodebug`] pushed before
    /// processing it with coverage (not pushed again by `gen_nocov`).
    cs_top: *const Ir,
    /// Number of currently unassigned slots in `st` (`O(1)` all-assigned check).
    unassigned: usize,
    /// Cached `mode == Mode::Init || mp::is_warn()` for `resume0`.
    all_assigned_check: bool,
    /// Slots of `st` holding a borrowed copy of the variable's value in `s0` (see
    /// [`Self::borrow_unchanged`]), which must be forgotten, never dropped.
    /// Bitset for `i < 64`, overflow Vec only for specs with `> 64` variables.
    borrowed_bits: u64,
    borrowed_extra: Vec<bool>,
}

impl Drop for Gen<'_, '_> {
    fn drop(&mut self) {
        // Normally every borrowed slot has been released; this covers unwinding.
        let mut bits = self.borrowed_bits;
        while bits != 0 {
            let i = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            if i < self.st.len() {
                std::mem::forget(self.st[i].take());
            }
        }
        for (k, &b) in self.borrowed_extra.iter().enumerate() {
            let i = 64 + k;
            if b && i < self.st.len() {
                std::mem::forget(self.st[i].take());
            }
        }
    }
}

/// `x \in S` in Init/Next with `S` not enumerable (kept out of line so
/// that the generator's hot code stays small enough to inline its helpers).
#[cold]
#[inline(never)]
fn in_not_enumerable_err(spec: &Spec, mode: Mode, ir: &IrRef) -> EvalError {
    EvalError::new(format!(
        "In computing {} states, the right side of \\IN is not enumerable.\n{}",
        if mode == Mode::Init {
            "initial"
        } else {
            "next"
        },
        crate::checker::location(spec, ir)
    ))
}

impl<'a, 's> Gen<'a, 's> {
    pub fn new(spec: &'a Arc<Spec>, mode: Mode, s0: &'a [Value], sink: &'a mut Sink<'s>) -> Self {
        let n = spec.vars.len();
        Gen {
            spec,
            mode,
            s0,
            st: vec![None; n],
            sink,
            stopped: false,
            extra_generated: 0,
            enabled_mode: false,
            no_byname: false,
            emitted: 0,
            cs_top: std::ptr::null(),
            unassigned: n,
            all_assigned_check: mode == Mode::Init || crate::mp::is_warn(),
            borrowed_bits: 0,
            borrowed_extra: Vec::new(),
        }
    }

    /// `UNCHANGED x` sets the (unassigned) slot of `x` to its current value. That value is
    /// usually shared by many states (and workers): instead of a clone, which would update its
    /// reference counts for every successor of every state, the slot gets a bitwise copy that
    /// is never dropped ([`Self::release_unchanged`]). `s0` outlives the generator.
    #[inline]
    fn borrow_unchanged(&mut self, i: usize) {
        debug_assert!(self.st[i].is_none());
        // SAFETY: the copy shares `s0[i]`'s (immutable, reference-counted) data, which
        // outlives `self`; it is never dropped: `release_unchanged` (or `Drop`, if unwinding)
        // forgets it. Slots are only ever written while empty (`assign`, `borrow_unchanged`),
        // so it is not overwritten in between; clones of it are ordinary clones.
        self.st[i] = Some(unsafe { std::ptr::read(&self.s0[i]) });
        self.unassigned -= 1;
        if i < 64 {
            self.borrowed_bits |= 1u64 << i;
        } else {
            let k = i - 64;
            if self.borrowed_extra.len() <= k {
                self.borrowed_extra.resize(self.st.len() - 64, false);
            }
            self.borrowed_extra[k] = true;
        }
    }

    #[inline]
    fn release_unchanged(&mut self, i: usize) {
        if i < 64 {
            debug_assert!((self.borrowed_bits & (1u64 << i)) != 0);
            self.borrowed_bits &= !(1u64 << i);
        } else {
            let k = i - 64;
            debug_assert!(self.borrowed_extra[k]);
            self.borrowed_extra[k] = false;
        }
        std::mem::forget(self.st[i].take());
        self.unassigned += 1;
    }

    fn eval_v(&self, ir: &IrRef, env: &Env) -> VResult<Value> {
        if self.mode == Mode::Init
            && crate::eval::HOOKS.load(std::sync::atomic::Ordering::Relaxed)
                == crate::eval::HOOK_DEBUG
        {
            // Tool.getInitStates evaluates with EvalControl.Init.
            return crate::debug::with_init(|| self.eval_v0(ir, env));
        }
        self.eval_v0(ir, env)
    }

    fn eval_v0(&self, ir: &IrRef, env: &Env) -> VResult<Value> {
        let ctx = match self.mode {
            Mode::Init => Ctx {
                spec: self.spec,
                s0: StateView::Partial(&self.st),
                s1: StateView::None,
                primed: true,
            },
            Mode::Next => Ctx::new(
                self.spec,
                StateView::Full(self.s0),
                StateView::Partial(&self.st),
            ),
        };
        eval(&ctx, ir, env)
    }

    #[inline]
    fn eval_b(&self, ir: &IrRef, env: &Env) -> VResult<bool> {
        match self.eval_v(ir, env)? {
            Value::Bool(b) => Ok(b),
            v => Err(self.not_bool(&v)),
        }
    }

    #[cold]
    #[inline(never)]
    fn not_bool(&self, v: &Value) -> EvalError {
        EvalError::new(match self.mode {
            Mode::Init => format!(
                "In evaluation, the initial-state predicate evaluated to the non-boolean value:\n{}",
                ppr(v)
            ),
            Mode::Next => format!(
                "In computing next states, TLC expected a boolean expression,\nbut instead found {}.",
                ppr(v)
            ),
        })
    }

    fn ctx(&self) -> Ctx<'_> {
        match self.mode {
            // The partial state changes during Init enumeration: never cache lazy values.
            Mode::Init => Ctx {
                spec: self.spec,
                s0: StateView::Partial(&self.st),
                s1: StateView::None,
                primed: true,
            },
            Mode::Next => Ctx::new(
                self.spec,
                StateView::Full(self.s0),
                StateView::Partial(&self.st),
            ),
        }
    }

    /// The state variable an expression denotes (looking through argument
    /// thunks, zero-arity definitions and substitutions), for `e'` targets.
    fn unprimed_var(&self, ir: &IrRef, env: &Env) -> Option<usize> {
        match &ir.kind {
            IrKind::Var(i) => Some(*i),
            IrKind::SubstRef(_, inner) => self.unprimed_var(inner, env),
            IrKind::Call(id, args) if args.is_empty() => {
                let b = self.spec.ops[*id].body.as_ref()?;
                self.unprimed_var(b, &Env::empty())
            }
            IrKind::Local(k) => match env.resolved(*k) {
                SlotRef::Thunk(t) => self.unprimed_var(&t.ir, &t.env),
                _ => None,
            },
            _ => None,
        }
    }

    /// If `ir` denotes an assignable variable in this mode, return its index.
    /// Looks through operator parameters bound to (lazy) variable references.
    fn target(&self, ir: &IrRef, env: &Env) -> Option<usize> {
        match (&ir.kind, self.mode) {
            (IrKind::Var(i), Mode::Init) => Some(*i),
            (IrKind::PrimedVar(i), Mode::Next) => Some(*i),
            (IrKind::Prime(inner), Mode::Next) => self.unprimed_var(inner, env),
            // getPrimedVar looks through `LET y == v' IN y`.
            (IrKind::Let(defs, body), _) => match &body.kind {
                IrKind::Local(k) if *k < defs.len() && defs[defs.len() - 1 - *k].arity == 0 => {
                    let d = &defs[defs.len() - 1 - *k];
                    let e2 = crate::eval::push_let(env, defs);
                    self.target(&d.body, &e2)
                }
                _ => None,
            },
            // A substituted instance variable (unprimed in Init).
            (IrKind::SubstRef(_, inner), _) => self.target(inner, env),
            // A primed substituted instance variable: the substituted expression.
            (IrKind::SubstPrime(_, inner, _), _) => self.target(inner, env),
            // Tool.getPrimedVar looks through zero-arity definitions.
            (IrKind::Call(id, args), _) if args.is_empty() => {
                let b = self.spec.ops[*id].body.as_ref()?;
                self.target(b, &Env::empty())
            }
            (IrKind::Local(k), _) => match env.resolved(*k) {
                SlotRef::Thunk(t) => self.target(&t.ir, &t.env),
                // A zero-arity LET definition: look through to its body.
                SlotRef::Let(defs, j, _) if defs[j].arity == 0 && defs[j].fcn.is_none() => {
                    let n = defs.len();
                    let def_env = env.drop_n(*k - (n - 1 - j));
                    let body = defs[j].body.clone();
                    self.target(&body, &def_env)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Hand the generated state to the sink (`IStateFunctor.addElement`;
    /// with the debugger, `WrapperStateFunctor` shows the completed initial
    /// state first).
    fn emit(&mut self) -> VResult<bool> {
        if self.mode == Mode::Init
            && crate::eval::HOOKS.load(std::sync::atomic::Ordering::Relaxed)
                == crate::eval::HOOK_DEBUG
        {
            let st = self.st.clone();
            let sink = &mut self.sink;
            return crate::debug::init_state_frame(&st, || {
                crate::debug::without_init(|| (sink)(&st))
            });
        }
        (self.sink)(&self.st)
    }

    /// `Tool.processUnsatisfied(s0, action, s1, pred, ...)`: once every
    /// variable is assigned, the conjunct `pred` is false for the successor
    /// (`INextStateFunctor.addUnsatisfiedState`; see [`set_unsatisfied_hook`]).
    #[inline]
    fn unsatisfied(&self, pred: &IrRef) {
        if self.mode == Mode::Next && !self.enabled_mode && UNSAT_ON.with(|c| c.get()) {
            self.unsatisfied_cold(pred);
        }
    }

    #[cold]
    #[inline(never)]
    fn unsatisfied_cold(&self, pred: &IrRef) {
        let st: Vec<Value> = self.st.iter().flatten().cloned().collect();
        UNSAT_HOOK.with(|h| {
            if let Some(f) = h.borrow_mut().as_mut() {
                f(&st, pred);
            }
        });
    }

    fn resume(&mut self, cont: Option<&Cont>) -> VResult<()> {
        if crate::coverage::on() {
            return self.resume_cov(cont);
        }
        self.resume0(cont)
    }

    fn resume0(&mut self, cont: Option<&Cont>) -> VResult<()> {
        if self.stopped {
            return Ok(());
        }
        match cont {
            None => {
                self.emitted += 1;
                if !self.emit()? {
                    self.stopped = true;
                }
                Ok(())
            }
            Some(c) if self.unassigned == 0 && self.all_assigned_check => {
                // Tool.getInitStates / getNextStatesAllAssigned: once every
                // variable is assigned, the pending conjuncts are evaluated as
                // booleans instead of being enumerated (no duplicate states).
                let saved = self.no_byname;
                let mut cur = Some(c);
                while let Some(node) = cur {
                    let ok = match &node.kind {
                        ContKind::Flag(old) => {
                            self.no_byname = *old;
                            true
                        }
                        ContKind::Items(items, env) => {
                            let mut all = true;
                            for it in items.iter() {
                                if !self.eval_b_item(it, env)? {
                                    self.unsatisfied(it);
                                    all = false;
                                    break;
                                }
                            }
                            all
                        }
                        ContKind::Forall(body, envs) => {
                            let mut all = true;
                            for e in envs.iter() {
                                if !self.eval_b_item(body, e)? {
                                    self.unsatisfied(body);
                                    all = false;
                                    break;
                                }
                            }
                            all
                        }
                        ContKind::Changed(v, env) => {
                            let ctx = self.ctx();
                            let c2 = Ctx {
                                spec: ctx.spec,
                                s0: ctx.s1,
                                s1: StateView::None,
                                primed: true,
                            };
                            // Tool CHANGED: v1 (current state) first, then v1.equals(v2).
                            let before = eval(&ctx, v, env)?;
                            let after = {
                                let _g = crate::eval::PrimedControl::set(self.enabled_mode);
                                eval(&c2, v, env)?
                            };
                            !before.equals(&after)?
                        }
                    };
                    if !ok {
                        self.no_byname = saved;
                        return Ok(());
                    }
                    cur = node.next;
                }
                self.no_byname = saved;
                self.emitted += 1;
                if !self.emit()? {
                    self.stopped = true;
                }
                Ok(())
            }
            Some(c) => match &c.kind {
                ContKind::Flag(old) => {
                    let inner = self.no_byname;
                    self.no_byname = *old;
                    let r = self.resume(c.next);
                    self.no_byname = inner;
                    r
                }
                ContKind::Items(items, env) => self.items(items, env, c.next),
                ContKind::Forall(body, envs) => self.forall(body, envs, c.next),
                ContKind::Changed(v, env) => {
                    let ctx = self.ctx();
                    let c2 = Ctx {
                        spec: ctx.spec,
                        s0: ctx.s1,
                        s1: StateView::None,
                        primed: true,
                    };
                    // Tool CHANGED: v1 (current state) first, then v1.equals(v2).
                    let before = eval(&ctx, v, env)?;
                    let after = {
                        let _g = crate::eval::PrimedControl::set(self.enabled_mode);
                        eval(&c2, v, env)?
                    };
                    if !before.equals(&after)? {
                        self.resume(c.next)
                    } else {
                        Ok(())
                    }
                }
            },
        }
    }

    fn items(&mut self, items: &[IrRef], env: &Env, cont: Option<&Cont>) -> VResult<()> {
        if items.is_empty() {
            return self.resume(cont);
        }
        if items.len() == 1 {
            return self.gen(&items[0], env, cont);
        }
        let c = Cont {
            kind: ContKind::Items(&items[1..], env),
            next: cont,
            cm: cov_cur(),
        };
        self.gen(&items[0], env, Some(&c))
    }

    fn forall(&mut self, body: &IrRef, envs: &[Env], cont: Option<&Cont>) -> VResult<()> {
        if envs.is_empty() {
            return self.resume(cont);
        }
        if envs.len() == 1 {
            return self.gen(body, &envs[0], cont);
        }
        let c = Cont {
            kind: ContKind::Forall(body, &envs[1..]),
            next: cont,
            cm: cov_cur(),
        };
        self.gen(body, &envs[0], Some(&c))
    }

    fn assign(&mut self, i: usize, v: Value, cont: Option<&Cont>) -> VResult<()> {
        let cov = crate::coverage::on();
        if cov {
            crate::eval::cov_normalize_cost(&v);
        }
        // Java keeps the value as computed; a set TLC cannot normalize only
        // fails later, when the state is fingerprinted (outside evaluation).
        let v = match crate::eval::normalize_state_value(&v) {
            Ok(Some(n)) => {
                if cov {
                    crate::covcost::state_value(&v, &n);
                }
                n
            }
            Ok(None) => {
                if cov {
                    crate::covcost::state_value(&v, &v);
                }
                v
            }
            Err(_) => v,
        };
        self.st[i] = Some(v);
        self.unassigned -= 1;
        let r = self.resume(cont);
        self.st[i] = None;
        self.unassigned += 1;
        r
    }

    pub fn gen(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        if (crate::eval::HOOKS.load(std::sync::atomic::Ordering::Relaxed)
            & (crate::eval::HOOK_CALLSTACK | crate::eval::HOOK_DEBUG))
            == crate::eval::HOOK_DEBUG
            && !self.enabled_mode
        {
            return self.gen_debug(ir, env, cont);
        }
        self.gen_nodebug(ir, env, cont)
    }

    /// `DebugTool.getInitStatesAppl` / `getNextStatesAppl`: a frame for each
    /// operator application of the initial predicate / next-state relation.
    #[inline(never)]
    fn gen_debug(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        let next = self.mode == Mode::Next;
        loop {
            let s0 = if next { Some(self.s0) } else { None };
            let tok = crate::debug::gen_begin(self.spec, ir, env, next, s0, &self.st)?;
            let r = self.gen_nodebug(ir, env, cont);
            match tok {
                None => return r,
                Some(t) => {
                    if let Some(r) = crate::debug::gen_end(t, r, ir) {
                        return r;
                    }
                }
            }
        }
    }

    fn gen_nodebug(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        if crate::coverage::on() && crate::coverage::cur() != crate::coverage::NONE {
            if crate::eval::callstack::enabled() {
                return self.gen_cov_callstack(ir, env, cont);
            }
            return self.gen_cov(ir, env, cont);
        }
        self.gen_nocov(ir, env, cont)
    }

    /// The CallStackTool replay counts too (it shares the cost model).
    #[cold]
    #[inline(never)]
    fn gen_cov_callstack(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        let subst = crate::eval::callstack::inst_frame(ir);
        if let Some(f) = &subst {
            crate::eval::callstack::push(f);
        }
        crate::eval::callstack::push(ir);
        let saved = std::mem::replace(&mut self.cs_top, Arc::as_ptr(ir));
        let r = self.gen_cov(ir, env, cont);
        self.cs_top = saved;
        cs_leave(&r, subst.is_some());
        r
    }

    fn gen_nocov(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        if crate::eval::callstack::enabled() {
            return self.gen_callstack(ir, env, cont);
        }
        self.gen_inner(ir, env, cont)
    }

    /// [`Self::gen_nocov`] recording the call stack (`CallStackTool`).
    #[cold]
    #[inline(never)]
    fn gen_callstack(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        if std::ptr::eq(self.cs_top, Arc::as_ptr(ir)) {
            self.cs_top = std::ptr::null();
            return self.gen_inner(ir, env, cont);
        }
        let subst = crate::eval::callstack::inst_frame(ir);
        if let Some(f) = &subst {
            crate::eval::callstack::push(f);
        }
        crate::eval::callstack::push(ir);
        let r = self.gen_inner(ir, env, cont);
        cs_leave(&r, subst.is_some());
        r
    }

    fn gen_inner(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        if self.stopped {
            return Ok(());
        }
        use IrKind::*;
        match &ir.kind {
            And(items) => self.items(items, env, cont),
            Or(items) => {
                for it in items {
                    self.gen(it, env, cont)?;
                    if self.stopped {
                        break;
                    }
                }
                Ok(())
            }
            // Common case `\E x \in S`: iterate the elements directly, reusing
            // the top ValNode in place when not captured by a closure/thunk.
            Exists(bounds, body)
                if bounds.len() == 1 && matches!(bounds[0], crate::ir::BoundIr::Names(1, _)) =>
            {
                let elems = {
                    let ctx = self.ctx();
                    crate::eval::bound_elems(&ctx, &bounds[0], env)?
                };
                let mut iter = elems.iter();
                if let Some(first) = iter.next() {
                    let mut env2 = env.push(first.clone());
                    self.gen(body, &env2, cont)?;
                    if !self.stopped {
                        for e in iter {
                            env2.replace_top(e.clone());
                            self.gen(body, &env2, cont)?;
                            if self.stopped {
                                break;
                            }
                        }
                    }
                }
                Ok(())
            }
            Exists(bounds, body) => {
                // Enumerate bindings, then recurse.
                let mut envs = vec![];
                {
                    let ctx = self.ctx();
                    for_each_binding(&ctx, bounds, env, &mut |e| {
                        envs.push(e.clone());
                        Ok(true)
                    })?;
                }
                for e in envs {
                    self.gen(body, &e, cont)?;
                    if self.stopped {
                        break;
                    }
                }
                Ok(())
            }
            // Tool.getInitStates/getNextStates OPCODE_implies: P => Q
            // enumerates Q when P holds.
            Implies(p, q) => match self.eval_v(p, env)? {
                Value::Bool(true) => self.gen(q, env, cont),
                Value::Bool(false) => self.resume(cont),
                v => Err(crate::value::EvalError::new(match self.mode {
                    Mode::Init => format!(
                        "In computing initial states of a predicate of form P => Q, P was {}\n.",
                        crate::eval::kind_string(&v)
                    ),
                    Mode::Next => format!(
                        "In computing next states of a predicate of the form P => Q, P was\n{}.",
                        crate::eval::kind_string(&v)
                    ),
                })),
            },
            If(c, a, b) => {
                if self.eval_b(c, env)? {
                    self.gen(a, env, cont)
                } else {
                    self.gen(b, env, cont)
                }
            }
            Case(arms, other) => {
                for (c, r) in arms {
                    if self.eval_b(c, env)? {
                        return self.gen(r, env, cont);
                    }
                }
                match other {
                    Some(o) => self.gen(o, env, cont),
                    None => Err(EvalError::new(
                        "Attempted to evaluate a CASE with no conditions true.",
                    )),
                }
            }
            Let(defs, body) => {
                let e2 = push_let(env, defs);
                let _dbg = crate::debug::enum_let(&e2, defs.len());
                self.gen(body, &e2, cont)
            }
            Call(id, args) => {
                let spec: &'a Arc<Spec> = self.spec;
                let op = &spec.ops[*id];
                // Like Tool.getNextStatesApplImpl: a user-defined operator is
                // always expanded (its disjunctions branch) unless TLC has
                // precomputed it as a constant definition, whose value is then
                // used as a boolean.
                if op.special {
                    if op.constant {
                        return self.gen_constant(ir, env, cont);
                    }
                    // A RECURSIVE operator.
                    stack_check()?;
                }
                let e2 = {
                    let ctx = self.ctx();
                    bind_args(&ctx, args, env)?
                };
                match &op.body {
                    Some(b) => self.gen(b, &e2, cont),
                    None => Ok(()),
                }
            }
            // The reference of a cyclic redefinition (`CONSTANT F <- RF` in
            // RF): Tool.getInitStates/getNextStates expand the recursive call
            // of RF like any operator application, until Java's
            // StackOverflowError.
            StackOverflow(call) => self.gen_cyclic_redefinition(call, env, cont),
            CallLocal(k, args) => {
                if let SlotRef::Let(defs, j, _) = env.resolved(*k) {
                    if defs[j].recursive {
                        stack_check()?;
                    }
                    let n = defs.len();
                    let def_env = env.drop_n(*k - (n - 1 - j));
                    let e = {
                        let ctx = self.ctx();
                        crate::eval::bind_args_onto(&ctx, args, env, &def_env, false)?
                    };
                    let body = defs[j].body.clone();
                    return self.gen(&body, &e, cont);
                }
                if self.eval_b(ir, env)? {
                    self.resume(cont)
                } else {
                    Ok(())
                }
            }
            Local(k) => {
                // An action passed as an operator argument: enumerate through the thunk.
                if let SlotRef::Thunk(t) = env.resolved(*k) {
                    let (tir, tenv) = (t.ir.clone(), t.env.clone());
                    if self.enabled_mode && !self.no_byname {
                        // Tool.enabled on a LazyValue: its context resolves
                        // substituted variables (getPrimedVar -> the real var).
                        self.no_byname = true;
                        let c = Cont {
                            kind: ContKind::Flag(false),
                            next: cont,
                            cm: cov_cur(),
                        };
                        let r = self.gen(&tir, &tenv, Some(&c));
                        self.no_byname = false;
                        return r;
                    }
                    return self.gen(&tir, &tenv, cont);
                }
                // Zero-arity LET definition used as an action.
                if let SlotRef::Let(defs, j, _) = env.resolved(*k) {
                    if defs[j].fcn.is_none() {
                        let n = defs.len();
                        let e = env.drop_n(*k - (n - 1 - j));
                        let body = defs[j].body.clone();
                        return self.gen(&body, &e, cont);
                    }
                }
                if self.eval_b(ir, env)? {
                    self.resume(cont)
                } else {
                    Ok(())
                }
            }
            // Tool.enabled OPCODE_eq / OPCODE_in: getPrimedVar resolves a
            // substituted instance variable to its *name*; if a state variable
            // of that name exists it is bound, otherwise the conjunct holds.
            Eq(lhs, rhs) | In(lhs, rhs)
                if self.enabled_mode && !self.no_byname && matches!(lhs.kind, SubstPrime(..)) =>
            {
                let SubstPrime(name, _, _) = &lhs.kind else {
                    unreachable!()
                };
                let is_in = matches!(ir.kind, In(..));
                match self.spec.var_index(name) {
                    // The instance variable's name is a state variable: bind it.
                    // TLCStateFun binds by name, so later by-name lookups of
                    // the instance variable (e.g. in the CHANGED subscript) see
                    // the bound value as well.
                    Some(i) if self.st[i].is_none() => {
                        let v = self.eval_v(rhs, env)?;
                        let vals = if is_in { v.elements()? } else { vec![v] };
                        for e in vals {
                            crate::eval::push_enabled_binding(name, e.clone());
                            let r = self.assign(i, e, cont);
                            crate::eval::pop_enabled_binding();
                            r?;
                            if self.stopped {
                                break;
                            }
                        }
                        Ok(())
                    }
                    Some(i) => {
                        let v = self.eval_v(rhs, env)?;
                        let cur = self.st[i].clone().unwrap();
                        let ok = if is_in {
                            v.member(&cur)?
                        } else {
                            cur.equals(&v)?
                        };
                        if ok {
                            self.resume(cont)
                        } else {
                            Ok(())
                        }
                    }
                    // Otherwise bind by name (TLCStateFun).
                    None => match crate::eval::enabled_binding(name) {
                        Some(cur) => {
                            let v = self.eval_v(rhs, env)?;
                            let ok = if is_in {
                                v.member(&cur)?
                            } else {
                                cur.equals(&v)?
                            };
                            if ok {
                                self.resume(cont)
                            } else {
                                Ok(())
                            }
                        }
                        None => {
                            let v = self.eval_v(rhs, env)?;
                            let vals = if is_in { v.elements()? } else { vec![v] };
                            for e in vals {
                                crate::eval::push_enabled_binding(name, e);
                                let r = self.resume(cont);
                                crate::eval::pop_enabled_binding();
                                r?;
                                if self.stopped {
                                    break;
                                }
                            }
                            Ok(())
                        }
                    },
                }
            }
            // Tool.getInitStates/getNextStates OPCODE_subseteq: `x \subseteq S`
            // with x unassigned enumerates SUBSET S.
            Builtin(crate::builtins::Bi::Subseteq, args)
                if args.len() == 2 && {
                    matches!(self.target(&args[0], env), Some(i) if self.st[i].is_none())
                } =>
            {
                let i = self.target(&args[0], env).unwrap();
                let rset = self.eval_v(&args[1], env)?;
                let subsets = Value::lazy(LazySet::Subset(rset));
                for e in subsets.elements()? {
                    self.assign(i, e, cont)?;
                    if self.stopped {
                        break;
                    }
                }
                Ok(())
            }
            Eq(lhs, rhs) => {
                if let Some(i) = self.target(lhs, env) {
                    if self.st[i].is_none() {
                        let v = self.eval_v(rhs, env)?;
                        return self.assign(i, v, cont);
                    }
                    if crate::coverage::on() && crate::coverage::cur() != crate::coverage::NONE {
                        // OPCODE_eq of an assigned variable: lval.equals(rval)
                        // (the coverage counts show `x'` is not evaluated).
                        let v = self.eval_v(rhs, env)?;
                        let cur = self.st[i].clone().unwrap();
                        return if cur.equals(&v)? {
                            self.resume(cont)
                        } else {
                            Ok(())
                        };
                    }
                }
                if self.eval_b(ir, env)? {
                    self.resume(cont)
                } else {
                    Ok(())
                }
            }
            In(lhs, rhs) => {
                if let Some(i) = self.target(lhs, env) {
                    if self.st[i].is_none() {
                        let s = self.eval_v(rhs, env)?;
                        if !s.is_set() || !s.is_enumerable() {
                            // Tool.getInitStates / getNextStates OPCODE_in.
                            return Err(in_not_enumerable_err(self.spec, self.mode, ir));
                        }
                        // TLC iterates the set in its enumeration order (Value.elements()).
                        match &s {
                            Value::Interval(lo, hi) => {
                                for x in *lo..=*hi {
                                    self.assign(i, Value::Int(x), cont)?;
                                    if self.stopped {
                                        break;
                                    }
                                }
                            }
                            Value::Set(elems) => {
                                for v in elems.iter() {
                                    self.assign(i, v.clone(), cont)?;
                                    if self.stopped {
                                        break;
                                    }
                                }
                            }
                            _ => {
                                let elems = s.elements()?;
                                for v in elems.iter() {
                                    self.assign(i, v.clone(), cont)?;
                                    if self.stopped {
                                        break;
                                    }
                                }
                            }
                        }
                        return Ok(());
                    }
                    if crate::coverage::on() && crate::coverage::cur() != crate::coverage::NONE {
                        // OPCODE_in of an assigned variable: rval.member(lval).
                        let s = self.eval_v(rhs, env)?;
                        let cur = self.st[i].clone().unwrap();
                        return if s.member(&cur)? {
                            self.resume(cont)
                        } else {
                            Ok(())
                        };
                    }
                }
                if self.eval_b(ir, env)? {
                    self.resume(cont)
                } else {
                    Ok(())
                }
            }
            Forall(bounds, body) => {
                let mut envs = vec![];
                {
                    let ctx = self.ctx();
                    for_each_binding(&ctx, bounds, env, &mut |e| {
                        envs.push(e.clone());
                        Ok(true)
                    })?;
                }
                self.forall(body, &envs, cont)
            }
            FunApp(f, a) => {
                let fv = self.eval_v(f, env)?;
                if matches!(fv, Value::FcnLambda(_)) {
                    let arg = self.eval_v(a, env)?;
                    if let Some((body, env2)) = crate::eval::lambda_body_env(&fv, &arg)? {
                        return self.gen(&body, &env2, cont);
                    }
                    if let Value::Bool(b) = fv.apply(&arg)? {
                        return if b { self.resume(cont) } else { Ok(()) };
                    }
                } else if fv.is_fcn_like() {
                    let arg = self.eval_v(a, env)?;
                    let v = fv
                        .apply(&arg)
                        .or_else(|e| Err(self.select_err(ir, &fv, e)))?;
                    if let Value::Bool(b) = v {
                        return if b { self.resume(cont) } else { Ok(()) };
                    }
                }
                if self.eval_b(ir, env)? {
                    self.resume(cont)
                } else {
                    Ok(())
                }
            }
            Unchanged(e) if self.mode == Mode::Next => self.unchanged(e, env, cont),
            BoxAction(a, v) if self.mode == Mode::Next => {
                self.gen(a, env, cont)?;
                if self.stopped {
                    return Ok(());
                }
                self.unchanged(v, env, cont)
            }
            AngleAction(a, v) if self.mode == Mode::Next => {
                let c = Cont {
                    kind: ContKind::Changed(v, env),
                    next: cont,
                    cm: cov_cur(),
                };
                self.gen(a, env, Some(&c))
            }
            Cdot(a, b) if self.mode == Mode::Next => {
                // Port of Tool.getNextStates OPCODE_cdot: s -A-> t -B-> u. Both
                // sub-actions run with the pending conjuncts (`acts`); the
                // intermediate states count as generated.
                let spec: &'a Arc<Spec> = self.spec;
                let mut mids: Vec<Vec<Value>> = vec![];
                let extra = 0;
                {
                    // iss = new StateVec(0)
                    let lim = crate::value::vv_limit(0);
                    let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                        if let Some(u) = st.iter().cloned().collect::<Option<Vec<_>>>() {
                            crate::value::sv_check(mids.len(), lim)?;
                            mids.push(u);
                        }
                        Ok(true)
                    };
                    let mut g = Gen::new(&spec, Mode::Next, self.s0, &mut sink);
                    g.st = self.st.clone();
                    g.unassigned = self.unassigned;
                    g.gen(a, env, cont)?;
                    // Nested compositions report to a StateVec in Java, whose
                    // incrementStatesGenerated is a no-op: their counts are dropped.
                    let _ = g.extra_generated;
                }
                self.extra_generated += extra + mids.len() as u64;
                for t in &mids {
                    let mut g = Gen::new(&spec, Mode::Next, t, &mut *self.sink);
                    g.st = self.st.clone();
                    g.unassigned = self.unassigned;
                    g.gen(b, env, cont)?;
                    let stopped = g.stopped;
                    if stopped {
                        self.stopped = true;
                        break;
                    }
                }
                Ok(())
            }
            Closed(e, cenv) => {
                let (e, cenv) = (e.clone(), cenv.clone());
                self.gen(&e, &cenv, cont)
            }
            Lit(Value::Bool(true)) => self.resume(cont),
            Lit(Value::Bool(false)) => Ok(()),
            Builtin(b @ crate::builtins::Bi::UserEval(_), args) => {
                self.user_eval(ir, *b, args, env, cont)
            }
            // Tool.getNextStatesAppl/getInitStatesAppl: an operator TLC
            // implements in Java (OpValue) is applied to its evaluated
            // arguments; there is no evaluation of (no frame for) the
            // application itself.
            Builtin(b, _)
                if !keyword_op(*b)
                    && crate::eval::HOOKS.load(std::sync::atomic::Ordering::Relaxed)
                        == crate::eval::HOOK_DEBUG =>
            {
                let ctx = self.ctx();
                let v = if self.mode == Mode::Init {
                    crate::debug::with_init(|| crate::eval::eval_nohook(&ctx, ir, env))?
                } else {
                    crate::eval::eval_nohook(&ctx, ir, env)?
                };
                match v {
                    Value::Bool(true) => self.resume(cont),
                    Value::Bool(false) => Ok(()),
                    _ => {
                        if self.eval_b(ir, env)? {
                            self.resume(cont)
                        } else {
                            Ok(())
                        }
                    }
                }
            }
            _ => {
                if self.eval_b(ir, env)? {
                    self.resume(cont)
                } else {
                    Ok(())
                }
            }
        }
    }

    /// A constant definition used as an action: its (precomputed) value is
    /// used as a boolean.
    #[cold]
    #[inline(never)]
    fn gen_constant(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        if self.eval_b(ir, env)? {
            self.resume(cont)
        } else {
            Ok(())
        }
    }

    /// The reference of a cyclic redefinition (`CONSTANT F <- RF` in RF):
    /// Tool.getInitStates/getNextStates expand the recursive call of RF like
    /// any operator application, until Java's StackOverflowError.
    #[cold]
    #[inline(never)]
    fn gen_cyclic_redefinition(
        &mut self,
        call: &Option<IrRef>,
        env: &Env,
        cont: Option<&Cont>,
    ) -> VResult<()> {
        let (call, _g) = crate::eval::cyclic_redefinition_enter(call.as_ref())?;
        let call = call.clone();
        self.gen(&call, env, cont)
    }

    /// The error of applying `fv` in `ir` (`eval::select_err`).
    #[cold]
    #[inline(never)]
    fn select_err(&self, ir: &IrRef, fv: &Value, e: EvalError) -> EvalError {
        crate::eval::select_err(&self.ctx(), ir, fv, e)
    }

    /// A user `@Evaluation` applied as (part of) the initial predicate or
    /// the next-state relation (`getInitStatesAppl`/`getNextStatesAppl`
    /// with an `EvaluatingValue`): the override may bind variables of the
    /// state under construction (`s1.bind`, or `s0.bind` of the partial
    /// initial state); its value must be a boolean.
    #[inline(never)]
    fn user_eval(
        &mut self,
        ir: &IrRef,
        b: crate::builtins::Bi,
        args: &[IrRef],
        env: &Env,
        cont: Option<&Cont>,
    ) -> VResult<()> {
        match self.user_eval_value(ir, b, args, env)? {
            Value::Bool(true) => self.resume(cont),
            Value::Bool(false) => Ok(()),
            v => Err(self.user_not_bool(ir, &v)),
        }
    }

    /// `Assert.fail(EC.TLC_EXPECTED_EXPRESSION_IN_COMPUTING, {..., pred})`
    /// of `getInitStatesAppl`/`getNextStatesApplUsrDefOp` for an `OpValue`.
    fn user_not_bool(&self, ir: &IrRef, v: &Value) -> EvalError {
        EvalError::new(format!(
            "In computing {}, TLC expected a boolean expression,\nbut instead found {}.\n{}",
            if self.mode == Mode::Init {
                "initial states"
            } else {
                "next states"
            },
            ppr(v),
            crate::checker::location(self.spec, ir)
        ))
    }

    /// A conjunct evaluated as a boolean once all variables are assigned
    /// (`getInitStates`/`getNextStatesAllAssigned`): a user `@Evaluation`
    /// still receives the state (`ps` / `s1`) and may bind its variables.
    fn eval_b_item(&mut self, ir: &IrRef, env: &Env) -> VResult<bool> {
        if let IrKind::Builtin(b @ crate::builtins::Bi::UserEval(_), args) = &ir.kind {
            return match self.user_eval_value(ir, *b, args, env)? {
                Value::Bool(x) => Ok(x),
                v => Err(self.user_not_bool(ir, &v)),
            };
        }
        self.eval_b(ir, env)
    }

    fn user_eval_value(
        &mut self,
        ir: &IrRef,
        b: crate::builtins::Bi,
        args: &[IrRef],
        env: &Env,
    ) -> VResult<Value> {
        use crate::overrides::{eval_control, GenTarget};
        let init = self.mode == Mode::Init;
        let empty: [Value; 0] = [];
        let s0: &[Value] = if init { &empty } else { self.s0 };
        let ctx = Ctx {
            spec: self.spec,
            s0: if init {
                StateView::None
            } else {
                StateView::Full(s0)
            },
            s1: StateView::None,
            primed: init,
        };
        let control = if self.enabled_mode {
            eval_control::ENABLED
        } else if init {
            eval_control::INIT
        } else {
            eval_control::CLEAR
        };
        let target = GenTarget {
            st: &mut self.st,
            init,
            enabled: self.enabled_mode,
        };
        let run = || crate::overrides::eval_user(&ctx, ir, b, args, env, Some(target), control);
        let r = if init
            && crate::eval::HOOKS.load(std::sync::atomic::Ordering::Relaxed)
                == crate::eval::HOOK_DEBUG
        {
            crate::debug::with_init(run)
        } else {
            run()
        };
        self.unassigned = self.st.iter().filter(|v| v.is_none()).count();
        r
    }

    fn unchanged(&mut self, e: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        // Fast path: `UNCHANGED x` or `UNCHANGED <<x, y, ...>>` where every
        // element is a plain state variable (no heap allocations).
        let mut assigned_buf = [0usize; 32];
        let mut assigned_len = 0usize;
        match &e.kind {
            IrKind::Var(i) => {
                let i = *i;
                let r = match &self.st[i] {
                    None => {
                        self.borrow_unchanged(i);
                        let r = self.resume(cont);
                        self.release_unchanged(i);
                        r
                    }
                    Some(v) => {
                        if v.equals(&self.s0[i])? {
                            self.resume(cont)
                        } else {
                            let _ = crate::mp::print_warning(
                                crate::ec::TLC_UNCHANGED_VARIABLE_CHANGED,
                                &[
                                    self.spec.vars[i].to_string(),
                                    crate::checker::location(self.spec, e),
                                ],
                            );
                            Ok(())
                        }
                    }
                };
                return r;
            }
            IrKind::Tuple(items)
                if items.len() <= assigned_buf.len()
                    && items.iter().all(|it| matches!(it.kind, IrKind::Var(_))) =>
            {
                let mut res: VResult<bool> = Ok(true);
                for it in items {
                    let IrKind::Var(i) = it.kind else {
                        unreachable!()
                    };
                    match &self.st[i] {
                        None => {
                            self.borrow_unchanged(i);
                            assigned_buf[assigned_len] = i;
                            assigned_len += 1;
                        }
                        Some(v) => match v.equals(&self.s0[i]) {
                            Ok(true) => {}
                            Ok(false) => {
                                let _ = crate::mp::print_warning(
                                    crate::ec::TLC_UNCHANGED_VARIABLE_CHANGED,
                                    &[
                                        self.spec.vars[i].to_string(),
                                        crate::checker::location(self.spec, it),
                                    ],
                                );
                                res = Ok(false);
                                break;
                            }
                            Err(e) => {
                                res = Err(e);
                                break;
                            }
                        },
                    }
                }
                let r = match res {
                    Ok(true) => self.resume(cont),
                    Ok(false) => Ok(()),
                    Err(e) => Err(e),
                };
                for &a in &assigned_buf[..assigned_len] {
                    self.release_unchanged(a);
                }
                return r;
            }
            _ => {}
        }
        // General path: decompose nested tuples, zero-arity operator definitions,
        // substituted variables, etc.
        let mut vars = vec![];
        let mut other = vec![];
        let mut byname = vec![];
        self.collect_unchanged(e, env, &mut vars, &mut other, &mut byname)?;
        let mut assigned = vec![];
        let r = self.unchanged_vars(e, env, &vars, &other, &byname, cont, &mut assigned);
        for a in assigned {
            self.release_unchanged(a);
        }
        r
    }

    /// [`Self::unchanged`] once the variables are collected; the slots it fills are added
    /// to `assigned` (released by the caller on every outcome).
    #[allow(clippy::too_many_arguments)]
    fn unchanged_vars(
        &mut self,
        e: &IrRef,
        env: &Env,
        vars: &[usize],
        other: &[(IrRef, Env)],
        byname: &[(String, IrRef, Env)],
        cont: Option<&Cont>,
        assigned: &mut Vec<usize>,
    ) -> VResult<()> {
        for &i in vars {
            match &self.st[i] {
                None => {
                    self.borrow_unchanged(i);
                    assigned.push(i);
                }
                Some(v) => {
                    if !v.equals(&self.s0[i])? {
                        // Tool.processUnchangedImplVar
                        let vexpr = self
                            .unchanged_var_expr(e, env, i)
                            .unwrap_or_else(|| e.clone());
                        let _ = crate::mp::print_warning(
                            crate::ec::TLC_UNCHANGED_VARIABLE_CHANGED,
                            &[
                                self.spec.vars[i].to_string(),
                                crate::checker::location(self.spec, &vexpr),
                            ],
                        );
                        return Ok(());
                    }
                }
            }
        }
        for (x, xenv) in other {
            let u = Ir::new(IrKind::Unchanged(x.clone()), x.span, x.module);
            let _g = crate::eval::PrimedControl::set(self.enabled_mode);
            if !self.eval_b(&u, xenv)? {
                return Ok(());
            }
        }
        self.unchanged_byname(byname, cont)
    }

    /// The expression naming variable `i` in `UNCHANGED e` (for the warning that it changed),
    /// found by decomposing `e` again as [`Self::collect_unchanged`] does.
    fn unchanged_var_expr(&self, e: &IrRef, env: &Env, i: usize) -> Option<IrRef> {
        match &e.kind {
            IrKind::Var(j) if *j == i => Some(e.clone()),
            IrKind::SubstRef(_, inner) => self.unchanged_var_expr(inner, env, i),
            IrKind::Tuple(items) => items
                .iter()
                .find_map(|it| self.unchanged_var_expr(it, env, i)),
            IrKind::Call(id, args) if args.is_empty() => {
                let b = self.spec.ops[*id].body.as_ref()?;
                self.unchanged_var_expr(b, &Env::empty(), i)
            }
            IrKind::Local(k) => match env.resolved(*k) {
                SlotRef::Thunk(t) => self.unchanged_var_expr(&t.ir.clone(), &t.env.clone(), i),
                _ => None,
            },
            _ => None,
        }
    }

    /// Tool.enabledUnchanged for a substituted instance variable whose
    /// substitution lies outside the ENABLED (the branched context cuts it
    /// off, so getVar yields the variable): `v0` is its value in the current
    /// state; it is bound by name in the successor (TLCStateFun) unless
    /// already bound there.
    fn unchanged_byname(
        &mut self,
        items: &[(String, IrRef, Env)],
        cont: Option<&Cont>,
    ) -> VResult<()> {
        let Some(((name, inner, env), rest)) = items.split_first() else {
            return self.resume(cont);
        };
        let ctx = Ctx::new(self.spec, StateView::Full(self.s0), StateView::None);
        let v0 = eval(&ctx, inner, env)?;
        let cur = crate::eval::enabled_binding(name)
            .or_else(|| self.spec.var_index(name).and_then(|i| self.st[i].clone()));
        match cur {
            None => {
                // TLCStateFun binds by name: a state variable of that name is
                // bound too.
                let var = self.spec.var_index(name).filter(|&i| self.st[i].is_none());
                if let Some(i) = var {
                    self.st[i] = Some(v0.clone());
                    self.unassigned -= 1;
                }
                crate::eval::push_enabled_binding(name, v0);
                let r = self.unchanged_byname(rest, cont);
                crate::eval::pop_enabled_binding();
                if let Some(i) = var {
                    self.st[i] = None;
                    self.unassigned += 1;
                }
                r
            }
            Some(v1) if v1.equals(&v0)? => self.unchanged_byname(rest, cont),
            Some(_) => {
                let _ = crate::mp::print_warning(
                    crate::ec::TLC_UNCHANGED_VARIABLE_CHANGED,
                    &[name.clone(), crate::checker::location(self.spec, inner)],
                );
                Ok(())
            }
        }
    }

    fn collect_unchanged(
        &self,
        e: &IrRef,
        env: &Env,
        vars: &mut Vec<usize>,
        other: &mut Vec<(IrRef, Env)>,
        byname: &mut Vec<(String, IrRef, Env)>,
    ) -> VResult<()> {
        match &e.kind {
            // Only the index: cloning the IR node per evaluation would update the reference
            // count of a node shared by all workers. (Its location is found again for the
            // rare warning, by `unchanged_var_expr`.)
            IrKind::Var(i) => vars.push(*i),
            // A substituted variable (its substitution is a state-level
            // expression; constants are substituted by constant expressions).
            IrKind::SubstRef(name, inner)
                if self.enabled_mode && !self.no_byname && inner.uses_state() =>
            {
                byname.push((name.clone(), inner.clone(), env.clone()))
            }
            IrKind::SubstRef(_, inner) => {
                self.collect_unchanged(inner, env, vars, other, byname)?
            }
            IrKind::Tuple(items) => {
                for it in items {
                    self.collect_unchanged(it, env, vars, other, byname)?;
                }
            }
            IrKind::Call(id, args) if args.is_empty() => {
                if let Some(b) = &self.spec.ops[*id].body {
                    self.collect_unchanged(b, &Env::empty(), vars, other, byname)?;
                }
            }
            IrKind::Local(k) => match env.resolved(*k) {
                SlotRef::Thunk(t) => {
                    self.collect_unchanged(&t.ir.clone(), &t.env.clone(), vars, other, byname)?
                }
                _ => other.push((e.clone(), env.clone())),
            },
            _ => other.push((e.clone(), env.clone())),
        }
        Ok(())
    }
}

// ------------------------------------------------------------ coverage

impl<'a, 's> Gen<'a, 's> {
    /// `Tool.getInitStates*` / `getNextStates*` with coverage: the current
    /// cost model is the wrapper of the expression being processed
    /// (`cm = cm.get(pred)`).
    fn gen_cov(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        use crate::coverage as cov;
        let saved = cov::cur();
        if saved != cov::NONE && cov::is_appl(ir) {
            cov::set_cur(cov::get(saved, ir));
        }
        let r = self.gen_cov_inner(ir, env, cont);
        cov::set_cur(saved);
        r
    }

    fn gen_cov_inner(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        use crate::coverage as cov;
        use IrKind::*;
        if self.stopped {
            return Ok(());
        }
        match &ir.kind {
            // A LazyValue is processed in its own cost model.
            Local(k) if !self.enabled_mode => match env.resolved(*k) {
                SlotRef::Thunk(t) => {
                    let (tir, tenv, tcm) = (t.ir.clone(), t.env.clone(), t.cm);
                    cov::with_cur(tcm, || self.gen(&tir, &tenv, cont))
                }
                SlotRef::Let(defs, j, c) if defs[j].fcn.is_none() && defs[j].arity == 0 => {
                    let n = defs.len();
                    let e = env.drop_n(*k - (n - 1 - j));
                    let body = defs[j].body.clone();
                    let lcm = cov::lazy_cm(c.cm, &body);
                    cov::with_cur(lcm, || self.gen(&body, &e, cont))
                }
                _ => self.gen_nocov(ir, env, cont),
            },
            Unchanged(e) if self.mode == Mode::Next && !self.enabled_mode => {
                self.unchanged_cov(e, env, cont)
            }
            Unchanged(e) if self.mode == Mode::Next => {
                // Tool.enabledUnchanged evaluates each variable (in its cost
                // model) until one is bound to a different value.
                let mut items = vec![];
                self.collect_unchanged_cov(e, env, cov::cur(), &mut items, 0);
                for (var, _, _, cm) in &items {
                    if let Some(i) = var {
                        cov::inc(*cm);
                        if let Some(v) = &self.st[*i] {
                            if !v.equals(&self.s0[*i])? {
                                break;
                            }
                        }
                    }
                }
                self.gen_nocov(ir, env, cont)
            }
            Builtin(b @ crate::builtins::Bi::UserEval(_), args) => {
                self.user_eval(ir, *b, args, env, cont)
            }
            // A standard-module operator (MethodValue) or a constant
            // definition: OpValue.eval / the value, the node is not counted.
            Builtin(b, _) if !keyword_op(*b) && !self.enabled_mode => {
                let v = {
                    let ctx = self.ctx();
                    crate::eval::eval_uncounted(&ctx, ir, env)?
                };
                match v {
                    Value::Bool(true) => self.resume(cont),
                    Value::Bool(false) => Ok(()),
                    _ => self.gen_nocov(ir, env, cont),
                }
            }
            Call(id, _) if self.spec.ops[*id].constant && !self.enabled_mode => {
                let v = {
                    let ctx = self.ctx();
                    crate::eval::eval_uncounted(&ctx, ir, env)?
                };
                match v {
                    Value::Bool(true) => self.resume(cont),
                    Value::Bool(false) => Ok(()),
                    _ => self.gen_nocov(ir, env, cont),
                }
            }
            // OPCODE_fa: a FcnLambdaValue's body is processed in its cost model.
            FunApp(f, a) if !self.enabled_mode => {
                let fv = self.eval_v(f, env)?;
                if matches!(fv, Value::FcnLambda(_)) {
                    let arg = self.eval_v(a, env)?;
                    if let Some((body, env2)) = crate::eval::lambda_body_env(&fv, &arg)? {
                        let lcm = crate::eval::lambda_cm(&fv);
                        return cov::with_cur(lcm, || self.gen(&body, &env2, cont));
                    }
                }
                let arg = self.eval_v(a, env)?;
                let v = fv
                    .apply(&arg)
                    .or_else(|e| Err(self.select_err(ir, &fv, e)))?;
                match v {
                    Value::Bool(true) => self.resume(cont),
                    Value::Bool(false) => Ok(()),
                    _ => self.gen_nocov(ir, env, cont),
                }
            }
            BoxAction(a, v) if self.mode == Mode::Next && !self.enabled_mode => {
                self.gen(a, env, cont)?;
                if self.stopped {
                    return Ok(());
                }
                self.unchanged_cov(v, env, cont)
            }
            Case(arms, other) => {
                let cm = cov::cur();
                let next = self.mode == Mode::Next;
                for (c, r) in arms {
                    let p = if next {
                        cov::get_tagged(cm, c, cov::TAG_PAIR)
                    } else {
                        cm
                    };
                    if cov::with_cur(p, || self.eval_b(c, env))? {
                        return cov::with_cur(p, || self.gen(r, env, cont));
                    }
                }
                match other {
                    Some(o) => {
                        let p = if next {
                            cov::get_tagged(cm, o, cov::TAG_PAIR)
                        } else {
                            cm
                        };
                        cov::with_cur(p, || self.gen(o, env, cont))
                    }
                    None => Err(EvalError::new(
                        "Attempted to evaluate a CASE with no conditions true.",
                    )),
                }
            }
            Exists(bounds, body)
                if bounds.len() == 1 && matches!(bounds[0], crate::ir::BoundIr::Names(1, _)) =>
            {
                let (set, elems) = {
                    let ctx = self.ctx();
                    let set = eval(&ctx, bounds[0].set(), env)?;
                    let elems = crate::eval::bound_set_elems(&ctx, &bounds[0], &set)?;
                    cov::elements_created(&set, &elems);
                    (set, elems)
                };
                let mut n = 0u64;
                for e in elems.iter() {
                    n += 1;
                    let env2 = env.push(e.clone());
                    self.gen(body, &env2, cont)?;
                    if self.stopped {
                        break;
                    }
                }
                // OPCODE_be: a ContextEnumerator.
                crate::covcost::context(std::slice::from_ref(&set), n);
                Ok(())
            }
            In(lhs, rhs) if !self.enabled_mode => {
                if let Some(i) = self.target(lhs, env) {
                    if self.st[i].is_none() {
                        let s = self.eval_v(rhs, env)?;
                        if !s.is_set() {
                            return self.gen_nocov(ir, env, cont);
                        }
                        let elems = s.elements()?;
                        cov::elements_created(&s, &elems);
                        let mut n = 0u64;
                        for v in elems.iter() {
                            n += 1;
                            self.assign(i, v.clone(), cont)?;
                            if self.stopped {
                                break;
                            }
                        }
                        // OPCODE_in: rval.elements() (to the end unless stopped).
                        crate::covcost::direct(&s, false, n + !self.stopped as u64);
                        return Ok(());
                    }
                }
                self.gen_nocov(ir, env, cont)
            }
            _ => self.gen_nocov(ir, env, cont),
        }
    }

    /// `Tool.processUnchanged`: each variable of the (possibly nested) tuple
    /// is processed with the cost model of its own expression, and counted if
    /// the remainder of the action generates a state.
    fn unchanged_cov(&mut self, e: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        use crate::coverage as cov;
        let mut items: Vec<(Option<usize>, IrRef, Env, u32)> = vec![];
        self.collect_unchanged_cov(e, env, cov::cur(), &mut items, 0);
        let mut assigned = vec![];
        let mut ok = true;
        for (var, x, xenv, cm) in &items {
            match var {
                Some(i) => match &self.st[*i] {
                    None => {
                        self.borrow_unchanged(*i);
                        assigned.push(*i);
                    }
                    Some(v) => {
                        if !v.equals(&self.s0[*i])? {
                            let _ = crate::mp::print_warning(
                                crate::ec::TLC_UNCHANGED_VARIABLE_CHANGED,
                                &[
                                    self.spec.vars[*i].to_string(),
                                    crate::checker::location(self.spec, x),
                                ],
                            );
                            ok = false;
                            break;
                        }
                    }
                },
                None => {
                    // verifyUnchanged
                    let ctx = self.ctx();
                    let before = cov::with_cur(*cm, || eval(&ctx, x, xenv))?;
                    let c2 = Ctx {
                        spec: ctx.spec,
                        s0: ctx.s1,
                        s1: StateView::None,
                        primed: true,
                    };
                    let after = {
                        let _g = crate::eval::PrimedControl::set(self.enabled_mode);
                        cov::with_cur(*cm, || eval(&c2, x, xenv))?
                    };
                    if !before.equals(&after)? {
                        ok = false;
                        break;
                    }
                }
            }
        }
        let before = self.emitted;
        // Each variable's cost model counts (below); the UNCHANGED itself not.
        let last = items.last().map(|x| x.3).unwrap_or(cov::cur());
        let r = if ok {
            self.resume_cov0(cont, last)
        } else {
            Ok(())
        };
        if ok && self.emitted > before {
            for (_, _, _, cm) in &items {
                cov::inc(*cm);
            }
        }
        for a in assigned {
            self.release_unchanged(a);
        }
        r
    }

    fn collect_unchanged_cov(
        &self,
        e: &IrRef,
        env: &Env,
        parent: u32,
        out: &mut Vec<(Option<usize>, IrRef, Env, u32)>,
        depth: usize,
    ) {
        use crate::coverage as cov;
        let cm = if cov::is_appl(e) {
            cov::get(parent, e)
        } else {
            parent
        };
        if depth > 64 {
            out.push((None, e.clone(), env.clone(), cm));
            return;
        }
        match &e.kind {
            IrKind::Var(i) => out.push((Some(*i), e.clone(), env.clone(), cm)),
            IrKind::SubstRef(_, inner) => {
                self.collect_unchanged_cov(inner, env, cm, out, depth + 1)
            }
            IrKind::Tuple(items) => {
                for it in items {
                    self.collect_unchanged_cov(it, env, cm, out, depth + 1);
                }
            }
            IrKind::Call(id, args) if args.is_empty() && self.spec.ops[*id].body.is_some() => {
                let b = self.spec.ops[*id].body.clone().unwrap();
                self.collect_unchanged_cov(&b, &Env::empty(), cm, out, depth + 1);
            }
            IrKind::Local(k) => match env.resolved(*k) {
                SlotRef::Thunk(t) => {
                    let (tir, tenv) = (t.ir.clone(), t.env.clone());
                    self.collect_unchanged_cov(&tir, &tenv, cm, out, depth + 1)
                }
                _ => out.push((None, e.clone(), env.clone(), cm)),
            },
            _ => out.push((None, e.clone(), env.clone(), cm)),
        }
    }

    /// `getInitStates(acts, ...)` / `getNextStates(action, acts, ...)` with
    /// coverage.
    fn resume_cov(&mut self, cont: Option<&Cont>) -> VResult<()> {
        use crate::coverage as cov;
        if self.stopped {
            return Ok(());
        }
        let cm = cov::cur();
        if self.mode == Mode::Next && !self.enabled_mode {
            // TLC counts the expression iff the remainder generated a state
            // (Tool.getNextStates; Tool.enabled does not count).
            let before = self.emitted;
            let r = self.resume_cov0(cont, cm);
            if self.emitted > before {
                cov::inc(cm);
            }
            return r;
        }
        self.resume_cov0(cont, cm)
    }

    fn resume_cov0(&mut self, cont: Option<&Cont>, cm: u32) -> VResult<()> {
        use crate::coverage as cov;
        let init = self.mode == Mode::Init;
        match cont {
            None => {
                if init {
                    cov::inc(cm);
                    cov::inc(cov::root(cm));
                }
                self.emitted += 1;
                if !self.emit()? {
                    self.stopped = true;
                }
                Ok(())
            }
            Some(c)
                if self.st.iter().all(|v| v.is_some())
                    && (init || crate::mp::is_warn())
                    && !self.enabled_mode =>
            {
                let saved = self.no_byname;
                let mut cur = Some(c);
                while let Some(node) = cur {
                    let ok = cov::with_cur(node.cm, || -> VResult<bool> {
                        Ok(match &node.kind {
                            ContKind::Flag(old) => {
                                self.no_byname = *old;
                                true
                            }
                            ContKind::Items(items, env) => {
                                let mut all = true;
                                for it in items.iter() {
                                    if !self.eval_b_item(it, env)? {
                                        self.unsatisfied(it);
                                        all = false;
                                        break;
                                    }
                                }
                                all
                            }
                            ContKind::Forall(body, envs) => {
                                let mut all = true;
                                for e in envs.iter() {
                                    if !self.eval_b_item(body, e)? {
                                        self.unsatisfied(body);
                                        all = false;
                                        break;
                                    }
                                }
                                all
                            }
                            ContKind::Changed(v, env) => {
                                let ctx = self.ctx();
                                let c2 = Ctx {
                                    spec: ctx.spec,
                                    s0: ctx.s1,
                                    s1: StateView::None,
                                    primed: true,
                                };
                                let before = eval(&ctx, v, env)?;
                                let after = {
                                    let _g = crate::eval::PrimedControl::set(self.enabled_mode);
                                    eval(&c2, v, env)?
                                };
                                !before.equals(&after)?
                            }
                        })
                    })?;
                    if !ok {
                        self.no_byname = saved;
                        if init {
                            // Increase "states found".
                            cov::inc_secondary(cov::root(cm), 1);
                        }
                        return Ok(());
                    }
                    cur = node.next;
                }
                self.no_byname = saved;
                if init {
                    cov::inc(cm);
                    cov::inc(cov::root(cm));
                }
                self.emitted += 1;
                if !self.emit()? {
                    self.stopped = true;
                }
                Ok(())
            }
            Some(c) => {
                let ccm = c.cm;
                cov::with_cur(ccm, || match &c.kind {
                    ContKind::Flag(old) => {
                        let inner = self.no_byname;
                        self.no_byname = *old;
                        let r = self.resume(c.next);
                        self.no_byname = inner;
                        r
                    }
                    ContKind::Items(items, env) => self.items(items, env, c.next),
                    ContKind::Forall(body, envs) => self.forall(body, envs, c.next),
                    ContKind::Changed(v, env) => {
                        let ctx = self.ctx();
                        let c2 = Ctx {
                            spec: ctx.spec,
                            s0: ctx.s1,
                            s1: StateView::None,
                            primed: true,
                        };
                        let before = eval(&ctx, v, env)?;
                        let after = {
                            let _g = crate::eval::PrimedControl::set(self.enabled_mode);
                            eval(&c2, v, env)?
                        };
                        if !before.equals(&after)? {
                            self.resume(c.next)
                        } else {
                            Ok(())
                        }
                    }
                })
            }
        }
    }
}

/// TLA+ keyword operators (a non-zero `BuiltInOPs` opcode).
fn keyword_op(b: crate::builtins::Bi) -> bool {
    use crate::builtins::Bi::*;
    matches!(
        b,
        Boolean | StringSet | Subset | Union | Domain | Cup | Cap | SetMinus | Subseteq
    )
}

/// Generate the initial states of the initial predicates `preds` (TLC's
/// `getInitStates(IStateFunctor)`: one action, and cost model, per
/// predicate).
pub fn init_states_cov(
    spec: &Arc<Spec>,
    preds: &[(IrRef, Env, u32)],
    sink: &mut Sink,
) -> VResult<()> {
    let empty: Vec<Value> = vec![];
    let mut g = Gen::new(spec, Mode::Init, &empty, sink);
    if preds.is_empty() {
        return Ok(());
    }
    let irs: Vec<IrRef> = preds.iter().map(|p| p.0.clone()).collect();
    fn chain(
        g: &mut Gen,
        irs: &[IrRef],
        preds: &[(IrRef, Env, u32)],
        k: usize,
        next: Option<&Cont>,
    ) -> VResult<()> {
        if k == 0 {
            return crate::coverage::with_cur(preds[0].2, || g.gen(&irs[0], &preds[0].1, next));
        }
        let c = Cont {
            kind: ContKind::Items(std::slice::from_ref(&irs[k]), &preds[k].1),
            next,
            cm: preds[k].2,
        };
        chain(g, irs, preds, k - 1, Some(&c))
    }
    chain(&mut g, &irs, preds, preds.len() - 1, None)
}

/// Generate all initial states.
pub fn init_states(spec: &Arc<Spec>, init: &IrRef, sink: &mut Sink) -> VResult<()> {
    let empty: Vec<Value> = vec![];
    let mut g = Gen::new(spec, Mode::Init, &empty, sink);
    g.gen(init, &Env::empty(), None)
}

/// Generate all successor states of `s0` under `action`.
pub fn next_states(
    spec: &Arc<Spec>,
    action: &IrRef,
    env: &Env,
    s0: &[Value],
    sink: &mut Sink,
) -> VResult<()> {
    next_states_counted(spec, action, env, s0, sink, &mut 0)
}

/// Like [`next_states`], adding to `extra` the number of additional states
/// that TLC counts as generated (intermediate states of action composition).
/// Like Java's `nss.incrementStatesGenerated`, the count is kept even if
/// enumeration stops early or fails.
pub fn next_states_counted(
    spec: &Arc<Spec>,
    action: &IrRef,
    env: &Env,
    s0: &[Value],
    sink: &mut Sink,
    extra: &mut u64,
) -> VResult<()> {
    let mut g = Gen::new(spec, Mode::Next, s0, sink);
    let r = g.gen(action, env, None);
    *extra += g.extra_generated;
    r
}

/// Successor enumeration with Tool.enabled semantics (used for subscripted
/// ENABLED `<<A>>_v` in liveness).
pub fn next_states_enabled(
    spec: &Arc<Spec>,
    action: &IrRef,
    env: &Env,
    s0: &[Value],
    sink: &mut Sink,
) -> VResult<()> {
    crate::debug::without(|| next_states_enabled0(spec, action, env, s0, sink))
}

fn next_states_enabled0(
    spec: &Arc<Spec>,
    action: &IrRef,
    env: &Env,
    s0: &[Value],
    sink: &mut Sink,
) -> VResult<()> {
    let mut g = Gen::new(spec, Mode::Next, s0, sink);
    g.enabled_mode = true;
    crate::coverage::with_cur(crate::coverage::NONE, || g.gen(action, env, None))
}

/// ENABLED: does `action` have any successor from `s0`?
pub fn enabled(spec: &Arc<Spec>, action: &IrRef, env: &Env, s0: &[Value]) -> VResult<bool> {
    crate::debug::without(|| enabled0(spec, action, env, s0))
}

fn enabled0(spec: &Arc<Spec>, action: &IrRef, env: &Env, s0: &[Value]) -> VResult<bool> {
    let mut found = false;
    let mut sink = |_: &[Option<Value>]| -> VResult<bool> {
        found = true;
        Ok(false)
    };
    let mut g = Gen::new(spec, Mode::Next, s0, &mut sink);
    g.enabled_mode = true;
    let r = g.gen(action, env, None);
    drop(g);
    r?;
    Ok(found)
}

/// `stack::check` for the rare recursive operators, out of line.
#[cold]
#[inline(never)]
fn stack_check() -> VResult<()> {
    crate::stack::check()
}

/// Leave the call-stack frame of an expression (and of the `SubstInNode`
/// around it, see `callstack::inst_frame`).
#[cold]
fn cs_leave(r: &VResult<()>, subst: bool) {
    for _ in 0..1 + subst as usize {
        match r {
            Ok(_) => crate::eval::callstack::pop(),
            Err(e) => crate::eval::callstack::on_error(e),
        }
    }
}

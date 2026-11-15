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
        }
    }

    fn eval_v(&self, ir: &IrRef, env: &Env) -> VResult<Value> {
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

    fn eval_b(&self, ir: &IrRef, env: &Env) -> VResult<bool> {
        match self.eval_v(ir, env)? {
            Value::Bool(b) => Ok(b),
            v => Err(EvalError::new(match self.mode {
                Mode::Init => format!(
                    "In evaluation, the initial-state predicate evaluated to the non-boolean value:\n{}",
                    ppr(&v)
                ),
                Mode::Next => format!(
                    "In computing next states, TLC expected a boolean expression,\nbut instead found {}.",
                    ppr(&v)
                ),
            })),
        }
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
                Slot::Thunk(t) => self.unprimed_var(&t.ir, &t.env),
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
            (IrKind::SubstPrime(_, inner), _) => self.target(inner, env),
            // Tool.getPrimedVar looks through zero-arity definitions.
            (IrKind::Call(id, args), _) if args.is_empty() => {
                let b = self.spec.ops[*id].body.as_ref()?;
                self.target(b, &Env::empty())
            }
            (IrKind::Local(k), _) => match env.resolved(*k) {
                Slot::Thunk(t) => self.target(&t.ir, &t.env),
                // A zero-arity LET definition: look through to its body.
                Slot::Let(defs, j, _) if defs[*j].arity == 0 && defs[*j].fcn.is_none() => {
                    let n = defs.len();
                    let def_env = env.drop_n(*k - (n - 1 - j));
                    let body = defs[*j].body.clone();
                    self.target(&body, &def_env)
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn resume(&mut self, cont: Option<&Cont>) -> VResult<()> {
        if self.stopped {
            return Ok(());
        }
        match cont {
            None => {
                if !(self.sink)(&self.st)? {
                    self.stopped = true;
                }
                Ok(())
            }
            Some(c)
                if self.st.iter().all(|v| v.is_some())
                    && (self.mode == Mode::Init || crate::mp::is_warn()) =>
            {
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
                                if !self.eval_b(it, env)? {
                                    all = false;
                                    break;
                                }
                            }
                            all
                        }
                        ContKind::Forall(body, envs) => {
                            let mut all = true;
                            for e in envs.iter() {
                                if !self.eval_b(body, e)? {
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
                if !(self.sink)(&self.st)? {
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
        };
        self.gen(body, &envs[0], Some(&c))
    }

    fn assign(&mut self, i: usize, v: Value, cont: Option<&Cont>) -> VResult<()> {
        // Java keeps the value as computed; a set TLC cannot normalize only
        // fails later, when the state is fingerprinted (outside evaluation).
        let v = match state_value(v.clone()) {
            Ok(n) => n,
            Err(_) => v,
        };
        self.st[i] = Some(v);
        let r = self.resume(cont);
        self.st[i] = None;
        r
    }

    pub fn gen(&mut self, ir: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        if crate::eval::callstack::enabled() {
            crate::eval::callstack::push(ir);
            let r = self.gen_inner(ir, env, cont);
            if r.is_ok() {
                crate::eval::callstack::pop();
            } else {
                crate::eval::callstack::freeze();
            }
            return r;
        }
        self.gen_inner(ir, env, cont)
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
            // Common case `\E x \in S`: iterate the elements directly.
            Exists(bounds, body)
                if bounds.len() == 1 && matches!(bounds[0], crate::ir::BoundIr::Names(1, _)) =>
            {
                let elems = {
                    let ctx = self.ctx();
                    crate::eval::bound_elems(&ctx, &bounds[0], env)?
                };
                for e in elems.iter() {
                    let env2 = env.push(e.clone());
                    self.gen(body, &env2, cont)?;
                    if self.stopped {
                        break;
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
                self.gen(body, &e2, cont)
            }
            Call(id, args) => {
                let spec = self.spec.clone();
                let op = &spec.ops[*id];
                // Like Tool.getNextStatesApplImpl: a user-defined operator is
                // always expanded (its disjunctions branch) unless TLC has
                // precomputed it as a constant definition, whose value is then
                // used as a boolean.
                if op.constant {
                    return if self.eval_b(ir, env)? {
                        self.resume(cont)
                    } else {
                        Ok(())
                    };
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
            CallLocal(k, args) => {
                if let Slot::Let(defs, j, _) = env.resolved(*k) {
                    let n = defs.len();
                    let def_env = env.drop_n(*k - (n - 1 - j));
                    let e = {
                        let ctx = self.ctx();
                        crate::eval::bind_args_onto(&ctx, args, env, &def_env, false)?
                    };
                    let body = defs[*j].body.clone();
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
                if let Slot::Thunk(t) = env.resolved(*k) {
                    let (tir, tenv) = (t.ir.clone(), t.env.clone());
                    if self.enabled_mode && !self.no_byname {
                        // Tool.enabled on a LazyValue: its context resolves
                        // substituted variables (getPrimedVar -> the real var).
                        self.no_byname = true;
                        let c = Cont {
                            kind: ContKind::Flag(false),
                            next: cont,
                        };
                        let r = self.gen(&tir, &tenv, Some(&c));
                        self.no_byname = false;
                        return r;
                    }
                    return self.gen(&tir, &tenv, cont);
                }
                // Zero-arity LET definition used as an action.
                if let Slot::Let(defs, j, _) = env.resolved(*k) {
                    if defs[*j].fcn.is_none() {
                        let n = defs.len();
                        let e = env.drop_n(*k - (n - 1 - j));
                        let body = defs[*j].body.clone();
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
                let SubstPrime(name, _) = &lhs.kind else {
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
                let subsets = Value::Lazy(Arc::new(LazySet::Subset(rset)));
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
                        if !s.is_set() {
                            return Err(EvalError::new(format!(
                                "In computing {} states, the right side of \\IN is not a set:\n{}",
                                if self.mode == Mode::Init {
                                    "initial"
                                } else {
                                    "next"
                                },
                                ppr(&s)
                            )));
                        }
                        // TLC iterates the set in its enumeration order (Value.elements()).
                        let elems = s.elements()?;
                        for v in elems.iter() {
                            self.assign(i, v.clone(), cont)?;
                            if self.stopped {
                                break;
                            }
                        }
                        return Ok(());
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
                };
                self.gen(a, env, Some(&c))
            }
            Cdot(a, b) if self.mode == Mode::Next => {
                // Port of Tool.getNextStates OPCODE_cdot: s -A-> t -B-> u. Both
                // sub-actions run with the pending conjuncts (`acts`); the
                // intermediate states count as generated.
                let spec = self.spec.clone();
                let mut mids: Vec<Vec<Value>> = vec![];
                let extra = 0;
                {
                    let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                        if let Some(u) = st.iter().cloned().collect::<Option<Vec<_>>>() {
                            mids.push(u);
                        }
                        Ok(true)
                    };
                    let mut g = Gen::new(&spec, Mode::Next, self.s0, &mut sink);
                    g.st = self.st.clone();
                    g.gen(a, env, cont)?;
                    // Nested compositions report to a StateVec in Java, whose
                    // incrementStatesGenerated is a no-op: their counts are dropped.
                    let _ = g.extra_generated;
                }
                self.extra_generated += extra + mids.len() as u64;
                for t in &mids {
                    let mut g = Gen::new(&spec, Mode::Next, t, &mut *self.sink);
                    g.st = self.st.clone();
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
            _ => {
                if self.eval_b(ir, env)? {
                    self.resume(cont)
                } else {
                    Ok(())
                }
            }
        }
    }

    fn unchanged(&mut self, e: &IrRef, env: &Env, cont: Option<&Cont>) -> VResult<()> {
        // Decompose tuples and zero-arity operator definitions into variables.
        let mut vars = vec![];
        let mut other = vec![];
        let mut byname = vec![];
        self.collect_unchanged(e, env, &mut vars, &mut other, &mut byname)?;
        let mut assigned = vec![];
        for (i, vexpr) in vars {
            match &self.st[i] {
                None => {
                    self.st[i] = Some(self.s0[i].clone());
                    assigned.push(i);
                }
                Some(v) => {
                    if !v.equals(&self.s0[i])? {
                        // Tool.processUnchangedImplVar
                        let _ = crate::mp::print_warning(
                            crate::ec::TLC_UNCHANGED_VARIABLE_CHANGED,
                            &[
                                self.spec.vars[i].to_string(),
                                crate::checker::location(self.spec, &vexpr),
                            ],
                        );
                        for a in assigned {
                            self.st[a] = None;
                        }
                        return Ok(());
                    }
                }
            }
        }
        let mut ok = true;
        for (x, xenv) in other {
            let u = Ir::new(IrKind::Unchanged(x.clone()), x.span, x.module);
            let _g = crate::eval::PrimedControl::set(self.enabled_mode);
            if !self.eval_b(&u, &xenv)? {
                ok = false;
                break;
            }
        }
        let r = if ok {
            self.unchanged_byname(&byname, cont)
        } else {
            Ok(())
        };
        for a in assigned {
            self.st[a] = None;
        }
        r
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
                }
                crate::eval::push_enabled_binding(name, v0);
                let r = self.unchanged_byname(rest, cont);
                crate::eval::pop_enabled_binding();
                if let Some(i) = var {
                    self.st[i] = None;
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
        vars: &mut Vec<(usize, IrRef)>,
        other: &mut Vec<(IrRef, Env)>,
        byname: &mut Vec<(String, IrRef, Env)>,
    ) -> VResult<()> {
        match &e.kind {
            IrKind::Var(i) => vars.push((*i, e.clone())),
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
                Slot::Thunk(t) => {
                    self.collect_unchanged(&t.ir.clone(), &t.env.clone(), vars, other, byname)?
                }
                _ => other.push((e.clone(), env.clone())),
            },
            _ => other.push((e.clone(), env.clone())),
        }
        Ok(())
    }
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
    let mut g = Gen::new(spec, Mode::Next, s0, sink);
    g.enabled_mode = true;
    g.gen(action, env, None)
}

/// ENABLED: does `action` have any successor from `s0`?
pub fn enabled(spec: &Arc<Spec>, action: &IrRef, env: &Env, s0: &[Value]) -> VResult<bool> {
    let mut found = false;
    let mut sink = |_: &[Option<Value>]| -> VResult<bool> {
        found = true;
        Ok(false)
    };
    let mut g = Gen::new(spec, Mode::Next, s0, &mut sink);
    g.enabled_mode = true;
    g.gen(action, env, None)?;
    Ok(found)
}

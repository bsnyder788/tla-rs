//! Liveness expressions (port of `tlc2.tool.liveness.LiveExprNode` and its
//! subclasses `LNBool`, `LNState{AST,Enabled}`, `LNAction`, `LNNeg`, `LNConj`,
//! `LNDisj`, `LNAll`, `LNEven`, `LNNext`).

use crate::compile::Spec;
use crate::ec;
use crate::eval::{eval, Ctx, Env, Slot, StateView, Thunk};
use crate::ir::IrRef;
use crate::value::{EvalError, VResult, Value};
use crate::varc::VArc;
use std::sync::atomic::{AtomicI32, Ordering};
use std::sync::{Arc, OnceLock};

pub type P = Arc<LE>;

/// A state predicate atom (`LNStateAST` / `LNStateEnabled`).
pub struct StateAtom {
    pub kind: StateKind,
    pub tag: AtomicI32,
}

pub enum StateKind {
    Ast {
        ir: IrRef,
        env: Env,
    },
    /// `ENABLED <<A>>_e` (or `ENABLED A` if no subscript).
    Enabled {
        ir: IrRef,
        env: Env,
        sub: Option<IrRef>,
        is_box: bool,
    },
}

/// An action predicate atom (`LNAction`).
pub struct ActionAtom {
    pub ir: IrRef,
    pub env: Env,
    /// `env` has lazily evaluated (caching) slots: each evaluation in a
    /// different state needs its own copy (`fresh_env`).
    pub lazy: bool,
    pub sub: Option<IrRef>,
    pub is_box: bool,
    pub tag: AtomicI32,
}

pub enum LE {
    Bool(bool),
    State(Arc<StateAtom>),
    Action(Arc<ActionAtom>),
    Neg(P),
    Conj(Vec<P>),
    Disj(Vec<P>),
    All(P),
    Even(P),
    Next(P),
}

pub fn mk(e: LE) -> P {
    Arc::new(e)
}
pub fn neg(e: P) -> P {
    mk(LE::Neg(e))
}
pub fn all(e: P) -> P {
    mk(LE::All(e))
}
pub fn even(e: P) -> P {
    mk(LE::Even(e))
}
pub fn next(e: P) -> P {
    mk(LE::Next(e))
}
pub fn conj2(a: P, b: P) -> P {
    mk(LE::Conj(vec![a, b]))
}
pub fn disj2(a: P, b: P) -> P {
    mk(LE::Disj(vec![a, b]))
}
pub fn tt(b: bool) -> P {
    mk(LE::Bool(b))
}

/// `LNConj.addConj`: flattens nested conjunctions.
pub fn add_conj(v: &mut Vec<P>, e: &P) {
    if let LE::Conj(items) = &**e {
        for i in items {
            add_conj(v, i);
        }
    } else {
        v.push(e.clone());
    }
}

/// `LNDisj.addDisj`: flattens nested disjunctions.
pub fn add_disj(v: &mut Vec<P>, e: &P) {
    if let LE::Disj(items) = &**e {
        for i in items {
            add_disj(v, i);
        }
    } else {
        v.push(e.clone());
    }
}

/// Errors raised while processing/evaluating liveness formulas: Java's
/// `Assert.fail(code, ...)`, i.e. `TLCRuntimeException`s with parameters
/// (a `StackOverflowError` is reported with its own code by every handler).
pub fn live_err(code: i32, params: Vec<String>) -> EvalError {
    if code == crate::ec::SYSTEM_STACK_OVERFLOW {
        return EvalError::code(code, params);
    }
    EvalError::assert_code(code, params)
}

impl LE {
    pub fn level(&self) -> u8 {
        match self {
            LE::Bool(_) => 0,
            LE::State(_) => 1,
            LE::Action(_) => 2,
            LE::Neg(b) => b.level(),
            LE::Conj(v) | LE::Disj(v) => v.iter().map(|x| x.level()).max().unwrap_or(0),
            LE::All(_) | LE::Even(_) => 3,
            LE::Next(_) => 2,
        }
    }

    pub fn contain_action(&self) -> bool {
        match self {
            LE::Bool(_) | LE::State(_) => false,
            LE::Action(_) => true,
            LE::Neg(b) | LE::All(b) | LE::Even(b) | LE::Next(b) => b.contain_action(),
            LE::Conj(v) | LE::Disj(v) => v.iter().any(|x| x.contain_action()),
        }
    }

    /// `LiveExprNode.isPositiveForm`: negation only applied to state-level
    /// atoms and constants.
    pub fn is_positive_form(&self) -> bool {
        match self {
            LE::Neg(b) => matches!(&**b, LE::Bool(_) | LE::State(_)),
            LE::All(b) | LE::Even(b) | LE::Next(b) => b.is_positive_form(),
            LE::Conj(v) | LE::Disj(v) => v.iter().all(|x| x.is_positive_form()),
            LE::Bool(_) | LE::State(_) | LE::Action(_) => true,
        }
    }

    /// Syntactic equality (`LiveExprNode.equals`); atoms compare by tag.
    pub fn equals(&self, o: &LE) -> bool {
        match (self, o) {
            (LE::Bool(a), LE::Bool(b)) => a == b,
            (LE::State(a), LE::State(b)) => {
                a.tag.load(Ordering::Relaxed) == b.tag.load(Ordering::Relaxed)
            }
            (LE::Action(a), LE::Action(b)) => {
                a.tag.load(Ordering::Relaxed) == b.tag.load(Ordering::Relaxed)
            }
            (LE::Neg(a), LE::Neg(b))
            | (LE::All(a), LE::All(b))
            | (LE::Even(a), LE::Even(b))
            | (LE::Next(a), LE::Next(b)) => a.equals(b),
            (LE::Conj(a), LE::Conj(b)) | (LE::Disj(a), LE::Disj(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.equals(y))
            }
            _ => false,
        }
    }

    pub fn tag_expr(&self, tag: i32) -> i32 {
        match self {
            LE::State(a) => {
                a.tag.store(tag, Ordering::Relaxed);
                tag + 1
            }
            LE::Action(a) => {
                a.tag.store(tag, Ordering::Relaxed);
                tag + 1
            }
            LE::Bool(_) => tag,
            LE::Neg(b) | LE::All(b) | LE::Even(b) => b.tag_expr(tag),
            LE::Next(_) => tag,
            LE::Conj(v) | LE::Disj(v) => {
                let mut t = tag;
                for x in v {
                    t = x.tag_expr(t);
                }
                t
            }
        }
    }

    /// `[]<>A` -> `A`.
    pub fn ae_body(&self) -> Option<P> {
        if let LE::All(b) = self {
            if let LE::Even(x) = &**b {
                return Some(x.clone());
            }
        }
        None
    }
}

/// `LiveExprNode.pushNeg()`.
pub fn push_neg0(e: &P) -> P {
    match &**e {
        LE::Bool(b) => tt(!b),
        LE::Neg(b) => b.clone(),
        LE::Even(b) => all(push_neg0(b)),
        LE::All(b) => even(push_neg0(b)),
        LE::Conj(v) => {
            let mut out = vec![];
            for x in v {
                add_disj(&mut out, &push_neg0(x));
            }
            mk(LE::Disj(out))
        }
        LE::Disj(v) => {
            let mut out = vec![];
            for x in v {
                add_conj(&mut out, &push_neg0(x));
            }
            mk(LE::Conj(out))
        }
        _ => neg(e.clone()),
    }
}

/// `LiveExprNode.pushNeg(boolean)`.
pub fn push_neg(e: &P, has_neg: bool) -> P {
    match &**e {
        LE::Bool(b) => {
            if has_neg {
                tt(!b)
            } else {
                e.clone()
            }
        }
        LE::Neg(b) => push_neg(b, !has_neg),
        LE::Even(b) => {
            if has_neg {
                all(push_neg(b, true))
            } else {
                even(push_neg(b, false))
            }
        }
        LE::All(b) => {
            if has_neg {
                even(push_neg(b, true))
            } else {
                all(push_neg(b, false))
            }
        }
        LE::Conj(v) => {
            let mut out = vec![];
            if has_neg {
                for x in v {
                    add_disj(&mut out, &push_neg(x, true));
                }
                mk(LE::Disj(out))
            } else {
                for x in v {
                    add_conj(&mut out, &push_neg(x, false));
                }
                mk(LE::Conj(out))
            }
        }
        LE::Disj(v) => {
            let mut out = vec![];
            if has_neg {
                for x in v {
                    add_conj(&mut out, &push_neg(x, true));
                }
                mk(LE::Conj(out))
            } else {
                for x in v {
                    add_disj(&mut out, &push_neg(x, false));
                }
                mk(LE::Disj(out))
            }
        }
        _ => {
            if has_neg {
                neg(e.clone())
            } else {
                e.clone()
            }
        }
    }
}

pub fn simplify(e: &P) -> P {
    match &**e {
        LE::Neg(b) => {
            let b1 = simplify(b);
            if let LE::Bool(x) = &*b1 {
                return tt(!x);
            }
            neg(b1)
        }
        LE::Even(b) => {
            let mut b1 = simplify(b);
            if let LE::Even(x) = &*b1 {
                b1 = x.clone();
            }
            even(b1)
        }
        LE::All(b) => {
            let mut b1 = simplify(b);
            if let LE::All(x) = &*b1 {
                b1 = x.clone();
            }
            all(b1)
        }
        LE::Conj(v) => {
            let mut out = vec![];
            for x in v {
                let el = simplify(x);
                if let LE::Bool(b) = &*el {
                    if !b {
                        return tt(false);
                    }
                } else {
                    add_conj(&mut out, &el);
                }
            }
            match out.len() {
                0 => tt(true),
                1 => out.pop().unwrap(),
                _ => mk(LE::Conj(out)),
            }
        }
        LE::Disj(v) => {
            let mut out = vec![];
            for x in v {
                let el = simplify(x);
                if let LE::Bool(b) = &*el {
                    if *b {
                        return tt(true);
                    }
                } else {
                    add_disj(&mut out, &el);
                }
            }
            match out.len() {
                0 => tt(false),
                1 => out.pop().unwrap(),
                _ => mk(LE::Disj(out)),
            }
        }
        _ => e.clone(),
    }
}

pub fn to_dnf(e: &P) -> VResult<P> {
    Ok(match &**e {
        LE::Neg(b) => {
            if matches!(&**b, LE::State(_) | LE::Action(_)) {
                e.clone()
            } else {
                to_dnf(&push_neg0(b))?
            }
        }
        LE::Conj(v) => {
            let count = v.len();
            let mut temp = vec![];
            for x in v {
                temp.push(to_dnf(x)?);
            }
            let mut nes: Vec<P> = vec![];
            let mut total: i32 = 1;
            for el in temp {
                match &*el {
                    LE::Disj(d) => {
                        total = total.checked_mul(d.len() as i32).ok_or_else(|| {
                            live_err(
                                ec::TLC_LIVE_CANNOT_HANDLE_FORMULA,
                                vec!["because it exceeds the maximum supported size in disjunctive normal form."
                                    .into()],
                            )
                        })?;
                        nes.push(el.clone());
                    }
                    LE::Conj(c) => {
                        for x in c {
                            nes.push(x.clone());
                        }
                    }
                    _ => nes.push(el.clone()),
                }
            }
            let _ = count;
            if total == 1 {
                return Ok(mk(LE::Conj(nes)));
            }
            let total = total as usize;
            let mut res: Vec<Vec<P>> = vec![vec![]; total];
            let mut num = 1usize;
            let mut r_count = total;
            for ln in &nes {
                if let LE::Disj(d) = &**ln {
                    r_count /= d.len();
                    let mut idx = 0;
                    for _ in 0..num {
                        for el in d {
                            for _ in 0..r_count {
                                add_conj(&mut res[idx], el);
                                idx += 1;
                            }
                        }
                    }
                    num *= d.len();
                } else {
                    for r in res.iter_mut() {
                        add_conj(r, ln);
                    }
                }
            }
            mk(LE::Disj(res.into_iter().map(|c| mk(LE::Conj(c))).collect()))
        }
        LE::Disj(v) => {
            let mut ae_res: Vec<P> = vec![];
            let mut res: Vec<P> = vec![];
            for x in v {
                let el = to_dnf(x)?;
                if let LE::Disj(d1) = &*el {
                    for el1 in d1 {
                        match el1.ae_body() {
                            None => add_disj(&mut res, el1),
                            Some(b) => add_disj(&mut ae_res, &b),
                        }
                    }
                } else {
                    match el.ae_body() {
                        None => add_disj(&mut res, &el),
                        Some(b) => add_disj(&mut ae_res, &b),
                    }
                }
            }
            if ae_res.len() == 1 {
                add_disj(&mut res, &all(even(ae_res.pop().unwrap())));
            } else if ae_res.len() > 1 {
                add_disj(&mut res, &all(even(mk(LE::Disj(ae_res)))));
            }
            mk(LE::Disj(res))
        }
        _ => e.clone(),
    })
}

pub fn flatten_single_junctions(e: &P) -> P {
    match &**e {
        LE::Neg(b) => {
            if let LE::Neg(bb) = &**b {
                return flatten_single_junctions(bb);
            }
            neg(flatten_single_junctions(b))
        }
        LE::Even(b) => even(flatten_single_junctions(b)),
        LE::All(b) => all(flatten_single_junctions(b)),
        LE::Next(b) => next(flatten_single_junctions(b)),
        LE::Conj(v) => {
            if v.len() == 1 {
                return flatten_single_junctions(&v[0]);
            }
            let mut out = vec![];
            for x in v {
                add_conj(&mut out, &flatten_single_junctions(x));
            }
            mk(LE::Conj(out))
        }
        LE::Disj(v) => {
            if v.len() == 1 {
                return flatten_single_junctions(&v[0]);
            }
            let mut out = vec![];
            for x in v {
                add_disj(&mut out, &flatten_single_junctions(x));
            }
            mk(LE::Disj(out))
        }
        _ => e.clone(),
    }
}

pub fn make_binary(e: &P) -> VResult<P> {
    Ok(match &**e {
        LE::Action(_) => {
            return Err(EvalError::new(
                "LiveExprNode.makeBinary: TLC encounters actions.",
            ));
        }
        LE::Neg(b) => neg(make_binary(b)?),
        LE::Even(b) => even(make_binary(b)?),
        LE::All(b) => all(make_binary(b)?),
        LE::Next(b) => next(make_binary(b)?),
        LE::Conj(v) | LE::Disj(v) => {
            let is_conj = matches!(&**e, LE::Conj(_));
            if v.len() == 1 {
                return make_binary(&v[0]);
            }
            let mid = v.len() / 2;
            let mut left = vec![];
            let mut right = vec![];
            for (i, x) in v.iter().enumerate() {
                let side = if i < mid { &mut left } else { &mut right };
                if is_conj {
                    add_conj(side, x)
                } else {
                    add_disj(side, x)
                }
            }
            let (l, r) = if is_conj {
                (mk(LE::Conj(left)), mk(LE::Conj(right)))
            } else {
                (mk(LE::Disj(left)), mk(LE::Disj(right)))
            };
            let (l, r) = (make_binary(&l)?, make_binary(&r)?);
            if is_conj {
                conj2(l, r)
            } else {
                disj2(l, r)
            }
        }
        _ => e.clone(),
    })
}

/// `LiveExprNode.extractPromises`.
pub fn extract_promises(e: &P, out: &mut Vec<P>) {
    match &**e {
        LE::Even(b) => {
            if !out.iter().any(|x| e.equals(x)) {
                out.push(e.clone());
            }
            extract_promises(b, out);
        }
        LE::Neg(b) | LE::All(b) | LE::Next(b) => extract_promises(b, out),
        LE::Conj(v) | LE::Disj(v) => {
            extract_promises(&v[0], out);
            extract_promises(&v[1], out);
        }
        _ => {}
    }
}

pub fn contains_box(e: &P) -> bool {
    match &**e {
        LE::All(_) => true,
        LE::Even(b) | LE::Neg(b) | LE::Next(b) => contains_box(b),
        LE::Conj(v) | LE::Disj(v) => v.iter().any(contains_box),
        _ => false,
    }
}

// ------------------------------------------------------------- evaluation

/// Copy an environment, giving every lazily evaluated slot a fresh cache.
/// Liveness atoms are evaluated against many different states, so cached
/// thunk values (which may depend on the state) must not be reused.
pub fn fresh_env(env: &Env) -> Env {
    let mut slots = vec![];
    for n in env.iter_slots() {
        slots.push(match n {
            crate::eval::SlotRef::Val(v) => Slot::Val(v.clone()),
            crate::eval::SlotRef::Thunk(t) => Slot::Thunk(Thunk {
                ir: t.ir.clone(),
                env: fresh_env(&t.env),
                cache: OnceLock::new(),
                cm: crate::coverage::NONE,
            }),
            crate::eval::SlotRef::Let(defs, j, _) => Slot::Let(defs.clone(), j, Default::default()),
        });
    }
    let mut e = Env::empty();
    for s in slots.into_iter().rev() {
        e = e.push_slot(s);
    }
    e
}

fn as_bool(v: Value, code: i32) -> VResult<bool> {
    match v {
        Value::Bool(b) => Ok(b),
        _ => Err(live_err(code, vec![])),
    }
}

impl StateAtom {
    pub fn eval(&self, spec: &Arc<Spec>, s: &[Value]) -> VResult<bool> {
        match &self.kind {
            StateKind::Ast { ir, env } => {
                let ctx = Ctx::new(spec, StateView::Full(s), StateView::None);
                let v = eval(&ctx, ir, &fresh_env(env))?;
                as_bool(v, ec::TLC_LIVE_STATE_PREDICATE_NON_BOOL)
            }
            StateKind::Enabled {
                ir,
                env,
                sub,
                is_box,
            } => {
                if *is_box && sub.is_some() {
                    return Ok(true);
                }
                let env = fresh_env(env);
                match sub {
                    None => crate::enumerate::enabled(spec, ir, &env, s),
                    Some(sub) => {
                        let ctx0 = Ctx::new(spec, StateView::Full(s), StateView::None);
                        let before = eval(&ctx0, sub, &env)?;
                        let mut found = false;
                        let mut err: Option<EvalError> = None;
                        {
                            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                                // Evaluating the subscript in the successor means `v'`.
                                let ctx1 = Ctx {
                                    spec,
                                    s0: StateView::Partial(st),
                                    s1: StateView::None,
                                    primed: true,
                                };
                                // Tool.enabled CHANGED: `v'` is evaluated with EvalControl.Primed.
                                let r = {
                                    let _g = crate::eval::PrimedControl::set(true);
                                    eval(&ctx1, sub, &env)
                                };
                                match r {
                                    Ok(after) => {
                                        if !before.equals(&after)? {
                                            found = true;
                                            return Ok(false);
                                        }
                                    }
                                    Err(e) => {
                                        err = Some(e);
                                        return Ok(false);
                                    }
                                }
                                Ok(true)
                            };
                            crate::enumerate::next_states_enabled(spec, ir, &env, s, &mut sink)?;
                        }
                        if let Some(e) = err {
                            if !found {
                                return Err(e);
                            }
                        }
                        Ok(found)
                    }
                }
            }
        }
    }
}

impl ActionAtom {
    pub fn eval(&self, spec: &Arc<Spec>, s1: &[Value], s2: &[Value]) -> VResult<bool> {
        let env = fresh_env(&self.env);
        if let Some(sub) = &self.sub {
            // `v` is evaluated in two different states: each evaluation gets
            // its own copy of a lazy environment, or an argument thunk
            // (`WF_v` with `v` a parameter bound to a state variable) would
            // return its value in `s1` for `s2` too (TLC binds such
            // arguments to uncachable LazyValues).
            let (e1, e2);
            let (env1, env2) = if self.lazy {
                e1 = fresh_env(&self.env);
                e2 = fresh_env(&self.env);
                (&e1, &e2)
            } else {
                (&env, &env)
            };
            let v1 = eval(
                &Ctx::new(spec, StateView::Full(s1), StateView::None),
                sub,
                env1,
            )?;
            let v2 = eval(
                &Ctx::new(spec, StateView::Full(s2), StateView::None),
                sub,
                env2,
            )?;
            let is_stut = v1.equals(&v2)?;
            if self.is_box {
                if is_stut {
                    return Ok(true);
                }
            } else if is_stut {
                return Ok(false);
            }
        }
        let ctx = Ctx::new(spec, StateView::Full(s1), StateView::Full(s2));
        let v = eval(&ctx, &self.ir, &env)?;
        as_bool(v, ec::TLC_LIVE_ENCOUNTERED_NONBOOL_PREDICATE)
    }
}

/// `LiveExprNode.eval(tool, s1, s2)`; `s2` is `None` for state predicates.
pub fn eval_le(spec: &Arc<Spec>, e: &LE, s1: &[Value], s2: Option<&[Value]>) -> VResult<bool> {
    match e {
        LE::Bool(b) => Ok(*b),
        LE::State(a) => a.eval(spec, s1),
        LE::Action(a) => match s2 {
            Some(s2) => a.eval(spec, s1, s2),
            None => a.eval(spec, s1, &[]),
        },
        LE::Neg(b) => Ok(!eval_le(spec, b, s1, s2)?),
        LE::Conj(v) => {
            for x in v {
                if !eval_le(spec, x, s1, s2)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        LE::Disj(v) => {
            for x in v {
                if eval_le(spec, x, s1, s2)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        LE::Next(b) => match s2 {
            Some(s2) => eval_le(spec, b, s2, None),
            None => Err(live_err(
                ec::TLC_LIVE_CANNOT_EVAL_FORMULA,
                vec!["()".into()],
            )),
        },
        LE::All(_) => Err(live_err(
            ec::TLC_LIVE_CANNOT_EVAL_FORMULA,
            vec!["[]".into()],
        )),
        LE::Even(_) => Err(live_err(
            ec::TLC_LIVE_CANNOT_EVAL_FORMULA,
            vec!["<>".into()],
        )),
    }
}

/// `LiveExprNode.evalOnLasso`.
pub fn eval_on_lasso(
    spec: &Arc<Spec>,
    e: &LE,
    states: &[VArc<Vec<Value>>],
    cycle: usize,
    pos: usize,
) -> VResult<bool> {
    let len = states.len();
    match e {
        LE::Bool(b) => Ok(*b),
        LE::State(a) => a.eval(spec, &states[pos]),
        LE::Action(a) => {
            let s2 = if pos + 1 < len {
                &states[pos + 1]
            } else {
                &states[cycle]
            };
            a.eval(spec, &states[pos], s2)
        }
        LE::Neg(b) => Ok(!eval_on_lasso(spec, b, states, cycle, pos)?),
        LE::Conj(v) => {
            for x in v {
                if !eval_on_lasso(spec, x, states, cycle, pos)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        LE::Disj(v) => {
            for x in v {
                if eval_on_lasso(spec, x, states, cycle, pos)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        LE::Next(b) => {
            let n = if pos + 1 < len { pos + 1 } else { cycle };
            eval_on_lasso(spec, b, states, cycle, n)
        }
        LE::Even(b) => {
            if pos < cycle {
                for i in pos..cycle {
                    if eval_on_lasso(spec, b, states, cycle, i)? {
                        return Ok(true);
                    }
                }
            }
            for i in cycle..len {
                if eval_on_lasso(spec, b, states, cycle, i)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        LE::All(b) => {
            if pos < cycle {
                for i in pos..cycle {
                    if !eval_on_lasso(spec, b, states, cycle, i)? {
                        return Ok(false);
                    }
                }
            }
            for i in cycle..len {
                if !eval_on_lasso(spec, b, states, cycle, i)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

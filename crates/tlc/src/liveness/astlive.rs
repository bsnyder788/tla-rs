//! Conversion of temporal formulas (IR) into liveness expressions
//! (port of `Liveness.astToLive` / `astToLiveAppl`).

use super::expr::*;
use super::level::{Leveler, ACTION, CONSTANT, VARIABLE};
use crate::checker::location;
use crate::compile::Spec;
use crate::ec;
use crate::eval::{eval, for_each_binding, Ctx, Env, Slot, StateView};
use crate::ir::*;
use crate::value::{VResult, Value};
use std::sync::atomic::AtomicI32;
use std::sync::Arc;

pub struct AstToLive<'a> {
    pub spec: &'a Arc<Spec>,
    pub lv: Leveler<'a>,
    /// TLC's `getLevelBound` (`astToLive(tool, expr, con, level)` re-checks
    /// a constant-level leaf with it).
    lvb: Leveler<'a>,
    depth: u32,
    /// Operators being expanded by [`AstToLive::walk`].
    walking: Vec<OpId>,
}

/// What [`AstToLive::walk`] found for a formula of level <= action: the
/// `getLevel()` of Java's translation, and the value if Java evaluated the
/// formula itself as a constant (`LNBool`).
#[derive(Clone, Copy)]
struct Walked {
    level: u8,
    value: Option<bool>,
}

fn cannot_handle(spec: &Spec, ir: &IrRef) -> crate::value::EvalError {
    live_err(ec::TLC_LIVE_CANNOT_HANDLE_FORMULA, vec![location(spec, ir)])
}

pub fn state_atom(ir: &IrRef, env: &Env) -> P {
    mk(LE::State(Arc::new(StateAtom {
        kind: StateKind::Ast {
            ir: ir.clone(),
            env: env.clone(),
        },
        tag: AtomicI32::new(0),
    })))
}

pub fn enabled_atom(ir: &IrRef, env: &Env, sub: Option<IrRef>) -> P {
    mk(LE::State(Arc::new(StateAtom {
        kind: StateKind::Enabled {
            ir: ir.clone(),
            env: env.clone(),
            sub,
            is_box: false,
        },
        tag: AtomicI32::new(0),
    })))
}

pub fn action_atom(ir: &IrRef, env: &Env, sub: Option<IrRef>) -> P {
    mk(LE::Action(Arc::new(ActionAtom {
        ir: ir.clone(),
        env: env.clone(),
        sub,
        is_box: false,
        tag: AtomicI32::new(0),
    })))
}

impl<'a> AstToLive<'a> {
    pub fn new(spec: &'a Arc<Spec>) -> Self {
        AstToLive {
            spec,
            lv: Leveler::new(spec),
            lvb: Leveler::new_bound(spec),
            depth: 0,
            walking: vec![],
        }
    }

    fn ctx0(&self) -> Ctx<'a> {
        Ctx::new(self.spec, StateView::None, StateView::None)
    }

    /// `astToLive(tool, expr, con, level)`: a leaf of level <= action.
    fn leaf(&mut self, ir: &IrRef, env: &Env, level: u8) -> VResult<P> {
        let mut level = level;
        if level == CONSTANT {
            level = self.lvb.level(ir, env);
        }
        if level == CONSTANT {
            let ctx = self.ctx0();
            let v = eval(&ctx, ir, &fresh_env(env))?;
            return match v {
                Value::Bool(b) => Ok(tt(b)),
                _ => Err(live_err(
                    ec::TLC_EXPECTED_VALUE,
                    vec!["boolean".into(), location(self.spec, ir)],
                )),
            };
        }
        if level == VARIABLE {
            Ok(state_atom(ir, env))
        } else {
            Ok(action_atom(ir, env, None))
        }
    }

    fn leaf_checked(&mut self, ir: &IrRef, env: &Env) -> VResult<P> {
        let level = self.lv.level(ir, env);
        if level > ACTION {
            return Err(cannot_handle(self.spec, ir));
        }
        self.leaf(ir, env, level)
    }

    /// `astToLive(tool, expr, con, level)` on a formula of level <= action:
    /// a constant-level formula is evaluated.
    fn walk_leaf(&mut self, ir: &IrRef, env: &Env, level: u8) -> VResult<Walked> {
        let mut level = level;
        if level == CONSTANT {
            level = self.lvb.level(ir, env);
        }
        if level != CONSTANT {
            return Ok(Walked { level, value: None });
        }
        let ctx = self.ctx0();
        match eval(&ctx, ir, &fresh_env(env))? {
            Value::Bool(b) => Ok(Walked {
                level: CONSTANT,
                value: Some(b),
            }),
            _ => Err(live_err(
                ec::TLC_EXPECTED_VALUE,
                vec!["boolean".into(), location(self.spec, ir)],
            )),
        }
    }

    /// Java's `astToLive` on a formula of level <= action, for its effects
    /// only (see `convert0`): it descends through operators, LET, the
    /// boolean connectives, IF and bounded quantifiers (enumerating their
    /// bounds) and evaluates the constant-level formulas it reaches.
    fn walk(&mut self, ir: &IrRef, env: &Env) -> VResult<Walked> {
        if self.depth > 400 {
            // Only the startup evaluations are replayed; give up on very
            // deep (e.g. recursive) formulas.
            return Ok(Walked {
                level: self.lv.level(ir, env),
                value: None,
            });
        }
        self.depth += 1;
        let r = self.walk0(ir, env);
        self.depth -= 1;
        r
    }

    fn walk0(&mut self, ir: &IrRef, env: &Env) -> VResult<Walked> {
        use IrKind::*;
        let max = |ws: &[Walked]| ws.iter().map(|w| w.level).max().unwrap_or(CONSTANT);
        match &ir.kind {
            Let(defs, body) => {
                let e2 = crate::eval::push_let_nocache(env, defs);
                self.walk(body, &e2)
            }
            Call(id, args) => {
                let op = &self.spec.ops[*id];
                if op.constant && args.is_empty() && op.cached.get().is_some() {
                    // processConstantDefns replaced it by its value.
                    return Ok(Walked {
                        level: CONSTANT,
                        value: op.cached.get().and_then(|v| v.as_bool()),
                    });
                }
                let level = self.lv.level(ir, env);
                // A RECURSIVE operator of level <= action is not expanded.
                if let (Some(b), false) = (op.body.clone(), self.walking.contains(id)) {
                    let ctx = self.ctx0();
                    if let Ok(e2) = crate::eval::bind_args_nocache(&ctx, args, env) {
                        self.walking.push(*id);
                        let r = self.walk(&b, &e2);
                        self.walking.pop();
                        // A failure is swallowed (non-RECURSIVE operators).
                        if let Ok(w) = r {
                            return self.walk_leaf(ir, env, w.level);
                        }
                    }
                }
                self.walk_leaf(ir, env, level)
            }
            Local(k) => match env.resolved(*k) {
                crate::eval::SlotRef::Thunk(t) => {
                    let (tir, tenv) = (t.ir.clone(), t.env.clone());
                    self.walk(&tir, &tenv)
                }
                crate::eval::SlotRef::Let(defs, j, _) => {
                    let n = defs.len();
                    let def_env = env.drop_n(k - (n - 1 - j));
                    let body = defs[j].body.clone();
                    self.walk(&body, &def_env)
                }
                crate::eval::SlotRef::Val(_) => {
                    let level = self.lv.level(ir, env);
                    self.walk_leaf(ir, env, level)
                }
            },
            Exists(bounds, body) | Forall(bounds, body) => {
                let ctx = self.ctx0();
                let mut envs = vec![];
                let r = for_each_binding(&ctx, bounds, env, &mut |e| {
                    envs.push(e.clone());
                    Ok(true)
                });
                let mut kids = vec![];
                let mut failed = r.is_err();
                if !failed {
                    if envs.is_empty() {
                        // LNBool
                        return Ok(Walked {
                            level: CONSTANT,
                            value: None,
                        });
                    }
                    for e in envs {
                        match self.walk(body, &e) {
                            Ok(w) => kids.push(w),
                            Err(_) => {
                                failed = true;
                                break;
                            }
                        }
                    }
                }
                // catch (Exception e): the formula is a leaf of its level.
                let level = if failed {
                    self.lv.level(ir, env)
                } else {
                    max(&kids)
                };
                self.walk_leaf(ir, env, level)
            }
            And(items) | Or(items) => {
                let mut kids = vec![];
                for i in items {
                    kids.push(self.walk(i, env)?);
                }
                let level = max(&kids);
                self.walk_leaf(ir, env, level)
            }
            If(g, a, b) => {
                let ctx = self.ctx0();
                if let Ok(Value::Bool(c)) = eval(&ctx, g, &fresh_env(env)) {
                    return self.walk(if c { a } else { b }, env);
                }
                let kids = [self.walk(g, env)?, self.walk(a, env)?, self.walk(b, env)?];
                let level = max(&kids);
                self.walk_leaf(ir, env, level)
            }
            Not(a) => {
                let w = self.walk(a, env)?;
                self.walk_leaf(ir, env, w.level)
            }
            Implies(a, b) => {
                let kids = [self.walk(a, env)?, self.walk(b, env)?];
                let level = max(&kids);
                self.walk_leaf(ir, env, level)
            }
            Prime(_) | AngleAction(..) => Ok(Walked {
                level: ACTION,
                value: None,
            }),
            _ => {
                let level = self.lv.level(ir, env);
                self.walk_leaf(ir, env, level)
            }
        }
    }

    pub fn convert(&mut self, ir: &IrRef, env: &Env) -> VResult<P> {
        self.depth += 1;
        if self.depth > 2000 {
            self.depth -= 1;
            return Err(live_err(ec::SYSTEM_STACK_OVERFLOW, vec![]));
        }
        let r = self.convert0(ir, env);
        self.depth -= 1;
        r
    }

    fn convert0(&mut self, ir: &IrRef, env: &Env) -> VResult<P> {
        use IrKind::*;
        // Sub-formulas of at most action level are handled as atoms.
        let level = self.lv.level(ir, env);
        if self.lv.overflowed {
            // E.g. a RECURSIVE operator whose guard never resolves during
            // tableau construction (Github1389): Java's StackOverflowError.
            return Err(live_err(ec::SYSTEM_STACK_OVERFLOW, vec![]));
        }
        if level <= ACTION {
            // Java's astToLive translates such a formula too (and keeps it
            // as one LNStateAST / LNAction / LNBool): replay the
            // evaluations that this does at startup (constant-level
            // subformulas, the bounds of quantifiers), whose errors abort
            // the liveness processing.
            let w = self.walk(ir, env)?;
            if level == CONSTANT {
                if let Some(b) = w.value {
                    return Ok(tt(b));
                }
            }
            return self.leaf(ir, env, level);
        }
        match &ir.kind {
            Let(defs, body) => {
                let e2 = crate::eval::push_let_nocache(env, defs);
                self.convert(body, &e2)
            }
            Call(id, args) => {
                let op = &self.spec.ops[*id];
                match &op.body {
                    Some(b) => {
                        let ctx = self.ctx0();
                        let e2 = crate::eval::bind_args_nocache(&ctx, args, env)?;
                        let b = b.clone();
                        self.convert(&b, &e2)
                    }
                    None => Err(cannot_handle(self.spec, ir)),
                }
            }
            Local(k) => match env.resolved(*k) {
                crate::eval::SlotRef::Thunk(t) => {
                    let (tir, tenv) = (t.ir.clone(), t.env.clone());
                    self.convert(&tir, &tenv)
                }
                crate::eval::SlotRef::Let(defs, j, _) => {
                    let n = defs.len();
                    let def_env = env.drop_n(k - (n - 1 - j));
                    let body = defs[j].body.clone();
                    self.convert(&body, &def_env)
                }
                crate::eval::SlotRef::Val(_) => self.leaf_checked(ir, env),
            },
            CallLocal(k, args) => match env.resolved(*k) {
                crate::eval::SlotRef::Let(defs, j, _) => {
                    let n = defs.len();
                    let mut e = env.drop_n(k - (n - 1 - j));
                    for a in args {
                        e = e.push_slot(Slot::Thunk(crate::eval::Thunk {
                            ir: a.clone(),
                            env: env.clone(),
                            cache: Default::default(),
                            cm: crate::coverage::NONE,
                        }));
                    }
                    let body = defs[j].body.clone();
                    self.convert(&body, &e)
                }
                _ => Err(cannot_handle(self.spec, ir)),
            },
            Exists(bounds, body) | Forall(bounds, body) => {
                let is_exists = matches!(&ir.kind, Exists(..));
                let ctx = self.ctx0();
                let mut envs = vec![];
                let r = for_each_binding(&ctx, bounds, env, &mut |e| {
                    envs.push(e.clone());
                    Ok(true)
                });
                if let Err(e) = r {
                    if is_exists {
                        return Err(cannot_handle(self.spec, ir));
                    }
                    let msg = crate::checker::error_text(&e);
                    return Err(live_err(
                        ec::TLC_LIVE_CANNOT_HANDLE_FORMULA,
                        vec![location(self.spec, ir), msg],
                    ));
                }
                let mut kids = vec![];
                for e in envs {
                    let k = self.convert(body, &e)?;
                    if is_exists {
                        add_disj(&mut kids, &k)
                    } else {
                        add_conj(&mut kids, &k)
                    }
                }
                if kids.is_empty() {
                    return Ok(tt(!is_exists));
                }
                Ok(if is_exists {
                    mk(LE::Disj(kids))
                } else {
                    mk(LE::Conj(kids))
                })
            }
            And(items) => {
                let mut kids = vec![];
                for i in items {
                    let k = self.convert(i, env)?;
                    add_conj(&mut kids, &k);
                }
                Ok(mk(LE::Conj(kids)))
            }
            Or(items) => {
                let mut kids = vec![];
                for i in items {
                    let k = self.convert(i, env)?;
                    add_disj(&mut kids, &k);
                }
                Ok(mk(LE::Disj(kids)))
            }
            If(g, a, b) => {
                let ctx = self.ctx0();
                if let Ok(Value::Bool(c)) = eval(&ctx, g, &fresh_env(env)) {
                    return self.convert(if c { a } else { b }, env);
                }
                let guard = self.convert(g, env)?;
                let e1 = self.convert(a, env)?;
                let e2 = self.convert(b, env)?;
                Ok(disj2(conj2(guard.clone(), e1), conj2(neg(guard), e2)))
            }
            Not(a) => Ok(neg(self.convert(a, env)?)),
            Implies(a, b) => {
                let l = self.convert(a, env)?;
                let r = self.convert(b, env)?;
                Ok(disj2(neg(l), r))
            }
            SF(v, a) => {
                let en = neg(enabled_atom(a, env, Some(v.clone())));
                let act = action_atom(a, env, Some(v.clone()));
                Ok(disj2(even(all(en)), all(even(act))))
            }
            WF(v, a) => {
                let l1 = neg(enabled_atom(a, env, Some(v.clone())));
                let l2 = action_atom(a, env, Some(v.clone()));
                Ok(all(even(disj2(l1, l2))))
            }
            LeadsTo(a, b) => {
                let l = self.convert(a, env)?;
                let r = self.convert(b, env)?;
                Ok(all(disj2(neg(l), even(r))))
            }
            Always(a) => Ok(all(self.convert(a, env)?)),
            Eventually(a) => Ok(even(self.convert(a, env)?)),
            _ => Err(cannot_handle(self.spec, ir)),
        }
    }
}

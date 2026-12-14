//! Level computation for IR expressions (a port of the parts of SANY's level
//! checking that TLC relies on: `Specs.getLevel` / `ITool.getLevelBound`).
//!
//! Levels: 0 = constant, 1 = state, 2 = action, 3 = temporal.

use crate::compile::Spec;
use crate::eval::Env;
use crate::ir::*;
use std::collections::HashMap;

pub const CONSTANT: u8 = 0;
pub const VARIABLE: u8 = 1;
pub const ACTION: u8 = 2;
pub const TEMPORAL: u8 = 3;

/// Level analysis with memoization of operator applications.
pub struct Leveler<'a> {
    spec: &'a Spec,
    memo: HashMap<(OpId, Vec<u8>), u8>,
    depth: u32,
    /// The nesting of argument environments exceeded the depth limit (where
    /// Java's recursive level computation would overflow the stack).
    pub overflowed: bool,
    /// TLC's `getLevelBound` (rather than SANY's `getLevel`): the level of
    /// an operator application is at least that of each argument, even of
    /// an argument the body does not use (`getLevelBoundAppl`).
    bound: bool,
}

/// Get the env slot `k` (0 = innermost) if it exists.
fn env_slot(env: &Env, k: usize) -> Option<crate::eval::SlotRef<'_>> {
    env.try_slot(k)
}

impl<'a> Leveler<'a> {
    pub fn new(spec: &'a Spec) -> Self {
        Leveler {
            spec,
            memo: HashMap::new(),
            depth: 0,
            overflowed: false,
            bound: false,
        }
    }

    /// A leveler computing TLC's `getLevelBound` (see [`Leveler::bound`]).
    pub fn new_bound(spec: &'a Spec) -> Self {
        Leveler {
            bound: true,
            ..Self::new(spec)
        }
    }

    /// Level of `ir` evaluated in `env`.
    pub fn level(&mut self, ir: &IrRef, env: &Env) -> u8 {
        let mut st = vec![];
        self.lvl(ir, env, &mut st)
    }

    /// Level of operator `id`'s body with parameters at the given levels.
    pub fn op_level(&mut self, id: OpId, args: Vec<u8>) -> u8 {
        let key = (id, args);
        if let Some(l) = self.memo.get(&key) {
            return *l;
        }
        self.memo.insert(key.clone(), 0);
        let spec = self.spec;
        let op = &spec.ops[id];
        // A function definition's body is a `RecFcn` of itself: its level is
        // that of the function (bounds and body).
        let l = if let Some((bs, b)) = &op.fcn {
            let mut st = vec![];
            self.bounds_body(bs, b, &Env::empty(), &mut st)
        } else if let Some(b) = &op.body {
            let mut st = key.1.clone();
            self.lvl(b, &Env::empty(), &mut st)
        } else {
            0
        };
        self.memo.insert(key, l);
        l
    }

    fn env_level(&mut self, env: &Env, k: usize) -> u8 {
        if self.depth > 256 {
            self.overflowed = true;
            return 0;
        }
        self.depth += 1;
        let r = self.env_level0(env, k);
        self.depth -= 1;
        r
    }

    fn env_level0(&mut self, env: &Env, k: usize) -> u8 {
        let slot = match env_slot(env, k) {
            Some(x) => x,
            None => return 0,
        };
        match slot {
            crate::eval::SlotRef::Val(_) => 0,
            crate::eval::SlotRef::Thunk(t) => {
                let (ir, tenv) = (t.ir.clone(), t.env.clone());
                self.level(&ir, &tenv)
            }
            crate::eval::SlotRef::Let(defs, j, _) => {
                let n = defs.len();
                let def_env = env.drop_n(k - (n - 1 - j));
                let d = defs[j].clone();
                if let Some((bs, b)) = &d.fcn {
                    let mut st2 = vec![];
                    return self.bounds_body(bs, b, &def_env, &mut st2);
                }
                let mut st = vec![0u8; d.arity];
                self.lvl(&d.body, &def_env, &mut st)
            }
        }
    }

    fn local(&mut self, env: &Env, st: &[u8], k: usize) -> u8 {
        if k < st.len() {
            st[st.len() - 1 - k]
        } else {
            self.env_level(env, k - st.len())
        }
    }

    fn bounds_body(&mut self, bs: &[BoundIr], body: &IrRef, env: &Env, st: &mut Vec<u8>) -> u8 {
        let base = st.len();
        let mut l = 0;
        // Every bound set is evaluated in the enclosing scope.
        for b in bs {
            l = l.max(self.lvl(b.set(), env, st));
        }
        for b in bs {
            for _ in 0..b.slots() {
                st.push(0);
            }
        }
        l = l.max(self.lvl(body, env, st));
        st.truncate(base);
        l
    }

    fn lvl(&mut self, ir: &IrRef, env: &Env, st: &mut Vec<u8>) -> u8 {
        use IrKind::*;
        // getLevelBoundAppl's by-name check for bound identifiers & co.
        // (see `ir::mark_named_like_var`).
        if self.bound && crate::ir::named_like_var(ir) {
            return VARIABLE;
        }
        match &ir.kind {
            Lit(_) | BuiltinRef(_) => 0,
            Var(_) => VARIABLE,
            PrimedVar(_) => ACTION,
            Prime(e) | Unchanged(e) => {
                let l = self.lvl(e, env, st);
                if l == 0 {
                    0
                } else {
                    l.max(ACTION)
                }
            }
            Enabled(e) => {
                let l = self.lvl(e, env, st);
                if l == 0 {
                    0
                } else {
                    VARIABLE
                }
            }
            BoxAction(a, v) | AngleAction(a, v) | Cdot(a, v) => {
                let l = self.lvl(a, env, st).max(self.lvl(v, env, st));
                l.max(ACTION)
            }
            Always(_) | Eventually(_) | LeadsTo(..) | WF(..) | SF(..) | TemporalExists(..)
            | TemporalForall(..) => TEMPORAL,
            Local(k) => self.local(env, st, *k),
            LocalOpRef(k) => self.local(env, st, *k),
            Call(id, args) => {
                let ls: Vec<u8> = args.iter().map(|a| self.lvl(a, env, st)).collect();
                // getLevelBoundAppl: `if (opName.getVarLoc() >= 0) return 1;`
                // (by name: see `compile::call_named_like_var`).
                if self.bound && crate::compile::call_named_like_var(self.spec, ir, *id) {
                    return VARIABLE;
                }
                let amax = if self.bound {
                    ls.iter().copied().max().unwrap_or(0)
                } else {
                    0
                };
                self.op_level(*id, ls).max(amax)
            }
            OpRef(id) => {
                let n = self.spec.ops[*id].nargs;
                self.op_level(*id, vec![0; n])
            }
            RecFcn(id) => {
                let n = self.spec.ops[*id].nargs;
                self.op_level(*id, vec![0; n])
            }
            CallLocal(k, args) => {
                let mut l = self.local(env, st, *k);
                for a in args {
                    l = l.max(self.lvl(a, env, st));
                }
                l
            }
            Lambda(n, b) => {
                let base = st.len();
                st.extend(std::iter::repeat_n(0, *n));
                let l = self.lvl(b, env, st);
                st.truncate(base);
                l
            }
            Let(defs, body) => {
                let base = st.len();
                let n = defs.len();
                st.extend(std::iter::repeat_n(0, n));
                for (j, d) in defs.iter().enumerate() {
                    let l = if let Some((bs, b)) = &d.fcn {
                        self.bounds_body(bs, b, env, st)
                    } else {
                        let b2 = st.len();
                        st.extend(std::iter::repeat_n(0, d.arity));
                        let l = self.lvl(&d.body, env, st);
                        st.truncate(b2);
                        l
                    };
                    st[base + j] = l;
                }
                let l = self.lvl(body, env, st);
                st.truncate(base);
                l
            }
            Forall(bs, b) | Exists(bs, b) | FunDef(bs, b) | SetMap(b, bs) => {
                self.bounds_body(bs, b, env, st)
            }
            Choose(bd, b) | SetFilter(bd, b) => {
                self.bounds_body(std::slice::from_ref(bd), b, env, st)
            }
            ChooseUnbounded(b) => {
                st.push(0);
                let l = self.lvl(b, env, st);
                st.pop();
                l
            }
            Except(g, ups) => {
                let mut l = self.lvl(g, env, st);
                let gl = l;
                for (path, val) in ups {
                    for pe in path {
                        if let PathElem::Index(i) = pe {
                            l = l.max(self.lvl(i, env, st));
                        }
                    }
                    st.push(gl);
                    l = l.max(self.lvl(val, env, st));
                    st.pop();
                }
                l
            }
            _ => {
                // A user override: at least its minLevel (getLevelBound).
                let mut l = match &ir.kind {
                    Builtin(b, _) => b.user_level().unwrap_or(0),
                    _ => 0,
                };
                let mut kids = vec![];
                crate::compile::for_children(ir, &mut |c| kids.push(c.clone()));
                for c in kids {
                    l = l.max(self.lvl(&c, env, st));
                }
                l
            }
        }
    }
}

/// Does `ir` reference local slots beyond its own binders (i.e. does it need
/// an environment to be evaluated)?
pub fn has_free_locals(ir: &IrRef) -> bool {
    free(ir, 0)
}

fn free_bounds(bs: &[BoundIr], body: &IrRef, depth: usize) -> bool {
    let mut d = depth;
    for b in bs {
        if free(b.set(), depth) {
            return true;
        }
        d += b.slots();
    }
    free(body, d)
}

fn free(ir: &IrRef, depth: usize) -> bool {
    use IrKind::*;
    match &ir.kind {
        Local(k) | LocalOpRef(k) => *k >= depth,
        CallLocal(k, args) => *k >= depth || args.iter().any(|a| free(a, depth)),
        Lambda(n, b) => free(b, depth + n),
        Let(defs, body) => {
            let d = depth + defs.len();
            for def in defs.iter() {
                if let Some((bs, b)) = &def.fcn {
                    if free_bounds(bs, b, d) {
                        return true;
                    }
                } else if free(&def.body, d + def.arity) {
                    return true;
                }
            }
            free(body, d)
        }
        Forall(bs, b) | Exists(bs, b) | FunDef(bs, b) | SetMap(b, bs) => free_bounds(bs, b, depth),
        Choose(bd, b) | SetFilter(bd, b) => free_bounds(std::slice::from_ref(bd), b, depth),
        ChooseUnbounded(b) => free(b, depth + 1),
        TemporalExists(n, b) | TemporalForall(n, b) => free(b, depth + n),
        Except(g, ups) => {
            if free(g, depth) {
                return true;
            }
            for (path, val) in ups {
                for pe in path {
                    if let PathElem::Index(i) = pe {
                        if free(i, depth) {
                            return true;
                        }
                    }
                }
                if free(val, depth + 1) {
                    return true;
                }
            }
            false
        }
        _ => {
            let mut r = false;
            crate::compile::for_children(ir, &mut |c| {
                if !r && free(c, depth) {
                    r = true
                }
            });
            r
        }
    }
}

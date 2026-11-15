//! Subexpression names (`Op(a)!lab(1)!2`, `F!3`, `Thm!:`, `Def!@`,
//! `Inst!Op!<<`, ...): a port of the selection rules of SANY's
//! `Generator.selectorToNode`, implemented as an AST rewrite.
//!
//! Every reference whose path starts with a definition (or theorem /
//! assumption, possibly reached through a named INSTANCE) is replaced by a
//! reference to a synthetic definition `__sel_<n>(p1, ..., pk) == e` inserted
//! right after the head definition in the module that owns it. The
//! parameters are those SANY accumulates while selecting: the parameters of
//! the head definition, of LET definitions and labels entered, and the bound
//! identifiers of quantifiers selected with `!(...)` or `!@`. If the
//! reference supplies arguments for all of them it becomes
//! `__sel_<n>(args)`; if it supplies none it denotes the operator
//! `__sel_<n>` (e.g. `T(V!@)`). References that cannot be resolved are left
//! unchanged.

use crate::ast::*;
use crate::ModuleSet;
use std::collections::HashMap;
use std::rc::Rc;

/// Prefix of the synthetic definitions (never a TLA+ identifier clash in
/// practice; ignored by `varorder`).
pub const SYNTH_PREFIX: &str = "__sel_";

#[derive(Clone)]
enum Head {
    Def(Rc<OpDef>),
    /// Theorem / assumption: the statement operands (assumptions then the
    /// goal for ASSUME/PROVE) or a single expression.
    Thm(Vec<Expr>, #[allow(dead_code)] bool),
}

struct Synth {
    module: String,
    after: String,
    def: Rc<OpDef>,
}

struct Rewriter<'a> {
    ms: &'a ModuleSet,
    synth: Vec<Synth>,
    count: usize,
}

fn mk(kind: ExprKind, span: Span) -> Expr {
    Rc::new(ExprNode { kind, span })
}

fn is_positional(s: &str) -> bool {
    s.as_bytes()
        .first()
        .map(|c| c.is_ascii_digit())
        .unwrap_or(false)
        || s == "<<"
        || s == ">>"
}

/// `ArgNum`: the 1-based operand number, if it exists.
fn arg_num(s: &str, arity: usize) -> Option<usize> {
    match s {
        "<<" => (arity > 0).then_some(1),
        ">>" => (arity == 2).then_some(2),
        _ => s.parse::<usize>().ok().filter(|&n| n >= 1 && n <= arity),
    }
}

fn label_parts(name: &str) -> (&str, Vec<String>) {
    match name.find('(') {
        Some(i) => (
            &name[..i],
            name[i + 1..name.len() - 1]
                .split(',')
                .filter(|s| !s.is_empty())
                .map(|s| s.to_string())
                .collect(),
        ),
        None => (name, vec![]),
    }
}

/// Bound identifiers of a binder and its body.
fn binder(e: &Expr) -> Option<(Vec<String>, Expr)> {
    let names = |bs: &[Bound]| bs.iter().flat_map(|b| b.names()).collect::<Vec<_>>();
    match &e.kind {
        ExprKind::Forall(bs, b)
        | ExprKind::Exists(bs, b)
        | ExprKind::FunDef(bs, b)
        | ExprKind::SetMap(b, bs) => Some((names(bs), b.clone())),
        ExprKind::Choose(bd, b) | ExprKind::SetFilter(bd, b) => Some((bd.names(), b.clone())),
        ExprKind::TemporalForall(ids, b)
        | ExprKind::TemporalExists(ids, b)
        | ExprKind::Lambda(ids, b) => Some((ids.clone(), b.clone())),
        _ => None,
    }
}

/// SANY's operands of an expression for positional selection.
fn operands(e: &Expr) -> Vec<Expr> {
    use ExprKind::*;
    let sp = e.span;
    match &e.kind {
        OpApp { args, .. } | Op { args, .. } => args.clone(),
        And(v) | Or(v) | SetEnum(v) | Tuple(v) | Times(v) => v.clone(),
        Not(a) | Prime(a) | Unchanged(a) | Enabled(a) | Always(a) | Eventually(a) => {
            vec![a.clone()]
        }
        Implies(a, b)
        | Equiv(a, b)
        | FunSet(a, b)
        | BoxAction(a, b)
        | AngleAction(a, b)
        | LeadsTo(a, b)
        | WF(a, b)
        | SF(a, b)
        | Cdot(a, b)
        | WhilePlus(a, b) => vec![a.clone(), b.clone()],
        If(a, b, c) => vec![a.clone(), b.clone(), c.clone()],
        Case(arms, other) => {
            let mut v: Vec<Expr> = arms
                .iter()
                .map(|(c, r)| mk(Tuple(vec![c.clone(), r.clone()]), sp))
                .collect();
            if let Some(o) = other {
                v.push(mk(Tuple(vec![mk(Bool(true), sp), o.clone()]), sp));
            }
            v
        }
        Let(_, b) => vec![b.clone()],
        Forall(bs, _) | Exists(bs, _) | FunDef(bs, _) | SetMap(_, bs) => {
            bs.iter().filter_map(|b| b.set.clone()).collect()
        }
        Choose(bd, _) | SetFilter(bd, _) => bd.set.iter().cloned().collect(),
        FunApp(f, a) => {
            let arg = if a.len() == 1 {
                a[0].clone()
            } else {
                mk(Tuple(a.clone()), sp)
            };
            vec![f.clone(), arg]
        }
        Field(r, f) => vec![r.clone(), mk(Str(f.clone()), sp)],
        Record(fs) | RecordSet(fs) => fs.iter().map(|(_, v)| v.clone()).collect(),
        Except(f, _) => vec![f.clone()],
        Label(_, b) => operands(b),
        _ => vec![],
    }
}

/// Find a label `name` in `e` (not inside other labels or LET definitions).
/// Returns the label's parameters, its body and the LETs on the way.
fn find_label(e: &Expr, name: &str, lets: &mut Vec<Vec<Rc<OpDef>>>) -> Option<(Vec<String>, Expr)> {
    use ExprKind::*;
    if let Label(n, b) = &e.kind {
        let (base, ps) = label_parts(n);
        if base == name {
            return Some((ps, b.clone()));
        }
        return None;
    }
    if let Let(defs, b) = &e.kind {
        lets.push(defs.clone());
        if let Some(r) = find_label(b, name, lets) {
            return Some(r);
        }
        lets.pop();
        return None;
    }
    let mut kids = operands(e);
    if let Some((_, b)) = binder(e) {
        kids.push(b);
    }
    if let Case(arms, o) = &e.kind {
        kids = arms
            .iter()
            .flat_map(|(c, r)| [c.clone(), r.clone()])
            .collect();
        kids.extend(o.iter().cloned());
    }
    if let Except(_, upds) = &e.kind {
        kids.extend(upds.iter().map(|(_, v)| v.clone()));
    }
    for k in kids {
        if let Some(r) = find_label(&k, name, lets) {
            return Some(r);
        }
    }
    None
}

impl<'a> Rewriter<'a> {
    /// Find definition `name` visible in module `m` (own top-level units,
    /// EXTENDS, unnamed INSTANCE). Returns (owner module, head).
    fn find_head(&self, m: &str, name: &str, depth: usize) -> Option<(String, Head)> {
        if depth > 20 {
            return None;
        }
        let md = self.ms.get(m)?;
        for u in &md.units {
            match u {
                Unit::Def(d) if d.name == name => {
                    return match &d.kind {
                        DefKind::Op { .. } => Some((m.to_string(), Head::Def(d.clone()))),
                        _ => None,
                    }
                }
                Unit::Assume(Some(n), e, _) if n == name => {
                    return Some((m.to_string(), Head::Thm(vec![e.clone()], false)))
                }
                Unit::TheoremFull(t) if t.name.as_deref() == Some(name) => {
                    return Some((
                        m.to_string(),
                        match &t.stmt {
                            Statement::Expr(e) => Head::Thm(vec![e.clone()], false),
                            Statement::AssumeProve(ap) => {
                                let mut v: Vec<Expr> = ap
                                    .assumptions
                                    .iter()
                                    .map(|a| match a {
                                        Assumption::Expr(e) => e.clone(),
                                        _ => mk(ExprKind::Bool(true), ap.span),
                                    })
                                    .collect();
                                v.push(ap.prove.clone());
                                Head::Thm(v, true)
                            }
                        },
                    ))
                }
                _ => {}
            }
        }
        for e in &md.extends {
            if let Some(r) = self.find_head(e, name, depth + 1) {
                return Some(r);
            }
        }
        for u in &md.units {
            if let Unit::Instance(i) = u {
                if let Some(r) = self.find_head(&i.module, name, depth + 1) {
                    return Some(r);
                }
            }
        }
        None
    }

    /// Named instance `name` visible in module `m`: its target module.
    fn find_instance(&self, m: &str, name: &str, depth: usize) -> Option<String> {
        if depth > 20 {
            return None;
        }
        let md = self.ms.get(m)?;
        for u in &md.units {
            if let Unit::Def(d) = u {
                if d.name == name {
                    if let DefKind::Inst { inst, .. } = &d.kind {
                        return Some(inst.module.clone());
                    }
                    return None;
                }
            }
        }
        for e in &md.extends {
            if let Some(r) = self.find_instance(e, name, depth + 1) {
                return Some(r);
            }
        }
        for u in &md.units {
            if let Unit::Instance(i) = u {
                if let Some(r) = self.find_instance(&i.module, name, depth + 1) {
                    return Some(r);
                }
            }
        }
        None
    }

    /// Try to rewrite a selector reference; `None` if not applicable.
    fn select(
        &mut self,
        m: &str,
        path: &[(String, Vec<Expr>)],
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Option<Expr> {
        // Head: a definition in `m`, or `Inst!Def` for a named instance.
        let (prefix, owner, head, head_args, rest_start) = {
            // Follow named instances `I(..)!J(..)!...` to the head definition.
            let mut module = m.to_string();
            let mut k = 0;
            loop {
                let h = &path.get(k)?.0;
                if let Some((owner, head)) = self.find_head(&module, h, 0) {
                    break (path[..k].to_vec(), owner, head, path[k].1.clone(), k + 1);
                }
                module = self.find_instance(&module, h, 0)?;
                k += 1;
            }
        };
        let mut comps: Vec<(String, Vec<Expr>)> = path[rest_start..].to_vec();
        comps.push((name.to_string(), args.to_vec()));
        let mut params: Vec<Param> = vec![];
        let mut vals: Vec<Option<Expr>> = vec![];
        let mut lets: Vec<Vec<Rc<OpDef>>> = vec![];
        let bind = |params: &mut Vec<Param>,
                    vals: &mut Vec<Option<Expr>>,
                    ps: Vec<Param>,
                    a: &[Expr]|
         -> bool {
            if !a.is_empty() && a.len() != ps.len() {
                return false;
            }
            for (i, p) in ps.into_iter().enumerate() {
                params.push(p);
                vals.push(a.get(i).cloned());
            }
            true
        };
        let mut cur: Expr = match &head {
            Head::Def(d) => match &d.kind {
                DefKind::Op { params: ps, body } => {
                    if !bind(&mut params, &mut vals, ps.clone(), &head_args) {
                        return None;
                    }
                    body.clone()
                }
                _ => return None,
            },
            Head::Thm(v, _) if v.len() == 1 => v[0].clone(),
            Head::Thm(v, _) => mk(ExprKind::Tuple(v.clone()), span),
        };
        if matches!(head, Head::Thm(..)) && !head_args.is_empty() {
            return None;
        }
        for (s, a) in &comps {
            let s = s.as_str();
            if s == ":" {
                continue;
            }
            if s == "()" || s == "@" {
                let (names, body) = binder(&cur)?;
                let ps = names.into_iter().map(Param::Ident).collect();
                if !bind(&mut params, &mut vals, ps, if s == "()" { a } else { &[] }) {
                    return None;
                }
                cur = body;
                continue;
            }
            if is_positional(s) {
                if !a.is_empty() {
                    return None;
                }
                // Labels are transparent; a LET's definitions stay in scope
                // of the selected subexpression.
                let mut c = cur.clone();
                while let ExprKind::Label(_, b) = &c.kind {
                    c = b.clone();
                }
                if let ExprKind::Let(defs, b) = &c.kind {
                    arg_num(s, 1)?;
                    lets.push(defs.clone());
                    cur = b.clone();
                    continue;
                }
                let ops = operands(&cur);
                let i = arg_num(s, ops.len())?;
                cur = ops[i - 1].clone();
                continue;
            }
            // A LET definition or a label.
            let mut c = cur.clone();
            while let ExprKind::Label(_, b) = &c.kind {
                c = b.clone();
            }
            if let ExprKind::Let(defs, _) = &c.kind {
                if let Some(d) = defs.iter().find(|d| d.name == s) {
                    if let DefKind::Op { params: ps, body } = &d.kind {
                        lets.push(defs.clone());
                        if !bind(&mut params, &mut vals, ps.clone(), a) {
                            return None;
                        }
                        cur = body.clone();
                        continue;
                    }
                    return None;
                }
            }
            let (ps, body) = find_label(&cur, s, &mut lets)?;
            if !bind(
                &mut params,
                &mut vals,
                ps.into_iter().map(Param::Ident).collect(),
                a,
            ) {
                return None;
            }
            cur = body;
        }
        // All or none of the parameters must be given.
        let given = vals.iter().filter(|v| v.is_some()).count();
        if given != 0 && given != vals.len() {
            return None;
        }
        let mut body = cur;
        for defs in lets.into_iter().rev() {
            let s = body.span;
            body = mk(ExprKind::Let(defs, body), s);
        }
        self.count += 1;
        let sname = format!("{}{}", SYNTH_PREFIX, self.count);
        let after = match &head {
            Head::Def(d) => d.name.clone(),
            Head::Thm(..) => String::new(),
        };
        let after = if after.is_empty() {
            path[rest_start - 1].0.clone()
        } else {
            after
        };
        let body = self.expr(&owner, &body);
        let def = Rc::new(OpDef {
            name: sname.clone(),
            local: false,
            kind: DefKind::Op { params, body },
            span,
        });
        self.synth.push(Synth {
            module: owner,
            after,
            def,
        });
        let args: Vec<Expr> = vals.into_iter().flatten().collect();
        Some(mk(
            ExprKind::OpApp {
                path: prefix,
                name: sname,
                args,
            },
            span,
        ))
    }

    fn exprs(&mut self, m: &str, v: &[Expr]) -> Vec<Expr> {
        v.iter().map(|e| self.expr(m, e)).collect()
    }

    fn bound(&mut self, m: &str, b: &Bound) -> Bound {
        Bound {
            pat: b.pat.clone(),
            set: b.set.as_ref().map(|s| self.expr(m, s)),
        }
    }

    fn def(&mut self, m: &str, d: &Rc<OpDef>) -> Rc<OpDef> {
        let kind = match &d.kind {
            DefKind::Op { params, body } => DefKind::Op {
                params: params.clone(),
                body: self.expr(m, body),
            },
            DefKind::Fun { bounds, body } => DefKind::Fun {
                bounds: bounds.iter().map(|b| self.bound(m, b)).collect(),
                body: self.expr(m, body),
            },
            DefKind::Inst { params, inst } => DefKind::Inst {
                params: params.clone(),
                inst: self.inst(m, inst),
            },
        };
        Rc::new(OpDef {
            name: d.name.clone(),
            local: d.local,
            kind,
            span: d.span,
        })
    }

    fn inst(&mut self, m: &str, i: &Instance) -> Instance {
        Instance {
            module: i.module.clone(),
            subst: i
                .subst
                .iter()
                .map(|(n, e)| (n.clone(), self.expr(m, e)))
                .collect(),
            local: i.local,
            span: i.span,
        }
    }

    fn expr(&mut self, m: &str, e: &Expr) -> Expr {
        use ExprKind::*;
        let sp = e.span;
        let k = match &e.kind {
            OpApp { path, name, args } => {
                let path2: Vec<(String, Vec<Expr>)> = path
                    .iter()
                    .map(|(n, a)| (n.clone(), self.exprs(m, a)))
                    .collect();
                let args2 = self.exprs(m, args);
                if !path2.is_empty() {
                    if let Some(r) = self.select(m, &path2, name, &args2, sp) {
                        return r;
                    }
                }
                OpApp {
                    path: path2,
                    name: name.clone(),
                    args: args2,
                }
            }
            Op { name, args } => Op {
                name: name.clone(),
                args: self.exprs(m, args),
            },
            And(v) => And(self.exprs(m, v)),
            Or(v) => Or(self.exprs(m, v)),
            SetEnum(v) => SetEnum(self.exprs(m, v)),
            Tuple(v) => Tuple(self.exprs(m, v)),
            Times(v) => Times(self.exprs(m, v)),
            Not(a) => Not(self.expr(m, a)),
            Prime(a) => Prime(self.expr(m, a)),
            Unchanged(a) => Unchanged(self.expr(m, a)),
            Enabled(a) => Enabled(self.expr(m, a)),
            Always(a) => Always(self.expr(m, a)),
            Eventually(a) => Eventually(self.expr(m, a)),
            Implies(a, b) => Implies(self.expr(m, a), self.expr(m, b)),
            Equiv(a, b) => Equiv(self.expr(m, a), self.expr(m, b)),
            FunSet(a, b) => FunSet(self.expr(m, a), self.expr(m, b)),
            BoxAction(a, b) => BoxAction(self.expr(m, a), self.expr(m, b)),
            AngleAction(a, b) => AngleAction(self.expr(m, a), self.expr(m, b)),
            LeadsTo(a, b) => LeadsTo(self.expr(m, a), self.expr(m, b)),
            WF(a, b) => WF(self.expr(m, a), self.expr(m, b)),
            SF(a, b) => SF(self.expr(m, a), self.expr(m, b)),
            Cdot(a, b) => Cdot(self.expr(m, a), self.expr(m, b)),
            WhilePlus(a, b) => WhilePlus(self.expr(m, a), self.expr(m, b)),
            If(a, b, c) => If(self.expr(m, a), self.expr(m, b), self.expr(m, c)),
            Case(arms, o) => Case(
                arms.iter()
                    .map(|(a, b)| (self.expr(m, a), self.expr(m, b)))
                    .collect(),
                o.as_ref().map(|x| self.expr(m, x)),
            ),
            Let(defs, b) => Let(
                defs.iter().map(|d| self.def(m, d)).collect(),
                self.expr(m, b),
            ),
            Forall(bs, b) => Forall(
                bs.iter().map(|x| self.bound(m, x)).collect(),
                self.expr(m, b),
            ),
            Exists(bs, b) => Exists(
                bs.iter().map(|x| self.bound(m, x)).collect(),
                self.expr(m, b),
            ),
            TemporalForall(ids, b) => TemporalForall(ids.clone(), self.expr(m, b)),
            TemporalExists(ids, b) => TemporalExists(ids.clone(), self.expr(m, b)),
            Choose(bd, b) => Choose(self.bound(m, bd), self.expr(m, b)),
            SetFilter(bd, b) => SetFilter(self.bound(m, bd), self.expr(m, b)),
            SetMap(b, bs) => SetMap(
                self.expr(m, b),
                bs.iter().map(|x| self.bound(m, x)).collect(),
            ),
            FunDef(bs, b) => FunDef(
                bs.iter().map(|x| self.bound(m, x)).collect(),
                self.expr(m, b),
            ),
            FunApp(f, a) => FunApp(self.expr(m, f), self.exprs(m, a)),
            Record(fs) => Record(
                fs.iter()
                    .map(|(n, v)| (n.clone(), self.expr(m, v)))
                    .collect(),
            ),
            RecordSet(fs) => RecordSet(
                fs.iter()
                    .map(|(n, v)| (n.clone(), self.expr(m, v)))
                    .collect(),
            ),
            Field(r, f) => Field(self.expr(m, r), f.clone()),
            Except(f, upds) => Except(
                self.expr(m, f),
                upds.iter()
                    .map(|(p, v)| {
                        let p2 = p
                            .iter()
                            .map(|el| match el {
                                ExceptPathElem::Index(ix) => {
                                    ExceptPathElem::Index(self.exprs(m, ix))
                                }
                                f => f.clone(),
                            })
                            .collect();
                        (p2, self.expr(m, v))
                    })
                    .collect(),
            ),
            Lambda(ps, b) => Lambda(ps.clone(), self.expr(m, b)),
            Label(n, b) => Label(n.clone(), self.expr(m, b)),
            Num(_) | Decimal(..) | Str(_) | Bool(_) | At => return e.clone(),
        };
        mk(k, sp)
    }

    fn units(&mut self, m: &str, units: &[Unit]) -> Vec<Unit> {
        units
            .iter()
            .map(|u| match u {
                Unit::Def(d) => Unit::Def(self.def(m, d)),
                Unit::Instance(i) => Unit::Instance(self.inst(m, i)),
                Unit::Assume(n, e, ax) => Unit::Assume(n.clone(), self.expr(m, e), *ax),
                Unit::Theorem(n, e) => Unit::Theorem(n.clone(), self.expr(m, e)),
                Unit::TheoremFull(t) => match &t.stmt {
                    Statement::Expr(e) => Unit::TheoremFull(Rc::new(Theorem {
                        keyword: t.keyword.clone(),
                        name: t.name.clone(),
                        stmt: Statement::Expr(self.expr(m, e)),
                        proof: t.proof.clone(),
                        span: t.span,
                    })),
                    _ => u.clone(),
                },
                other => other.clone(),
            })
            .collect()
    }
}

fn contains_selector(e: &Expr) -> bool {
    use ExprKind::*;
    let any = |v: &[Expr]| v.iter().any(contains_selector);
    let bnd = |bs: &[Bound]| {
        bs.iter()
            .any(|b| b.set.as_ref().map(contains_selector).unwrap_or(false))
    };
    match &e.kind {
        OpApp { path, args, .. } => !path.is_empty() || any(args),
        Op { args, .. } | And(args) | Or(args) | SetEnum(args) | Tuple(args) | Times(args) => {
            any(args)
        }
        Not(a)
        | Prime(a)
        | Unchanged(a)
        | Enabled(a)
        | Always(a)
        | Eventually(a)
        | Lambda(_, a)
        | Label(_, a)
        | Field(a, _)
        | TemporalForall(_, a)
        | TemporalExists(_, a) => contains_selector(a),
        Implies(a, b)
        | Equiv(a, b)
        | FunSet(a, b)
        | BoxAction(a, b)
        | AngleAction(a, b)
        | LeadsTo(a, b)
        | WF(a, b)
        | SF(a, b)
        | Cdot(a, b)
        | WhilePlus(a, b) => contains_selector(a) || contains_selector(b),
        If(a, b, c) => contains_selector(a) || contains_selector(b) || contains_selector(c),
        Case(arms, o) => {
            arms.iter()
                .any(|(a, b)| contains_selector(a) || contains_selector(b))
                || o.as_ref().map(contains_selector).unwrap_or(false)
        }
        Let(defs, b) => {
            contains_selector(b)
                || defs.iter().any(|d| match &d.kind {
                    DefKind::Op { body, .. } | DefKind::Fun { body, .. } => contains_selector(body),
                    DefKind::Inst { .. } => false,
                })
        }
        Forall(bs, b) | Exists(bs, b) | SetMap(b, bs) | FunDef(bs, b) => {
            bnd(bs) || contains_selector(b)
        }
        Choose(bd, b) | SetFilter(bd, b) => {
            bd.set.as_ref().map(contains_selector).unwrap_or(false) || contains_selector(b)
        }
        FunApp(f, a) => contains_selector(f) || any(a),
        Record(fs) | RecordSet(fs) => fs.iter().any(|(_, x)| contains_selector(x)),
        Except(f, upds) => contains_selector(f) || upds.iter().any(|(_, v)| contains_selector(v)),
        Num(_) | Decimal(..) | Str(_) | Bool(_) | At => false,
    }
}

fn module_has_paths(m: &Module) -> bool {
    m.units.iter().any(|u| match u {
        Unit::Def(d) => match &d.kind {
            DefKind::Op { body, .. } | DefKind::Fun { body, .. } => contains_selector(body),
            DefKind::Inst { inst, .. } => inst.subst.iter().any(|(_, e)| contains_selector(e)),
        },
        Unit::Assume(_, e, _) | Unit::Theorem(_, e) => contains_selector(e),
        Unit::Instance(i) => i.subst.iter().any(|(_, e)| contains_selector(e)),
        Unit::TheoremFull(t) => matches!(&t.stmt, Statement::Expr(e) if contains_selector(e)),
        _ => false,
    })
}

/// Names referenced by `e` (identifiers, operator names, path components).
fn collect_refs(e: &Expr, out: &mut std::collections::HashSet<String>) {
    use ExprKind::*;
    match &e.kind {
        OpApp { path, name, args } => {
            out.insert(name.clone());
            for (p, a) in path {
                out.insert(p.clone());
                a.iter().for_each(|x| collect_refs(x, out));
            }
            args.iter().for_each(|x| collect_refs(x, out));
        }
        Let(defs, b) => {
            for d in defs {
                if let DefKind::Op { body, .. } | DefKind::Fun { body, .. } = &d.kind {
                    collect_refs(body, out);
                }
            }
            collect_refs(b, out);
        }
        _ => crate::semantic::for_each_child(e, &mut |c| collect_refs(c, out)),
    }
}

/// Rewrite all subexpression-name references in the module set.
pub fn rewrite(ms: &mut ModuleSet) {
    let names: Vec<String> = ms.order.clone();
    let has_thm = |m: &Module| {
        m.units.iter().any(|u| matches!(u, Unit::TheoremFull(t) if t.name.is_some() && matches!(t.stmt, Statement::Expr(_))))
    };
    if !names.iter().any(|n| {
        ms.get(n)
            .map(|m| module_has_paths(m) || has_thm(m))
            .unwrap_or(false)
    }) {
        return;
    }
    let mut rw = Rewriter {
        ms,
        synth: vec![],
        count: 0,
    };
    let mut new_units: HashMap<String, Vec<Unit>> = HashMap::new();
    for n in &names {
        let Some(m) = rw.ms.get(n).cloned() else {
            continue;
        };
        if !module_has_paths(&m) {
            continue;
        }
        let u = rw.units(n, &m.units);
        new_units.insert(n.clone(), u);
    }
    let mut synth = std::mem::take(&mut rw.synth);
    // A named theorem whose statement is an expression can be used like an
    // operator (TLC evaluates its statement): add `T == stmt` for the
    // theorems that are referenced.
    let mut used: std::collections::HashSet<String> = std::collections::HashSet::new();
    for n in &names {
        let Some(m) = new_units
            .get(n)
            .cloned()
            .or_else(|| ms.get(n).map(|m| m.units.clone()))
        else {
            continue;
        };
        for u in &m {
            let mut note = |e: &Expr| collect_refs(e, &mut used);
            match u {
                Unit::Def(d) => match &d.kind {
                    DefKind::Op { body, .. } | DefKind::Fun { body, .. } => note(body),
                    DefKind::Inst { inst, .. } => inst.subst.iter().for_each(|(_, e)| note(e)),
                },
                Unit::Assume(_, e, _) | Unit::Theorem(_, e) => note(e),
                Unit::Instance(i) => i.subst.iter().for_each(|(_, e)| note(e)),
                _ => {}
            }
        }
    }
    for s in &synth {
        if let DefKind::Op { body, .. } = &s.def.kind {
            collect_refs(body, &mut used);
        }
    }
    for n in &names {
        let Some(m) = ms.get(n) else { continue };
        for u in &m.units {
            if let Unit::TheoremFull(t) = u {
                if let (Some(tn), Statement::Expr(e)) = (&t.name, &t.stmt) {
                    if !used.contains(tn) {
                        continue;
                    }
                    let e = new_units
                        .get(n)
                        .and_then(|us| {
                            us.iter().find_map(|x| match x {
                                Unit::TheoremFull(t2) if t2.name == t.name => match &t2.stmt {
                                    Statement::Expr(e2) => Some(e2.clone()),
                                    _ => None,
                                },
                                _ => None,
                            })
                        })
                        .unwrap_or_else(|| e.clone());
                    let def = Rc::new(OpDef {
                        name: tn.clone(),
                        local: false,
                        kind: DefKind::Op {
                            params: vec![],
                            body: e,
                        },
                        span: t.span,
                    });
                    synth.insert(
                        0,
                        Synth {
                            module: n.clone(),
                            after: tn.clone(),
                            def,
                        },
                    );
                }
            }
        }
    }
    if synth.is_empty() {
        return;
    }
    for s in synth {
        let units = new_units.entry(s.module.clone()).or_insert_with(|| {
            ms.get(&s.module)
                .map(|m| m.units.clone())
                .unwrap_or_default()
        });
        let pos = units
            .iter()
            .position(|u| match u {
                Unit::Def(d) => d.name == s.after,
                Unit::TheoremFull(t) => t.name.as_deref() == Some(s.after.as_str()),
                Unit::Assume(Some(n), ..) => *n == s.after,
                _ => false,
            })
            .map(|i| i + 1)
            .unwrap_or(units.len());
        // Keep synthetic definitions after earlier ones for the same head.
        let mut p = pos;
        while p < units.len() {
            match &units[p] {
                Unit::Def(d) if d.name.starts_with(SYNTH_PREFIX) => p += 1,
                _ => break,
            }
        }
        units.insert(p, Unit::Def(s.def));
    }
    // Rebuild modules (nested modules are shared between their parent's units
    // and the module map).
    fn rebuild(
        name: &str,
        ms: &ModuleSet,
        new_units: &HashMap<String, Vec<Unit>>,
        done: &mut HashMap<String, Rc<Module>>,
    ) -> Option<Rc<Module>> {
        if let Some(m) = done.get(name) {
            return Some(m.clone());
        }
        let old = ms.get(name)?.clone();
        let units = new_units
            .get(name)
            .cloned()
            .unwrap_or_else(|| old.units.clone());
        let units = units
            .into_iter()
            .map(|u| match u {
                Unit::Module(inner) => {
                    Unit::Module(rebuild(&inner.name, ms, new_units, done).unwrap_or(inner))
                }
                u => u,
            })
            .collect();
        let m = Rc::new(Module {
            name: old.name.clone(),
            extends: old.extends.clone(),
            units,
            span: old.span,
            file: old.file.clone(),
            let_recursive: old.let_recursive.clone(),
        });
        done.insert(name.to_string(), m.clone());
        Some(m)
    }
    let mut done = HashMap::new();
    for n in &names {
        rebuild(n, ms, &new_units, &mut done);
    }
    if ms.parsed.is_empty() {
        ms.parsed = ms.modules.clone();
    }
    for (n, m) in done {
        ms.modules.insert(n, m);
    }
}

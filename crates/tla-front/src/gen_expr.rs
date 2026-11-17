//! Expressions of SANY's `Generator` (`generateExpression`,
//! `selectorToNode`, `generateLabel`, `processExcept`, ...): builds the
//! semantic-graph nodes of `crate::level` for an expression and reports the
//! errors SANY's generator reports while doing so.

use crate::ast::*;
use crate::generator::{Analyzer, Kind, Scope, Sym};
use crate::level::DefKind as LDK;
use crate::level::*;
use crate::semantic::code;
use std::collections::HashMap;
use std::rc::Rc;

// Selector item kinds (`Generator.NameSel` ...); positive values are `!n`.
const NAME_SEL: i32 = -1;
const NULL_SEL: i32 = -2;
const GG_SEL: i32 = -3;
const LL_SEL: i32 = -4;
const COLON_SEL: i32 = -5;
const AT_SEL: i32 = -6;

/// One item of a selector (`Generator.Selector`).
struct SelItem {
    op: i32,
    name: String,
    /// Location of the item (`opsSTN[i]`).
    loc: String,
    /// The argument list, if any, with its location.
    args: Option<Vec<Expr>>,
    args_loc: String,
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    FindingOpName,
    FollowingLabels,
    FindingSubExpr,
}

fn arg_num(op: i32, arity: usize) -> i32 {
    if op > 0 {
        return if op as usize <= arity { op } else { -1 };
    }
    if op == LL_SEL {
        return if arity > 0 { 1 } else { -1 };
    }
    if op == GG_SEL && arity == 2 {
        return 2;
    }
    -1
}

impl<'a> Analyzer<'a> {
    // ------------------------------------------------------------ helpers

    pub(crate) fn appl_full(
        &mut self,
        op: &str,
        operands: Vec<Option<Id>>,
        ranges: Vec<Id>,
        unbounded: Vec<Id>,
        bounded: Vec<Vec<Id>>,
        tuples: Vec<bool>,
        loc: &str,
    ) -> Id {
        let op = self.g.builtin(op);
        self.g.add(
            NK::OpAppl(Box::new(OpApplData {
                op,
                operands,
                ranges,
                unbounded,
                bounded,
                tuples,
                sub_expression_of: None,
            })),
            "",
            0,
            loc,
        )
    }

    /// Application of a built-in operator (by SANY name).
    pub(crate) fn appl(&mut self, op: &str, operands: Vec<Option<Id>>, loc: &str) -> Id {
        self.appl_full(op, operands, vec![], vec![], vec![], vec![], loc)
    }

    /// Application of the symbol node `op`.
    pub(crate) fn appl_sym(&mut self, op: Id, operands: Vec<Option<Id>>, loc: &str) -> Id {
        self.g.add(
            NK::OpAppl(Box::new(OpApplData {
                op,
                operands,
                ranges: vec![],
                unbounded: vec![],
                bounded: vec![],
                tuples: vec![],
                sub_expression_of: None,
            })),
            "",
            0,
            loc,
        )
    }

    /// Linter: is `e` built from declarations (see `semantic.rs`)?
    pub(crate) fn decl_built(&self, sc: &Scope, e: &Expr) -> bool {
        crate::semantic::built_from_declarations_with(e, &|n| {
            sc.lookup(n).map(|s| {
                matches!(
                    s.kind,
                    Kind::Constant | Kind::Variable | Kind::Param | Kind::Bound
                ) || s.decl_built
            })
        })
    }

    /// `FunctionStack.recursionCheck`.
    fn recursion_check(&mut self, appl: Id) {
        let Some(a) = self.g.opappl(appl) else { return };
        let name = self.g.name(a.op);
        if name.is_empty() {
            return;
        }
        if let Some((_, oan)) = self
            .st
            .functions
            .iter()
            .rev()
            .find(|(n, _)| crate::parser::sany_canonical(n) == &*name)
        {
            let oan = *oan;
            let rfs = self.g.builtin("$RecursiveFcnSpec");
            if let NK::OpAppl(d) = &mut self.g.nodes[oan].kind {
                d.op = rfs;
            }
        }
    }

    /// The kind (infix/prefix/postfix) and the location of the operator
    /// token of an operator application `e`.
    fn op_token(&mut self, sc: &Scope, e: &Expr, args: &[Expr]) -> (&'static str, String) {
        let toks = self.scope_tokens(sc);
        let at = |l: u32, c: u32| toks.partition_point(|t| (t.line, t.col) < (l, c));
        let (kind, i) = if args.len() == 2
            || (args.len() == 1
                && (args[0].span.line, args[0].span.col) == (e.span.line, e.span.col))
        {
            // After the first operand (skipping closing parentheses).
            let mut i = at(args[0].span.end_line, args[0].span.end_col);
            while i < toks.len() && matches!(&toks[i].tok, crate::lexer::Tok::Sym(s) if s == ")") {
                i += 1;
            }
            (if args.len() == 2 { "infix" } else { "postfix" }, i)
        } else {
            ("prefix", at(e.span.line, e.span.col))
        };
        match toks.get(i) {
            Some(t) => (kind, sc.loc(Self::tok_span(t))),
            None => (kind, sc.loc(e.span)),
        }
    }

    /// The spans of the heirs of the ExceptSpec `!c1...cn = v` whose value
    /// has span `v`: `!`, the components, `=` (found by walking the tokens
    /// back from the value).
    fn except_spec_heirs(&mut self, sc: &Scope, v: Span, n: usize) -> Option<Vec<Span>> {
        use crate::lexer::Tok;
        let toks = self.scope_tokens(sc);
        let mut i = toks.partition_point(|t| (t.line, t.col) < (v.line, v.col));
        let sym = |t: &crate::lexer::Token, s: &str| matches!(&t.tok, Tok::Sym(x) if x == s);
        i = i.checked_sub(1)?;
        if !sym(&toks[i], "=") {
            return None;
        }
        let eq = Self::tok_span(&toks[i]);
        let mut comps = vec![];
        for _ in 0..n {
            i = i.checked_sub(1)?;
            let end = Self::tok_span(&toks[i]);
            if sym(&toks[i], "]") {
                let mut depth = 0;
                loop {
                    if sym(&toks[i], "]") {
                        depth += 1;
                    } else if sym(&toks[i], "[") {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    i = i.checked_sub(1)?;
                }
            } else {
                // `.f`
                i = i.checked_sub(1)?;
            }
            comps.push(Self::tok_span(&toks[i]).join(end));
        }
        i = i.checked_sub(1)?;
        if !sym(&toks[i], "!") {
            return None;
        }
        let mut out = vec![Self::tok_span(&toks[i])];
        comps.reverse();
        out.extend(comps);
        out.push(eq);
        Some(out)
    }

    /// `span` extended by the parentheses enclosing it (for operands that
    /// cannot be the argument list of an application).
    pub(crate) fn paren_span(&mut self, sc: &Scope, span: Span) -> Span {
        use crate::lexer::Tok;
        let toks = self.scope_tokens(sc);
        let mut s = span;
        loop {
            let i = toks.partition_point(|t| (t.line, t.col) < (s.line, s.col));
            let j = toks.partition_point(|t| (t.line, t.col) < (s.end_line, s.end_col));
            let open = i > 0 && matches!(&toks[i - 1].tok, Tok::Sym(x) if x == "(");
            let close = j < toks.len() && matches!(&toks[j].tok, Tok::Sym(x) if x == ")");
            if !(open && close) {
                return s;
            }
            s = Self::tok_span(&toks[i - 1]).join(Self::tok_span(&toks[j]));
        }
    }

    fn is_formal_param(&self, id: Id) -> bool {
        matches!(self.g.kind(id), NK::FormalParam)
    }

    // -------------------------------------------------------- expressions

    pub(crate) fn expr_or_lap(&mut self, sc: &mut Scope, e: &Expr, _allow_lap: bool) -> Id {
        self.expr(sc, e)
    }

    pub(crate) fn exprs(&mut self, sc: &mut Scope, es: &[Expr]) -> Vec<Option<Id>> {
        es.iter().map(|e| Some(self.expr(sc, e))).collect()
    }

    /// Is the And/Or `e` a bulleted list (`$ConjList`/`$DisjList`)?
    fn is_bullet_list(&mut self, sc: &Scope, e: &Expr, items: &[Expr], conj: bool) -> bool {
        if items.len() == 2 && (items[0].span.line, items[0].span.col) == (e.span.line, e.span.col)
        {
            return false;
        }
        let toks = self.scope_tokens(sc);
        let i = toks.partition_point(|t| (t.line, t.col) < (e.span.line, e.span.col));
        match toks.get(i) {
            Some(t) if (t.line, t.col) == (e.span.line, e.span.col) => match &t.tok {
                crate::lexer::Tok::Sym(s) => {
                    if conj {
                        s == "/\\"
                    } else {
                        s == "\\/"
                    }
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// `generateExpression`.
    pub(crate) fn expr(&mut self, sc: &mut Scope, e: &Expr) -> Id {
        let loc = sc.loc(e.span);
        match &e.kind {
            ExprKind::Num(n) => {
                let id = self.g.add(NK::Numeral, "", 0, &loc);
                self.g.x.lits.insert(id, Lit::Num(n.clone()));
                id
            }
            ExprKind::Decimal(a, b) => {
                let id = self.g.add(NK::Decimal, "", 0, &loc);
                self.g.x.lits.insert(id, Lit::Dec(a.clone(), b.clone()));
                id
            }
            ExprKind::Str(v) => {
                let id = self.g.add(NK::Str, "", 0, &loc);
                self.g.x.lits.insert(id, Lit::Str(v.clone()));
                id
            }
            ExprKind::Bool(b) => {
                let op = self.g.builtin(if *b { "TRUE" } else { "FALSE" });
                self.appl_sym(op, vec![], &loc)
            }
            ExprKind::OpApp { .. } => {
                let r = self.selector_expr(sc, e, 0, false, false);
                if matches!(self.g.kind(r), NK::OpAppl(_)) {
                    self.recursion_check(r);
                }
                r
            }
            ExprKind::Op { name, args } => {
                let op = sc.lookup(name).map(|s| s.node);
                let Some(op) = op else {
                    // GenID.finalAppend and generateExpression's
                    // "Couldn't resolve ... operator symbol" (4004 twice).
                    let (kind, tok) = self.op_token(sc, e, args);
                    self.err(
                        code::SUSPECTED_UNREACHABLE_CHECK,
                        &tok,
                        format!(
                            "Could not find declaration or definition of symbol '{}'.",
                            name
                        ),
                    );
                    self.err(
                        code::SUSPECTED_UNREACHABLE_CHECK,
                        &loc,
                        format!("Couldn't resolve {} operator symbol `{}'.", kind, name),
                    );
                    return self.g.null;
                };
                let xs = self.exprs(sc, args);
                self.appl_sym(op, xs, &loc)
            }
            ExprKind::And(v) | ExprKind::Or(v) => {
                let conj = matches!(e.kind, ExprKind::And(_));
                let bullet = self.is_bullet_list(sc, e, v, conj);
                let xs = self.exprs(sc, v);
                let op = match (conj, bullet) {
                    (true, true) => "$ConjList",
                    (false, true) => "$DisjList",
                    (true, false) => "\\land",
                    (false, false) => "\\lor",
                };
                if !bullet && xs.len() != 2 {
                    // n-ary infix (should not happen): nest to the left.
                    let mut acc = xs[0];
                    for x in &xs[1..] {
                        acc = Some(self.appl(op, vec![acc, *x], &loc));
                    }
                    return acc.unwrap_or(self.g.null);
                }
                self.appl(op, xs, &loc)
            }
            ExprKind::Not(a) => {
                let x = self.expr(sc, a);
                self.appl("\\lnot", vec![Some(x)], &loc)
            }
            ExprKind::Implies(a, b) => {
                let xs = self.exprs(sc, &[a.clone(), b.clone()]);
                self.appl("=>", xs, &loc)
            }
            ExprKind::Equiv(a, b) => {
                let xs = self.exprs(sc, &[a.clone(), b.clone()]);
                self.appl("\\equiv", xs, &loc)
            }
            ExprKind::If(c, a, b) => {
                let xs = self.exprs(sc, &[c.clone(), a.clone(), b.clone()]);
                self.appl("$IfThenElse", xs, &loc)
            }
            ExprKind::Case(arms, other) => {
                let mut pairs = vec![];
                // The $Pair nodes have the location of the case arm
                // (`p -> e`, `OTHER -> e`), including parentheses.
                for (c, v) in arms {
                    let x = self.expr(sc, c);
                    let y = self.expr(sc, v);
                    let (cs, vs) = (self.paren_span(sc, c.span), self.paren_span(sc, v.span));
                    let l = sc.loc(cs.join(vs));
                    pairs.push(Some(self.appl("$Pair", vec![Some(x), Some(y)], &l)));
                }
                if let Some(o) = other {
                    let y = self.expr(sc, o);
                    let os = self.paren_span(sc, o.span);
                    let toks = self.scope_tokens(sc);
                    let i = toks.partition_point(|t| (t.line, t.col) < (os.line, os.col));
                    let start = if i >= 2 && toks[i - 2].image == "OTHER" {
                        Self::tok_span(&toks[i - 2])
                    } else {
                        os
                    };
                    let l = sc.loc(start.join(os));
                    pairs.push(Some(self.appl("$Pair", vec![None, Some(y)], &l)));
                }
                self.appl("$Case", pairs, &loc)
            }
            ExprKind::Let(defs, body) => self.let_in(sc, e, defs, body),
            ExprKind::Forall(bs, body) | ExprKind::Exists(bs, body) => {
                let forall = matches!(e.kind, ExprKind::Forall(..));
                let base = sc.locals.len();
                let bounded = bs.iter().any(|b| b.set.is_some());
                let r = if bounded {
                    let (ranges, bvars, tuples, flat) = self.quant_bounds(sc, bs, e.span);
                    self.push_formal_params(flat);
                    let x = self.expr(sc, body);
                    self.pop_formal_params();
                    let op = if forall {
                        "$BoundedForall"
                    } else {
                        "$BoundedExists"
                    };
                    self.appl_full(op, vec![Some(x)], ranges, vec![], bvars, tuples, &loc)
                } else {
                    let mut flat = vec![];
                    for b in bs {
                        for n in b.names() {
                            flat.push(self.bind(sc, &n, e.span));
                        }
                    }
                    self.push_formal_params(flat.clone());
                    let x = self.expr(sc, body);
                    self.pop_formal_params();
                    let op = if forall {
                        "$UnboundedForall"
                    } else {
                        "$UnboundedExists"
                    };
                    self.appl_full(op, vec![Some(x)], vec![], flat, vec![], vec![], &loc)
                };
                sc.locals.truncate(base);
                r
            }
            ExprKind::TemporalForall(ids, body) | ExprKind::TemporalExists(ids, body) => {
                let base = sc.locals.len();
                let mut flat = vec![];
                for n in ids {
                    flat.push(self.bind(sc, n, e.span));
                }
                self.push_formal_params(flat.clone());
                let x = self.expr(sc, body);
                self.pop_formal_params();
                sc.locals.truncate(base);
                let op = if matches!(e.kind, ExprKind::TemporalForall(..)) {
                    "$TemporalForall"
                } else {
                    "$TemporalExists"
                };
                self.appl_full(op, vec![Some(x)], vec![], flat, vec![], vec![], &loc)
            }
            ExprKind::Choose(b, body) => {
                let base = sc.locals.len();
                let r = if let Some(s) = &b.set {
                    let range = self.expr(sc, s);
                    let mut v = vec![];
                    for n in b.names() {
                        v.push(self.bind(sc, &n, e.span));
                    }
                    self.push_formal_params(v.clone());
                    let x = self.expr(sc, body);
                    self.pop_formal_params();
                    let tuple = matches!(b.pat, BoundPat::Tuple(_));
                    self.appl_full(
                        "$BoundedChoose",
                        vec![Some(x)],
                        vec![range],
                        vec![],
                        vec![v],
                        vec![tuple],
                        &loc,
                    )
                } else {
                    let mut v = vec![];
                    if matches!(b.pat, BoundPat::Tuple(_)) {
                        for n in b.names() {
                            v.push(self.bind(sc, &n, e.span));
                        }
                    } else {
                        // processChoose gives the bound identifier the
                        // location of the CHOOSE keyword (`children[0]`).
                        let kw = self.first_token(sc, e.span).as_ref().map(Self::tok_span);
                        for n in b.names() {
                            let l = sc.loc(kw.unwrap_or(e.span));
                            v.push(self.bind_at(sc, &n, l));
                        }
                    }
                    self.push_formal_params(v.clone());
                    let x = self.expr(sc, body);
                    self.pop_formal_params();
                    self.appl_full(
                        "$UnboundedChoose",
                        vec![Some(x)],
                        vec![],
                        v,
                        vec![],
                        vec![],
                        &loc,
                    )
                };
                sc.locals.truncate(base);
                r
            }
            ExprKind::SetEnum(v) => {
                let xs = self.exprs(sc, v);
                self.appl("$SetEnumerate", xs, &loc)
            }
            ExprKind::Tuple(v) => {
                let xs = self.exprs(sc, v);
                self.appl("$Tuple", xs, &loc)
            }
            ExprKind::Times(v) => {
                let xs = self.exprs(sc, v);
                self.appl("$CartesianProd", xs, &loc)
            }
            ExprKind::SetFilter(b, p) => {
                let base = sc.locals.len();
                let range = match &b.set {
                    Some(s) => self.expr(sc, s),
                    None => self.g.null,
                };
                let mut v = vec![];
                for n in b.names() {
                    v.push(self.bind(sc, &n, e.span));
                }
                self.push_formal_params(v.clone());
                let x = self.expr(sc, p);
                self.pop_formal_params();
                sc.locals.truncate(base);
                let tuple = matches!(b.pat, BoundPat::Tuple(_));
                self.appl_full(
                    "$SubsetOf",
                    vec![Some(x)],
                    vec![range],
                    vec![],
                    vec![v],
                    vec![tuple],
                    &loc,
                )
            }
            ExprKind::SetMap(body, bs) | ExprKind::FunDef(bs, body) => {
                let base = sc.locals.len();
                let (ranges, bvars, tuples, flat) = self.quant_bounds(sc, bs, e.span);
                self.push_formal_params(flat);
                let x = self.expr(sc, body);
                self.pop_formal_params();
                sc.locals.truncate(base);
                let op = if matches!(e.kind, ExprKind::SetMap(..)) {
                    "$SetOfAll"
                } else {
                    "$FcnConstructor"
                };
                self.appl_full(op, vec![Some(x)], ranges, vec![], bvars, tuples, &loc)
            }
            ExprKind::FunSet(a, b) => {
                let xs = self.exprs(sc, &[a.clone(), b.clone()]);
                self.appl("$SetOfFcns", xs, &loc)
            }
            ExprKind::FunApp(f, args) => {
                let fx = self.expr(sc, f);
                if matches!(self.g.kind(fx), NK::OpAppl(_)) {
                    self.recursion_check(fx);
                }
                let a = if args.len() == 1 {
                    self.expr(sc, &args[0])
                } else {
                    let xs = self.exprs(sc, args);
                    self.appl("$Tuple", xs, &loc)
                };
                self.appl("$FcnApply", vec![Some(fx), Some(a)], &loc)
            }
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => {
                let mut pairs = vec![];
                for (n, v) in fs {
                    let fsp = self.field_span(sc, e.span, v.span, n);
                    let fl = sc.loc(fsp);
                    let s = self.g.add(NK::Str, "", 0, &fl);
                    self.g.x.lits.insert(s, Lit::Str(n.clone()));
                    let x = self.expr(sc, v);
                    let vs = self.paren_span(sc, v.span);
                    let pl = sc.loc(fsp.join(vs));
                    pairs.push(Some(self.appl("$Pair", vec![Some(s), Some(x)], &pl)));
                }
                let op = if matches!(e.kind, ExprKind::Record(_)) {
                    "$RcdConstructor"
                } else {
                    "$SetOfRcds"
                };
                self.appl(op, pairs, &loc)
            }
            ExprKind::Field(r, fname) => {
                let x = self.expr(sc, r);
                // The StringNode is the field-name token (`children[2]`).
                let fl = match self.last_token(sc, e.span).as_ref() {
                    Some(t) => sc.loc(Self::tok_span(t)),
                    None => loc.clone(),
                };
                let s = self.g.add(NK::Str, "", 0, &fl);
                self.g.x.lits.insert(s, Lit::Str(fname.clone()));
                self.appl("$RcdSelect", vec![Some(x), Some(s)], &loc)
            }
            ExprKind::Except(f, upds) => {
                let first = self.expr(sc, f);
                let exc = self.appl("$Except", vec![Some(first)], &loc);
                for (path, v) in upds {
                    // The heirs of the ExceptSpec syntax node: `!`, the
                    // components, `=`, the value.
                    let vsp = self.paren_span(sc, v.span);
                    let heirs = self.except_spec_heirs(sc, vsp, path.len());
                    let spec_loc = match &heirs {
                        Some(h) => sc.loc(h[0].join(vsp)),
                        None => loc.clone(),
                    };
                    let heir_loc = |sc: &Scope, i: usize| match &heirs {
                        Some(h) if i < h.len() => sc.loc(h[i]),
                        Some(_) => sc.loc(vsp),
                        None => loc.clone(),
                    };
                    let mut comps = vec![];
                    for (k, p) in path.iter().enumerate() {
                        match p {
                            ExceptPathElem::Field(fname) => {
                                // `new StringNode(subSyntaxTreeNode[1])`: the
                                // field name after the dot.
                                let fl = match &heirs {
                                    Some(h) => {
                                        let c = h[1 + k];
                                        match self.last_token(sc, c).as_ref() {
                                            Some(t) => sc.loc(Self::tok_span(t)),
                                            None => sc.loc(c),
                                        }
                                    }
                                    None => loc.clone(),
                                };
                                let sn = self.g.add(NK::Str, "", 0, &fl);
                                self.g.x.lits.insert(sn, Lit::Str(fname.clone()));
                                comps.push(Some(sn));
                            }
                            ExceptPathElem::Index(ix) => {
                                if ix.len() == 1 {
                                    comps.push(Some(self.expr(sc, &ix[0])));
                                } else {
                                    let xs = self.exprs(sc, ix);
                                    // SANY uses `syntaxTreeNode[2 * excCompIx + 1]`.
                                    let tl = heir_loc(sc, 2 * k + 1);
                                    comps.push(Some(self.appl("$Tuple", xs, &tl)));
                                }
                            }
                        }
                    }
                    let seq = self.appl("$Seq", comps, &spec_loc);
                    let pair = self.appl("$Pair", vec![Some(seq)], &spec_loc);
                    self.st.exc_stack.push((exc, pair));
                    let rhs = self.expr(sc, v);
                    self.st.exc_stack.pop();
                    if let NK::OpAppl(d) = &mut self.g.nodes[pair].kind {
                        d.operands.push(Some(rhs));
                    }
                    if let NK::OpAppl(d) = &mut self.g.nodes[exc].kind {
                        d.operands.push(Some(pair));
                    }
                }
                exc
            }
            ExprKind::At => match self.st.exc_stack.last() {
                Some(&(except, comp)) => {
                    // `new AtNode(er, ecr)` has the syntax node of the $Pair.
                    let pl = self.g.nodes[comp].loc.clone();
                    self.g.add(NK::At { except, comp }, "", 0, &pl)
                }
                None => {
                    self.err(
                        code::FUNCTION_EXCEPT_AT_USED_WHERE_UNDEFINED,
                        &loc,
                        "@ used where its meaning is not defined.",
                    );
                    self.g.null
                }
            },
            ExprKind::Prime(a) => {
                let x = self.expr(sc, a);
                self.appl("'", vec![Some(x)], &loc)
            }
            ExprKind::Unchanged(a) => {
                let x = self.expr(sc, a);
                self.appl("UNCHANGED", vec![Some(x)], &loc)
            }
            ExprKind::Enabled(a) => {
                let x = self.expr(sc, a);
                self.appl("ENABLED", vec![Some(x)], &loc)
            }
            ExprKind::BoxAction(a, v) | ExprKind::AngleAction(a, v) => {
                let xs = self.exprs(sc, &[a.clone(), v.clone()]);
                let op = if matches!(e.kind, ExprKind::BoxAction(..)) {
                    "$SquareAct"
                } else {
                    "$AngleAct"
                };
                self.appl(op, xs, &loc)
            }
            ExprKind::Always(a) => {
                let x = self.expr(sc, a);
                self.appl("[]", vec![Some(x)], &loc)
            }
            ExprKind::Eventually(a) => {
                let x = self.expr(sc, a);
                self.appl("<>", vec![Some(x)], &loc)
            }
            ExprKind::LeadsTo(a, b) => {
                let xs = self.exprs(sc, &[a.clone(), b.clone()]);
                self.appl("~>", xs, &loc)
            }
            ExprKind::WhilePlus(a, b) => {
                let xs = self.exprs(sc, &[a.clone(), b.clone()]);
                self.appl("-+->", xs, &loc)
            }
            ExprKind::Cdot(a, b) => {
                let xs = self.exprs(sc, &[a.clone(), b.clone()]);
                self.appl("\\cdot", xs, &loc)
            }
            ExprKind::WF(v, a) | ExprKind::SF(v, a) => {
                let xs = self.exprs(sc, &[v.clone(), a.clone()]);
                let op = if matches!(e.kind, ExprKind::WF(..)) {
                    "$WF"
                } else {
                    "$SF"
                };
                self.appl(op, xs, &loc)
            }
            ExprKind::Lambda(..) => {
                self.err(
                    code::LAMBDA_GIVEN_WHERE_EXPRESSION_REQUIRED,
                    &loc,
                    "LAMBDA expression used where an expression is required.",
                );
                self.g.null
            }
            ExprKind::Label(name, body) => self.label(sc, e, name, LabelBody::Expr(body)),
        }
    }

    /// `processLetIn`.
    fn let_in(&mut self, sc: &mut Scope, e: &Expr, defs: &[Rc<OpDef>], body: &Expr) -> Id {
        let loc = sc.loc(e.span);
        let base = sc.locals.len();
        self.st.cur_level += 1;
        let lvl = self.st.cur_level;
        if self.st.unresolved_cnt.len() <= lvl {
            self.st.unresolved_cnt.resize(lvl + 1, 0);
        }
        self.st.unresolved_cnt[lvl] = 0;
        let recs: Vec<LetRecursive> = self
            .st
            .let_recursive
            .iter()
            .filter(|r| (r.line, r.col) == (e.span.line, e.span.col))
            .cloned()
            .collect();
        let mut lo = (vec![], vec![]);
        for (i, d) in defs.iter().enumerate() {
            for r in recs.iter().filter(|r| r.before == i) {
                self.process_recursive(sc, &r.decls, false);
            }
            self.definition_in(sc, d, false, Some(&mut lo));
        }
        for r in recs.iter().filter(|r| r.before >= defs.len()) {
            self.process_recursive(sc, &r.decls, false);
        }
        self.check_undefined_recursive(sc);
        self.st.cur_level -= 1;
        let mut ctx = HashMap::new();
        for (n, s) in &sc.locals[base..] {
            ctx.insert(crate::parser::sany_canonical(n).to_string(), s.node);
            ctx.insert(n.clone(), s.node);
        }
        let b = self.expr(sc, body);
        sc.locals.truncate(base);
        self.g.add(
            NK::LetIn {
                defs: lo.0,
                insts: lo.1,
                body: b,
                ctx: Rc::new(ctx),
            },
            "",
            0,
            &loc,
        )
    }

    // ----------------------------------------------------------- labels

    /// `generateLabel` (for a labeled expression or ASSUME/PROVE).
    pub(crate) fn label(&mut self, sc: &mut Scope, e: &Expr, name: &str, body: LabelBody) -> Id {
        let loc = sc.loc(e.span);
        self.label_at(sc, e.span, &loc, name, body)
    }

    pub(crate) fn label_at(
        &mut self,
        sc: &mut Scope,
        span: Span,
        loc: &str,
        name: &str,
        body: LabelBody,
    ) -> Id {
        if !self.in_opdef() {
            self.err(
                code::LABEL_NOT_IN_DEFINITION_OR_PROOF_STEP,
                loc,
                "Label not in definition or proof step.",
            );
            return self.g.null;
        }
        if self.no_labels_allowed() {
            self.err(
                code::LABEL_NOT_ALLOWED_IN_NESTED_ASSUME_PROVE_WITH_NEW,
                loc,
                "Label not allowed within scope of declaration in nested ASSUME/PROVE.",
            );
            return self.g.null;
        }
        if !self.st.exc_stack.is_empty() {
            self.err(
                code::LABEL_NOT_ALLOWED_IN_FUNCTION_EXCEPT,
                loc,
                "Labels inside EXCEPT clauses are not yet implemented.",
            );
            return self.g.null;
        }
        self.push_ls();
        let (b, is_ap) = match body {
            LabelBody::Expr(x) => (self.expr(sc, x), false),
            LabelBody::AP(ap) => (self.assume_prove_inner(sc, ap), true),
        };
        let ht = self.pop_ls();
        let (lname, pnames) = match name.find('(') {
            Some(i) => (
                name[..i].to_string(),
                name[i + 1..name.len() - 1]
                    .split(',')
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
                    .collect::<Vec<_>>(),
            ),
            None => (name.to_string(), vec![]),
        };
        let mut params = vec![];
        for p in &pnames {
            match sc.lookup(p).map(|s| s.node) {
                Some(n) if self.is_formal_param(n) => params.push(n),
                _ => {
                    let ploc = self.ident_loc(sc, span, p);
                    self.err(
                        code::LABEL_PARAMETER_UNNECESSARY,
                        &ploc,
                        format!("Illegal parameter {} of label `{}'.", p, lname),
                    );
                    params.push(self.g.add(NK::FormalParam, p, 0, &ploc));
                }
            }
        }
        let node = self.g.add(
            NK::Label(Box::new(LabelData {
                params: params.clone(),
                body: b,
                goal: self.st.current_goal,
                goal_clause: self.st.current_goal_clause,
                is_ap,
                labels: ht.map(Rc::new),
            })),
            &lname,
            params.len() as i32,
            loc,
        );
        // formalParamsEqual
        let mut set: Vec<Id> = vec![];
        for (i, &p) in params.iter().enumerate() {
            if set.contains(&p) {
                self.err(
                    code::LABEL_PARAMETER_REPETITION,
                    loc,
                    format!(
                        "Repeated formal parameter {} \nin label `{}'.",
                        pnames[i], lname
                    ),
                );
            } else {
                set.push(p);
            }
        }
        let seq: Vec<Vec<Id>> = self.st.ls_params.last().cloned().unwrap_or_default();
        for ops in seq {
            for p in ops {
                if let Some(i) = set.iter().position(|x| *x == p) {
                    set.remove(i);
                } else {
                    let pn = self.g.name(p);
                    self.err(
                        code::LABEL_PARAMETER_MISSING,
                        loc,
                        format!("Label {} must contain formal parameter `{}'.", lname, pn),
                    );
                }
            }
        }
        if !set.is_empty() {
            let mut res = format!("Label {} declares extra parameter(s)  ", lname);
            for p in set {
                res.push_str(&format!("{}  ", self.g.name(p)));
            }
            self.err(code::LABEL_PARAMETER_UNNECESSARY, loc, res);
        }
        // addLabelNodeToSet
        let top = self.st.ls_labels.last_mut().unwrap();
        let ht = top.get_or_insert_with(HashMap::new);
        if ht.contains_key(&lname) {
            self.err(
                code::LABEL_REDEFINITION,
                loc,
                format!("Duplicate label `{}'.", lname),
            );
        } else {
            ht.insert(lname, node);
        }
        node
    }

    // ------------------------------------------------- operator arguments

    /// `generateExprOrOpArg`.
    fn expr_or_op_arg(
        &mut self,
        sc: &mut Scope,
        main_op: Id,
        pos: usize,
        arg: &Expr,
        main_loc: &str,
    ) -> Id {
        let expected = match self.g.kind(main_op) {
            NK::OpDef(d) if matches!(d.kind, LDK::UserDefined | LDK::ModuleInstance) => {
                match d.params.get(pos) {
                    None => return self.g.null,
                    Some(&p) => self.g.arity(p).max(0) as usize,
                }
            }
            _ => 0,
        };
        if expected == 0 {
            return self.expr(sc, arg);
        }
        match &arg.kind {
            ExprKind::Lambda(ps, body) => {
                let lam = self.lambda(sc, arg, ps, body);
                let ar = ps.len();
                if ar == expected {
                    let l = sc.loc(arg.span);
                    self.g.add(NK::OpArg { op: lam }, "", ar as i32, &l)
                } else {
                    let mn = self.g.name(main_op);
                    self.err(
                        code::LAMBDA_OPERATOR_ARGUMENT_HAS_INCORRECT_ARITY,
                        main_loc,
                        format!(
                            "Lambda expression with arity {} used as argument {} of operator `{}', \nbut an operator of arity {} is required.",
                            ar,
                            pos + 1,
                            mn,
                            expected
                        ),
                    );
                    self.g.null
                }
            }
            ExprKind::OpApp { args, .. } if args.is_empty() => {
                self.selector_expr(sc, arg, expected as i32, false, false)
            }
            _ => {
                let l = sc.loc(arg.span);
                let mn = self.g.name(main_op);
                self.err(
                    code::HIGHER_ORDER_OPERATOR_REQUIRED_BUT_EXPRESSION_GIVEN,
                    &l,
                    format!(
                        "An expression appears as argument number {} (counting from 1) to operator '{}', in a position an operator is required.",
                        pos + 1,
                        mn
                    ),
                );
                self.g.null
            }
        }
    }

    /// `generateLambda`.
    fn lambda(&mut self, sc: &mut Scope, e: &Expr, ps: &[String], body: &Expr) -> Id {
        let base = sc.locals.len();
        let mut params = vec![];
        for p in ps {
            params.push(self.bind(sc, p, e.span));
        }
        self.push_formal_params(params.clone());
        let b = self.expr(sc, body);
        self.pop_formal_params();
        sc.locals.truncate(base);
        let loc = sc.loc(e.span);
        let mut od = OpDefData::new(LDK::UserDefined, params.clone(), Some(b));
        od.module = Some(sc.mod_id);
        self.g
            .add(NK::OpDef(Box::new(od)), "LAMBDA", ps.len() as i32, &loc)
    }

    /// The expression substituted for a declaration of arity `arity > 0`
    /// (`generateOpArg`).
    pub(crate) fn subst_op_arg(
        &mut self,
        sc: &mut Scope,
        e: &Expr,
        arity: usize,
        name: &str,
    ) -> Id {
        match &e.kind {
            ExprKind::Lambda(ps, body) => {
                let lam = self.lambda(sc, e, ps, body);
                let l = sc.loc(e.span);
                if ps.len() != arity {
                    self.err(
                        code::INSTANCE_SUBSTITUTION_OPERATOR_CONSTANT_INCORRECT_ARITY,
                        &l,
                        format!("An operator must be substituted for symbol '{}', and it must have arity {}.", name, arity),
                    );
                }
                self.g.add(NK::OpArg { op: lam }, "", ps.len() as i32, &l)
            }
            ExprKind::OpApp { args, .. } if args.is_empty() => {
                self.selector_expr(sc, e, arity as i32, false, false)
            }
            _ => {
                let l = sc.loc(e.span);
                self.err(
                    code::INSTANCE_SUBSTITUTION_OPERATOR_CONSTANT_INCORRECT_ARITY,
                    &l,
                    format!("An operator must be substituted for symbol '{}', and it must have arity {}.", name, arity),
                );
                self.expr(sc, e);
                self.g.null
            }
        }
    }

    // --------------------------------------------------------- selectors

    /// The selector items of a general identifier / operator application,
    /// with their locations (recovered from the tokens).
    fn sel_items(&mut self, sc: &Scope, e: &Expr) -> Vec<SelItem> {
        let ExprKind::OpApp { path, name, args } = &e.kind else {
            return vec![];
        };
        let mut comps: Vec<(String, Option<Vec<Expr>>)> = path
            .iter()
            .map(|(n, a)| {
                (
                    n.clone(),
                    if a.is_empty() && n != "()" {
                        None
                    } else {
                        Some(a.clone())
                    },
                )
            })
            .collect();
        comps.push((
            name.clone(),
            if args.is_empty() && name != "()" {
                None
            } else {
                Some(args.clone())
            },
        ));
        // Token ranges of the components: split at `!` at depth 0.
        let toks = self.scope_tokens(sc);
        let start = toks.partition_point(|t| (t.line, t.col) < (e.span.line, e.span.col));
        let mut ranges: Vec<(usize, usize)> = vec![];
        let mut depth = 0i32;
        let mut cs = start;
        let mut i = start;
        while i < toks.len() {
            let t = &toks[i];
            if (t.end_line, t.end_col) > (e.span.end_line, e.span.end_col) {
                break;
            }
            if let crate::lexer::Tok::Sym(s) = &t.tok {
                match s.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    "!" if depth == 0 => {
                        ranges.push((cs, i));
                        cs = i + 1;
                    }
                    _ => {}
                }
            }
            i += 1;
        }
        ranges.push((cs, i));
        let tspan = |a: usize, b: usize| -> Span {
            if a >= b || b > toks.len() {
                return e.span;
            }
            Span {
                line: toks[a].line,
                col: toks[a].col,
                end_line: toks[b - 1].end_line,
                end_col: toks[b - 1].end_col,
            }
        };
        let mut out = vec![];
        for (k, (n, a)) in comps.into_iter().enumerate() {
            let (rs, re) = ranges.get(k).copied().unwrap_or((start, start));
            let op = match n.as_str() {
                "()" => NULL_SEL,
                "<<" => LL_SEL,
                ">>" => GG_SEL,
                ":" => COLON_SEL,
                "@" => AT_SEL,
                s if !s.is_empty() && s.chars().all(|c| c.is_ascii_digit()) => {
                    s.parse().unwrap_or(1)
                }
                _ => NAME_SEL,
            };
            // Name token / argument list.
            let (nloc, aloc) = if op == NULL_SEL {
                let l = sc.loc(tspan(rs, re));
                (l.clone(), l)
            } else {
                // The arguments start at the first `(` at depth 0 after the
                // name token.
                let mut p = rs + 1;
                while p < re {
                    if matches!(&toks[p].tok, crate::lexer::Tok::Sym(s) if s == "(") {
                        break;
                    }
                    p += 1;
                }
                let name_end = if p < re { p } else { re };
                (
                    sc.loc(tspan(rs, name_end.max(rs + 1).min(re.max(rs + 1)))),
                    sc.loc(tspan(p.min(re), re)),
                )
            };
            out.push(SelItem {
                op,
                name: n,
                loc: nloc,
                args: a,
                args_loc: aloc,
            });
        }
        out
    }

    /// Resolve a (possibly compound) name in the current scope or a LET
    /// context. Returns the symbol node.
    fn resolve_name(
        &self,
        sc: &Scope,
        n: &str,
        let_ctx: Option<&Rc<HashMap<String, Id>>>,
    ) -> Option<Id> {
        match let_ctx {
            Some(c) => c.get(n).copied(),
            None => sc.lookup(n).map(|s: &Sym| s.node),
        }
    }

    fn sel_err(&mut self, loc: &str, msg: String) -> Id {
        self.err(code::UNSUPPORTED_LANGUAGE_FEATURE, loc, msg);
        self.g.null
    }

    fn item_str(it: &SelItem) -> String {
        if it.op > 0 {
            format!("argument selector {}", it.op)
        } else if it.op == NULL_SEL {
            "!(...)".into()
        } else {
            it.name.clone()
        }
    }

    /// `selectorToNode` for the general identifier / operator application `e`.
    pub(crate) fn selector_expr(
        &mut self,
        sc: &mut Scope,
        e: &Expr,
        expected_arity: i32,
        is_fact: bool,
        is_def: bool,
    ) -> Id {
        let sel = self.sel_items(sc, e);
        if sel.is_empty() {
            return self.expr(sc, e);
        }
        let sel_loc = sc.loc(e.span);
        let n = sel.len();
        let mut subst_prefix: Vec<Id> = vec![];
        let mut params: Vec<Id> = vec![];
        let mut all_args: Vec<Option<Id>> = vec![];
        let mut cur_name: Option<String> = None;
        let mut cur_name_loc: Option<String> = None;
        let mut cur: Option<Id> = None;
        let mut idx = 0usize;
        let mut mode = Mode::FindingOpName;
        let mut prev_mode: Option<Mode> = None;
        let mut let_ctx: Option<Rc<HashMap<String, Id>>> = None;
        let mut op_def_arity_found = 0usize;
        let mut op_def_args: Vec<Option<Id>> = vec![];
        let mut first_finding = true;
        let mut sub_expr_of: Option<Id> = None;
        let mut in_ap_suffices = false;
        let extend = |a: &Option<String>, b: &str| -> String {
            match a {
                None => b.to_string(),
                Some(a) => {
                    // "line L, col C to line L2, col C2 of module M"
                    let ai = a.find(" to ").unwrap_or(a.len());
                    let bi = b.find(" to ").unwrap_or(0);
                    format!("{}{}", &a[..ai], &b[bi..])
                }
            }
        };
        while idx < n {
            if ((sel[idx].op != NAME_SEL && sel[idx].op != NULL_SEL) || expected_arity != 0)
                && sel[idx].args.is_some()
            {
                let s = Self::item_str(&sel[idx]);
                let l = sel[idx].loc.clone();
                return self.sel_err(&l, format!("Selector `{}' should not have argument(s).", s));
            }
            match mode {
                Mode::FindingOpName => {
                    let mut new_sym: Option<Id> = None;
                    let mut temp_args: Vec<Expr> = vec![];
                    let mut new_name: Option<String> = None;
                    while new_sym.is_none() && idx < n {
                        new_name = if sel[idx].op == NAME_SEL {
                            Some(match &cur_name {
                                None => sel[idx].name.clone(),
                                Some(c) => format!("{}!{}", c, sel[idx].name),
                            })
                        } else {
                            None
                        };
                        if cur_name.is_none() && sel[idx].op != NAME_SEL {
                            let l = sel[idx].loc.clone();
                            let nm = sel[idx].name.clone();
                            return self.sel_err(
                                &l,
                                format!("Need name or step number here, not `{}'.", nm),
                            );
                        }
                        if let Some(nn) = &new_name {
                            new_sym = self.resolve_name(sc, nn, let_ctx.as_ref());
                        }
                        if new_sym.is_none() {
                            if new_name.is_some() {
                                cur_name_loc = Some(extend(&cur_name_loc, &sel[idx].loc));
                                cur_name = new_name.clone();
                            }
                            if let Some(a) = &sel[idx].args {
                                temp_args.extend(a.iter().cloned());
                            }
                            idx += 1;
                        }
                    }
                    let Some(sym) = new_sym else {
                        let l = cur_name_loc.clone().unwrap_or(sel_loc.clone());
                        let cn = cur_name.clone().unwrap_or_default();
                        self.err(
                            code::SYMBOL_UNDEFINED,
                            &l,
                            format!("Unknown operator: `{}'.", cn),
                        );
                        return self.g.null;
                    };
                    cur = Some(sym);
                    cur_name_loc = Some(extend(&cur_name_loc, &sel[idx].loc));
                    cur_name = new_name;
                    let cname = cur_name.clone().unwrap_or_default();
                    let k = self.g.kind(sym).clone();
                    let is_decl_like = match &k {
                        NK::Decl(_) | NK::FormalParam => true,
                        NK::OpDef(d) => matches!(d.kind, LDK::BuiltIn | LDK::NumberedProofStep),
                        _ => false,
                    };
                    if is_decl_like && n != 1 {
                        let l = sel[idx].loc.clone();
                        return self
                            .sel_err(&l, format!("Cannot take subexpression of `{}'.", cname));
                    }
                    let node_arity = self.g.arity(sym).max(0) as usize;
                    if expected_arity == 0 {
                        if let Some(a) = &sel[idx].args {
                            temp_args.extend(a.iter().cloned());
                        }
                        if op_def_arity_found + temp_args.len() != node_arity {
                            let l = if sel[idx].args.is_none() {
                                sel_loc.clone()
                            } else {
                                sel[idx].args_loc.clone()
                            };
                            self.err(
                                code::OPERATOR_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS,
                                &l,
                                format!(
                                    "The operator {} requires {} arguments.",
                                    cname,
                                    node_arity as i64 - op_def_arity_found as i64
                                ),
                            );
                            return self.g.null;
                        }
                        let iloc = sel[idx].loc.clone();
                        for (i, a) in temp_args.iter().enumerate() {
                            let x = self.expr_or_op_arg(sc, sym, i + op_def_arity_found, a, &iloc);
                            op_def_args.push(Some(x));
                        }
                    }
                    op_def_arity_found = node_arity;
                    let is_mod_inst = matches!(&k, NK::OpDef(d) if d.kind == LDK::ModuleInstance);
                    if is_mod_inst {
                        if idx == n - 1 && !(is_def || is_fact) {
                            let l = sel[idx].loc.clone();
                            self.err(
                                code::OPERATOR_NAME_INCOMPLETE,
                                &l,
                                format!("Operator name {} is incomplete.", cname),
                            );
                            return self.g.null;
                        }
                    } else {
                        if let NK::OpDef(d) = &k {
                            if d.kind == LDK::UserDefined && !d.is_defined && n != 1 {
                                let l = sel[idx].loc.clone();
                                return self.sel_err(
                                    &l,
                                    format!("Subexpression of  `{}' used inside the operator's definition.", cname),
                                );
                            }
                        }
                        let is_user = matches!(&k, NK::OpDef(d) if d.kind == LDK::UserDefined);
                        let is_thm = matches!(&k, NK::ThmDef(_));
                        if first_finding && (is_user || is_thm) {
                            sub_expr_of = Some(sym);
                        }
                        if idx != n - 1 && (is_user || is_thm) {
                            let (ops, body) = match &k {
                                NK::OpDef(d) => (d.params.clone(), d.body),
                                NK::ThmDef(d) => (d.params.clone(), d.body),
                                _ => unreachable!(),
                            };
                            params.extend(ops);
                            cur_name = None;
                            cur_name_loc = None;
                            mode = if sel[idx + 1].op == NAME_SEL {
                                Mode::FollowingLabels
                            } else {
                                Mode::FindingSubExpr
                            };
                            all_args.append(&mut op_def_args);
                            op_def_arity_found = 0;
                            let mut nn = body;
                            while let Some(b) = nn {
                                match self.g.kind(b) {
                                    NK::SubstIn { body, .. } => {
                                        subst_prefix.push(b);
                                        nn = Some(*body);
                                    }
                                    _ => break,
                                }
                            }
                            if mode == Mode::FindingSubExpr {
                                cur = nn;
                            }
                        } else if idx != n - 1 && is_decl_like {
                            // impossible (checked above)
                        }
                    }
                    prev_mode = Some(Mode::FindingOpName);
                }
                Mode::FollowingLabels => {
                    let c = cur.unwrap_or(self.g.null);
                    let labels = match self.g.kind(c) {
                        NK::OpDef(d) => d.labels.clone(),
                        NK::ThmDef(d) => d.labels.clone(),
                        NK::Label(l) => l.labels.clone(),
                        _ => None,
                    };
                    let lab = labels.and_then(|h| h.get(&sel[idx].name).copied());
                    let Some(lab) = lab else {
                        let l = sel[idx].loc.clone();
                        let nm = sel[idx].name.clone();
                        self.err(
                            code::SUSPECTED_UNREACHABLE_CHECK,
                            &l,
                            format!("Cannot find label `{}'.", nm),
                        );
                        return self.g.null;
                    };
                    cur = Some(lab);
                    if self.illegal_label_ref(lab) {
                        let l = sel[idx].loc.clone();
                        let nm = sel[idx].name.clone();
                        return self.sel_err(
                            &l,
                            format!("Accessing subexpression labeled `{}' of ASSUME/PROVE clause within the scope of a declaration\n from outside that declaration's scope.", nm),
                        );
                    }
                    let (lparams, lbody) = match self.g.kind(lab) {
                        NK::Label(l) => (l.params.clone(), l.body),
                        _ => (vec![], self.g.null),
                    };
                    if expected_arity == 0 {
                        let given = sel[idx].args.as_ref().map(|a| a.len()).unwrap_or(0);
                        if lparams.len() != given {
                            let l = sel[idx].loc.clone();
                            let nm = sel[idx].name.clone();
                            self.err(
                                code::LABEL_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS,
                                &l,
                                format!("Label `{}' used with wrong number of arguments.", nm),
                            );
                            return self.g.null;
                        }
                        if let Some(a) = sel[idx].args.clone() {
                            for x in &a {
                                let y = self.expr(sc, x);
                                all_args.push(Some(y));
                            }
                        }
                    }
                    params.extend(lparams);
                    if idx < n - 1 && sel[idx + 1].op != NAME_SEL {
                        mode = Mode::FindingSubExpr;
                    }
                    if mode == Mode::FindingSubExpr || idx == n {
                        cur = Some(lbody);
                    }
                    prev_mode = Some(Mode::FollowingLabels);
                }
                Mode::FindingSubExpr => {
                    let op = sel[idx].op;
                    let iloc = sel[idx].loc.clone();
                    if op == COLON_SEL {
                        let ok = prev_mode != Some(Mode::FindingSubExpr)
                            && ((idx == n - 1 && prev_mode == Some(Mode::FindingOpName))
                                || (idx < n - 1 && sel[idx + 1].op == NAME_SEL));
                        if !ok {
                            return self.sel_err(
                                &iloc,
                                "`!:' can be used only after a name and either at the end after an\noperator name or before an operator name.".into(),
                            );
                        }
                    } else {
                        let Some(c) = cur else {
                            return self.sel_err(
                                &iloc,
                                "Subexpression selection failed, probably due to an error in the selected expression.".into(),
                            );
                        };
                        match self.g.kind(c).clone() {
                            NK::Null => {
                                return self.sel_err(
                                    &iloc,
                                    "Subexpression selection failed, probably due to an error in the selected expression.".into(),
                                );
                            }
                            NK::LetIn { body, .. } => {
                                if arg_num(op, 1) == 1 {
                                    cur = Some(body);
                                } else {
                                    return self.sel_err(
                                        &iloc,
                                        "A LET/IN expression has only one operand.".into(),
                                    );
                                }
                            }
                            NK::OpAppl(a) => {
                                let opk = self.g.kind(a.op).clone();
                                let opname = self.g.name(a.op);
                                let simple = match &opk {
                                    NK::FormalParam | NK::Decl(DeclKind::Constant) => true,
                                    NK::OpDef(d) => d.kind == LDK::UserDefined,
                                    _ => false,
                                };
                                let builtin =
                                    matches!(&opk, NK::OpDef(d) if d.kind == LDK::BuiltIn);
                                if simple {
                                    let t = arg_num(op, self.g.arity(a.op).max(0) as usize);
                                    if t == -1 {
                                        return self.report_selector_error(&sel[idx]);
                                    }
                                    cur = a.operands.get(t as usize - 1).copied().flatten();
                                } else if builtin {
                                    match &*opname {
                                        "$RcdConstructor" | "$SetOfRcds" => {
                                            let t = arg_num(op, a.operands.len());
                                            if t == -1 {
                                                return self.report_selector_error(&sel[idx]);
                                            }
                                            let p = a.operands[t as usize - 1];
                                            cur = p.and_then(|p| {
                                                self.g.opappl(p).and_then(|x| {
                                                    x.operands.get(1).copied().flatten()
                                                })
                                            });
                                        }
                                        "$Case" => {
                                            if idx == n - 1 {
                                                return self.sel_err(
                                                    &iloc,
                                                    "Subexpression of CASE must have form !i!j."
                                                        .into(),
                                                );
                                            }
                                            let t = arg_num(op, a.operands.len());
                                            if t == -1 {
                                                return self.report_selector_error(&sel[idx]);
                                            }
                                            let p = a.operands[t as usize - 1];
                                            idx += 1;
                                            let t2 = arg_num(sel[idx].op, 2);
                                            if t2 == -1 {
                                                let l = sel[idx].loc.clone();
                                                return self.sel_err(&l, "Second selector for CASE subexpression must specify  one of two operands.".into());
                                            }
                                            cur = p.and_then(|p| {
                                                self.g.opappl(p).and_then(|x| {
                                                    x.operands
                                                        .get(t2 as usize - 1)
                                                        .copied()
                                                        .flatten()
                                                })
                                            });
                                            if cur.is_none() {
                                                let l = sel[idx].loc.clone();
                                                return self.sel_err(
                                                    &l,
                                                    "Selecting OTHER in a CASE statement.".into(),
                                                );
                                            }
                                        }
                                        "$Except" => {
                                            let t = arg_num(op, a.operands.len());
                                            if t == -1 {
                                                return self.report_selector_error(&sel[idx]);
                                            }
                                            if t > 1 {
                                                return self.sel_err(&iloc, "Selecting subexpression of an EXCEPT not yet implemented.".into());
                                            }
                                            cur = a.operands[0];
                                            if cur.is_none() {
                                                return self.null_selection(&sel[idx]);
                                            }
                                        }
                                        _ => {
                                            let nb: usize = a.bounded.iter().map(|v| v.len()).sum();
                                            if nb == 0 && a.unbounded.is_empty() {
                                                let t = arg_num(op, a.operands.len());
                                                if t == -1 {
                                                    return self.report_selector_error(&sel[idx]);
                                                }
                                                cur = a.operands[t as usize - 1];
                                            } else if op == NULL_SEL || op == AT_SEL {
                                                let temp: Vec<Id> = if nb > 0 {
                                                    a.bounded.iter().flatten().copied().collect()
                                                } else {
                                                    a.unbounded.clone()
                                                };
                                                params.extend(temp.iter().copied());
                                                if op == NULL_SEL {
                                                    let xs =
                                                        sel[idx].args.clone().unwrap_or_default();
                                                    if temp.len() != xs.len() {
                                                        return self.sel_err(
                                                            &iloc,
                                                            format!("Selector with {} argument(s) used for quantifier with {} bound identifier(s).", xs.len(), temp.len()),
                                                        );
                                                    }
                                                    for x in &xs {
                                                        let y = self.expr(sc, x);
                                                        all_args.push(Some(y));
                                                    }
                                                }
                                                cur = a.operands.first().copied().flatten();
                                            } else {
                                                let t = arg_num(op, a.ranges.len());
                                                if t == -1 {
                                                    return self.report_selector_error(&sel[idx]);
                                                }
                                                cur = Some(a.ranges[t as usize - 1]);
                                            }
                                        }
                                    }
                                } else {
                                    let s = Self::item_str(&sel[idx]);
                                    return self.sel_err(&iloc, format!("Choosing operand `{}' of subexpression with no operands.", s));
                                }
                            }
                            NK::AssumeProve(ap) => {
                                if ap.suffices && !in_ap_suffices {
                                    if arg_num(op, 1) != 1 {
                                        return self.sel_err(
                                            &iloc,
                                            "Accessing non-existent subexpression of a SUFFICES"
                                                .into(),
                                        );
                                    }
                                    in_ap_suffices = true;
                                } else {
                                    in_ap_suffices = false;
                                    let t = arg_num(op, 1 + ap.assumes.len());
                                    if t == -1 {
                                        return self.report_selector_error(&sel[idx]);
                                    }
                                    if self.illegal_ap_pos_ref(c, t as usize) {
                                        return self.sel_err(
                                            &iloc,
                                            "Accessing ASSUME/PROVE clause within the scope of a declaration\n from outside that declaration's scope.".into(),
                                        );
                                    }
                                    if t as usize <= ap.assumes.len() {
                                        let x = ap.assumes[t as usize - 1];
                                        cur = Some(x);
                                        if matches!(self.g.kind(x), NK::NewSymb { .. })
                                            && idx != n - 1
                                        {
                                            return self.sel_err(&iloc, "Selected a subexpression of a NEW clause of an ASSUME.".into());
                                        }
                                    } else {
                                        cur = Some(ap.prove);
                                    }
                                }
                            }
                            NK::OpArg { op: aop } => {
                                let is_lambda = matches!(self.g.kind(aop), NK::OpDef(d) if d.kind == LDK::UserDefined)
                                    && &*self.g.name(aop) == "LAMBDA";
                                if !is_lambda {
                                    return self.sel_err(
                                        &iloc,
                                        "Trying to select subexpression of an operator argument."
                                            .into(),
                                    );
                                }
                                if op != NULL_SEL && op != AT_SEL {
                                    let nm = sel[idx].name.clone();
                                    return self.sel_err(
                                        &iloc,
                                        format!(
                                            "Cannot use !{} to select subexpression of a LAMBDA.",
                                            nm
                                        ),
                                    );
                                }
                                let (lps, lbody) = match self.g.kind(aop) {
                                    NK::OpDef(d) => (d.params.clone(), d.body),
                                    _ => (vec![], None),
                                };
                                if op == NULL_SEL {
                                    let xs = sel[idx].args.clone().unwrap_or_default();
                                    if lps.len() != xs.len() {
                                        return self.sel_err(
                                            &iloc,
                                            format!("Selector with {} arguments used for LAMBDA expression taking {} arguments.", xs.len(), lps.len()),
                                        );
                                    }
                                    for x in &xs {
                                        let y = self.expr(sc, x);
                                        all_args.push(Some(y));
                                    }
                                }
                                params.extend(lps);
                                cur = lbody;
                            }
                            NK::At { .. }
                            | NK::Decimal
                            | NK::Numeral
                            | NK::Str
                            | NK::FormalParam
                            | NK::Decl(_) => {
                                return self.sel_err(
                                    &iloc,
                                    "Selecting subexpression of expression that has none.".into(),
                                );
                            }
                            NK::Label(l) => {
                                cur = Some(l.body);
                                // Re-process this selector on the body.
                                prev_mode = Some(Mode::FindingSubExpr);
                                continue;
                            }
                            _ => {
                                self.err(
                                    code::INTERNAL_ERROR,
                                    &iloc,
                                    "Internal error: Unknown node kind.",
                                );
                                return self.g.null;
                            }
                        }
                    }
                    if cur.is_none() {
                        return self.null_selection(&sel[idx]);
                    }
                    if idx != n - 1 {
                        if sel[idx + 1].op == NAME_SEL {
                            while let Some(NK::Label(l)) = cur.map(|c| self.g.kind(c)) {
                                cur = Some(l.body);
                            }
                            match cur.map(|c| self.g.kind(c).clone()) {
                                Some(NK::LetIn { ctx, .. }) => {
                                    let_ctx = Some(ctx);
                                    mode = Mode::FindingOpName;
                                    first_finding = false;
                                }
                                _ => {
                                    return self.sel_err(
                                        &iloc,
                                        "A name selector here must be from a LET clause.".into(),
                                    );
                                }
                            }
                        } else if sel[idx + 1].op == COLON_SEL {
                            return self.sel_err(
                                &iloc,
                                "!: should not follow an operand selector.".into(),
                            );
                        }
                    }
                    prev_mode = Some(Mode::FindingSubExpr);
                }
            }
            idx += 1;
        }
        let Some(mut cur) = cur else {
            return self.g.null;
        };
        if matches!(self.g.kind(cur), NK::Null) {
            return cur;
        }
        if matches!(self.g.kind(cur), NK::AssumeProve(_)) {
            if is_fact {
                return cur;
            }
            return self.sel_err(
                &sel_loc,
                "Selected ASSUME/PROVE instead of expression.".into(),
            );
        }
        if matches!(self.g.kind(cur), NK::NewSymb { .. }) {
            if is_fact {
                return cur;
            }
            return self.sel_err(
                &sel_loc,
                "Selected a NEW declaration as an expression or operator.".into(),
            );
        }
        let kind = self.g.kind(cur).clone();
        let opdef_kind = match &kind {
            NK::OpDef(d) => Some(d.kind),
            _ => None,
        };
        if expected_arity < 0 {
            let ok = prev_mode == Some(Mode::FindingOpName)
                && (matches!(
                    opdef_kind,
                    Some(LDK::UserDefined) | Some(LDK::NumberedProofStep)
                ) || matches!(kind, NK::ThmDef(_))
                    || (opdef_kind == Some(LDK::ModuleInstance) && is_def));
            if !ok {
                self.err(
                    code::SYMBOL_UNDEFINED,
                    &sel_loc,
                    "DEF clause entry should describe a defined operator.",
                );
                return self.g.null;
            }
            return cur;
        }
        if opdef_kind == Some(LDK::NumberedProofStep) {
            self.err(
                code::SUSPECTED_UNREACHABLE_CHECK,
                &sel_loc,
                if is_fact {
                    "Step number of non-fact used as a fact"
                } else {
                    "Step number of non-expression step used as an expression."
                },
            );
            return self.g.null;
        }
        if expected_arity > 0 {
            let mut temp = params.len();
            if let NK::OpArg { .. } = kind {
                temp += self.g.arity(cur).max(0) as usize;
            } else if prev_mode == Some(Mode::FindingOpName) {
                temp += self.g.arity(cur).max(0) as usize;
            }
            if expected_arity as usize != temp {
                self.err(
                    code::HIGHER_ORDER_OPERATOR_ARGUMENT_HAS_INCORRECT_ARITY,
                    &sel_loc,
                    format!(
                        "Expected arity {} but found operator of arity {}.",
                        expected_arity, temp
                    ),
                );
                return self.g.null;
            }
        }
        if prev_mode == Some(Mode::FindingOpName) && params.len() + subst_prefix.len() > 0 {
            let node_params = match &kind {
                NK::OpDef(d) if d.kind == LDK::UserDefined => d.params.clone(),
                NK::ThmDef(d) => d.params.clone(),
                _ => {
                    self.err(
                        code::INTERNAL_ERROR,
                        &sel_loc,
                        "Internal Error: Found unexpected node kind after FindingOpName",
                    );
                    return self.g.null;
                }
            };
            all_args.extend(op_def_args.iter().copied());
            let mut temp = vec![];
            for pm in node_params {
                let pn = self.g.name(pm);
                let pa = self.g.arity(pm);
                let ploc = self.g.nodes[pm].loc.to_string();
                let newpm = self.g.add(NK::FormalParam, &pn, pa, &ploc);
                let x = if pa == 0 {
                    self.appl_sym(newpm, vec![], &sel_loc)
                } else {
                    self.g.add(NK::OpArg { op: newpm }, "", pa, &sel_loc)
                };
                temp.push(Some(x));
                params.push(newpm);
            }
            cur = self.appl_sym(cur, temp, &sel_loc);
        }
        if let NK::OpArg { op: aop } = self.g.kind(cur).clone() {
            if expected_arity == 0 {
                return self.sel_err(
                    &sel_loc,
                    "Selected operator argument when expression expected.".into(),
                );
            }
            let ar = self.g.arity(cur).max(0) as usize;
            let temp = params.len() + ar;
            if expected_arity as usize != temp {
                return self.sel_err(
                    &sel_loc,
                    format!(
                        "Expected operator of arity {} but selected operator has arity {}.",
                        expected_arity, temp
                    ),
                );
            }
            if params.len() + subst_prefix.len() > 0 {
                for i in 0..ar {
                    let p = self
                        .g
                        .add(NK::FormalParam, &format!("NewParam{}", i), 0, "");
                    params.push(p);
                }
                cur = self.appl_sym(aop, op_def_args.clone(), &sel_loc);
            }
        }
        if !is_fact {
            let is_ap_thm = match self.g.kind(cur) {
                NK::ThmDef(d) => d
                    .body
                    .map(|b| matches!(self.g.kind(b), NK::AssumeProve(_)))
                    .unwrap_or(false),
                NK::Label(l) => l.is_ap,
                _ => false,
            };
            if is_ap_thm {
                self.err(
                    code::ASSUME_PROVE_USED_WHERE_EXPRESSION_REQUIRED,
                    &sel_loc,
                    "ASSUME/PROVE used where an expression is required.",
                );
                return self.g.null;
            }
            if let NK::ThmDef(d) = self.g.kind(cur) {
                if let Some(b) = d.body {
                    if let NK::OpAppl(a) = self.g.kind(b) {
                        let t = match &*self.g.name(a.op) {
                            "$Qed" => Some("QED step"),
                            "$Pfcase" => Some("CASE"),
                            "$Have" => Some("HAVE"),
                            "$Take" => Some("TAKE"),
                            "$Pick" => Some("PICK"),
                            "$Witness" => Some("WITNESS"),
                            "$Suffices" => Some("SUFFICES"),
                            _ => None,
                        };
                        if let Some(t) = t {
                            self.err(
                                code::PROOF_STEP_NON_EXPRESSION_USED_AS_EXPRESSION,
                                &sel_loc,
                                format!("{} proof step selected instead of expression.", t),
                            );
                            return self.g.null;
                        }
                    }
                }
            }
        }
        let is_symbol = match self.g.kind(cur) {
            NK::OpDef(d) => matches!(d.kind, LDK::UserDefined | LDK::BuiltIn),
            NK::Decl(_) | NK::FormalParam | NK::ThmDef(_) => true,
            _ => false,
        };
        if is_symbol {
            if expected_arity > 0 {
                let ar = self.g.arity(cur);
                return self.g.add(NK::OpArg { op: cur }, "", ar, &sel_loc);
            }
            let oan = self.appl_sym(cur, op_def_args, &sel_loc);
            if let NK::OpAppl(a) = &mut self.g.nodes[oan].kind {
                a.sub_expression_of = sub_expr_of;
            }
            return oan;
        }
        if let NK::OpArg { .. } = self.g.kind(cur) {
            return cur;
        }
        if matches!(self.g.kind(cur), NK::OpDef(d) if d.kind == LDK::ModuleInstance) {
            if is_fact || is_def {
                return cur;
            }
            self.err(
                code::SUSPECTED_UNREACHABLE_CHECK,
                &sel_loc,
                "Module instantiation selected instead of expression.",
            );
            return self.g.null;
        }
        // An expression.
        let mut x = cur;
        for &s in subst_prefix.iter().rev() {
            if let NK::SubstIn { substs, module, .. } = self.g.kind(s).clone() {
                // `new SubstInNode(subst, ...)` keeps the syntax node of the
                // substitution it copies (the INSTANCE).
                let sl = self.g.nodes[s].loc.clone();
                let from = self.g.x.subst_from.get(&s).copied().unwrap_or(sc.mod_id);
                x = self.add_subst_in(
                    from,
                    NK::SubstIn {
                        substs,
                        body: x,
                        module,
                        ap: false,
                    },
                    &sl,
                );
            }
        }
        let lambda = if !params.is_empty() {
            let mut od = OpDefData::new(LDK::UserDefined, params.clone(), Some(x));
            od.module = Some(sc.mod_id);
            Some(self.g.add(
                NK::OpDef(Box::new(od)),
                "LAMBDA",
                params.len() as i32,
                &sel_loc,
            ))
        } else {
            None
        };
        if expected_arity > 0 {
            if params.len() != expected_arity as usize {
                self.err(
                    code::SUSPECTED_UNREACHABLE_CHECK,
                    &sel_loc,
                    format!(
                        "Expected operator argument with arity {} but found one of arity {}.",
                        expected_arity,
                        params.len()
                    ),
                );
                return self.g.null;
            }
            let l = lambda.unwrap();
            return self
                .g
                .add(NK::OpArg { op: l }, "", params.len() as i32, &sel_loc);
        }
        if params.len() != all_args.len() {
            self.err(
                code::SUSPECTED_UNREACHABLE_CHECK,
                &sel_loc,
                format!(
                    "Expected {} arguments but found {}.",
                    params.len(),
                    all_args.len()
                ),
            );
            return self.g.null;
        }
        let r = match lambda {
            None => self.appl("$Nop", vec![Some(x)], &sel_loc),
            Some(l) => self.appl_sym(l, all_args, &sel_loc),
        };
        if let NK::OpAppl(a) = &mut self.g.nodes[r].kind {
            a.sub_expression_of = sub_expr_of;
        }
        r
    }

    fn report_selector_error(&mut self, it: &SelItem) -> Id {
        let s = Self::item_str(it);
        let l = it.loc.clone();
        self.sel_err(&l, format!("Nonexistent operand specified by `{}'.", s))
    }

    fn null_selection(&mut self, it: &SelItem) -> Id {
        let s = Self::item_str(it);
        let l = it.loc.clone();
        self.err(
            code::INTERNAL_ERROR,
            &l,
            format!("An unexpected null node specified by '{}'.\nThis is probably due to a previous error.", s),
        );
        self.g.null
    }

    /// `illegalLabelRef`.
    fn illegal_label_ref(&self, lab: Id) -> bool {
        let NK::Label(l) = self.g.kind(lab) else {
            return false;
        };
        let Some(goal) = l.goal else { return false };
        let Some(td) = self.g.thmdef(goal) else {
            return false;
        };
        let Some(b) = td.body else { return false };
        let NK::AssumeProve(ap) = self.g.kind(b) else {
            return false;
        };
        ap.in_scope_of_decl
            .get(l.goal_clause)
            .copied()
            .unwrap_or(false)
            && td.suffices == ap.in_proof
    }

    /// `illegalAPPosRef`.
    fn illegal_ap_pos_ref(&self, apn: Id, pos: usize) -> bool {
        let NK::AssumeProve(ap) = self.g.kind(apn) else {
            return false;
        };
        ap.in_scope_of_decl.get(pos - 1).copied().unwrap_or(false)
            && match ap.goal {
                None => true,
                Some(g) => self.g.thmdef(g).map(|t| t.suffices).unwrap_or(false) == ap.in_proof,
            }
    }
}

/// The body of a label.
pub(crate) enum LabelBody<'e> {
    Expr(&'e Expr),
    AP(&'e AssumeProve),
}

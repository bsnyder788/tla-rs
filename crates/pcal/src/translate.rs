//! Port of `pcal.PcalTranslate`: "explodes" labeled statements into the
//! intermediate form consumed by `PcalTLAGen`. Like the Java code, this
//! mutates parts of the input AST in place.

use crate::ast::*;
use crate::debug::{PResult, PcalError};
use crate::expr::{expr_of, new_expr, Expr, PCalLocation, Region, TLAExpr, TLAToken, Tok};
use crate::expr::{ADDED, BUILTIN, IDENT, STRING};
use crate::params::g;
use crate::symtab::{PcalSymTab, LABEL};

pub struct Translator<'a> {
    st: &'a PcalSymTab,
    current_procedure: Option<String>,
    omit_pc: bool,
}

fn tok(s: &str, typ: i32) -> Tok {
    TLAToken::new(s, 0, typ).tok()
}
fn string_token(s: &str) -> Tok {
    tok(s, STRING)
}
fn added_token(s: &str) -> Tok {
    tok(s, ADDED)
}
fn builtin_token(s: &str) -> Tok {
    tok(s, BUILTIN)
}
fn ident_token(s: &str) -> Tok {
    tok(s, IDENT)
}

fn make_expr(vec: Vec<Vec<Tok>>) -> Expr {
    let mut r = TLAExpr::from_lines(vec);
    r.normalize();
    expr_of(r)
}

/// `PcalTranslate.TokVectorToExpr`
fn tok_vector_to_expr(vec: &[Tok], spaces: i32) -> Expr {
    let mut first_line = Vec::new();
    let mut next_col = 0;
    for t in vec {
        let nt = crate::expr::copy_tok(t);
        nt.borrow_mut().column = next_col;
        next_col = next_col + nt.borrow().width() + spaces;
        first_line.push(nt);
    }
    make_expr(vec![first_line])
}

/// `PcalTranslate.MakeNewStackTopExprPretty`
fn make_new_stack_top_expr_pretty(expr: &mut TLAExpr) {
    let n = expr.tokens.len();
    for i in 0..n {
        let mut next_col = if i == 0 || i == n - 1 { 1 } else { 6 };
        for t in &expr.tokens[i] {
            let mut tk = t.borrow_mut();
            tk.column = next_col;
            next_col += tk.width();
            if tk.ttype == BUILTIN && (tk.string == "|->" || tk.string == "↦") {
                tk.column += 1;
                if tk.column < 16 {
                    tk.column = 16;
                }
                next_col = tk.column + 5;
            } else if tk.ttype == BUILTIN && tk.string == "[" {
                next_col += 1;
            } else if tk.ttype == BUILTIN && tk.string == "]" {
                tk.column += 1;
                next_col += 1;
            } else if tk.ttype == BUILTIN && tk.string == "<<" {
                next_col += 1;
            } else if tk.ttype == BUILTIN && tk.string == ">>" {
                tk.column += 1;
                next_col += 1;
            } else if tk.ttype == BUILTIN && tk.string == "\\o" {
                tk.column += 1;
                next_col += 2;
            }
        }
    }
}

fn new_sass(var: &str, sub: Expr, rhs: Expr, line: i32, col: i32) -> Ast {
    let lhs = mk(Kind::Lhs(Lhs {
        var: var.to_string(),
        sub,
    }));
    let mut a = Ast::new(Kind::SingleAssign(SingleAssign { lhs, rhs }));
    a.line = line;
    a.col = col;
    a
}

/// `PcalTranslate.MakeAssign`
pub fn make_assign(id: &str, exp: Expr) -> Node {
    let s = new_sass(id, make_expr(Vec::new()), exp, 0, 0).node();
    mk(Kind::Assign(Assign {
        ass: vec_of(vec![s]),
    }))
}

/// `PcalTranslate.IsTRUE`
fn is_true(expr: &Expr) -> bool {
    let e = expr.borrow();
    if e.tokens.len() > 1 {
        return false;
    }
    let line = match e.tokens.first() {
        Some(l) => l,
        None => crate::debug::runtime_exception("ArrayIndexOutOfBoundsException"),
    };
    if line.len() == 1 {
        line[0].borrow().string == "TRUE"
    } else if line.len() == 3 {
        line[0].borrow().string == "("
            && line[1].borrow().string == "TRUE"
            && line[2].borrow().string == ")"
    } else {
        false
    }
}

/// `PcalTranslate.CheckPC`
fn check_pc(label: &str) -> Node {
    let toks = vec![added_token("pc"), builtin_token("="), string_token(label)];
    mk(Kind::When(ExpStmt {
        exp: tok_vector_to_expr(&toks, 1),
    }))
}

/// `PcalTranslate.UpdatePC`
fn update_pc(next: &str) -> Node {
    make_assign("pc", make_expr(vec![vec![string_token(next)]]))
}

fn update_pc_opt(next: &Option<String>) -> Node {
    // Java: string concatenation of a null label yields "null".
    update_pc(next.as_deref().unwrap_or("null"))
}

/// `stack Head(stack).var` style expression `Head(stack).<field>`.
fn head_stack_dot(field: &str) -> Expr {
    let mut expr = TLAExpr::new();
    expr.add_line();
    expr.add_token(ident_token("Head"));
    expr.add_token(builtin_token("("));
    expr.add_token(added_token("stack"));
    expr.add_token(builtin_token(")"));
    expr.add_token(builtin_token("."));
    expr.add_token(ident_token(field));
    expr.normalize();
    expr_of(expr)
}

impl<'a> Translator<'a> {
    /// `PcalTranslate.Explode`
    pub fn explode(ast: &Node, st: &'a PcalSymTab) -> PResult<Node> {
        let mut t = Translator {
            st,
            current_procedure: None,
            omit_pc: g(|g| g.omit_pc),
        };
        let k = ast.borrow().k();
        match k {
            K::Uniprocess => t.explode_uniprocess(ast),
            K::Multiprocess => t.explode_multiprocess(ast),
            _ => crate::debug::report_bug("Unexpected AST type."),
        }
    }

    fn explode_labeled_seq(
        &mut self,
        body: &NodeVec,
        last_next: &dyn Fn(&Self) -> String,
    ) -> PResult<NodeVec> {
        let items = body.borrow().clone();
        let result: NodeVec = new_vec();
        let n = items.len();
        for i in 0..n {
            let this_ls = &items[i];
            let next = if i + 1 < n {
                items[i + 1].borrow().labeled_stmt().label.clone()
            } else {
                last_next(self)
            };
            let v = self.explode_labeled_stmt(this_ls, &next)?;
            result.borrow_mut().extend(v);
        }
        Ok(result)
    }

    fn explode_uniprocess(&mut self, ast: &Node) -> PResult<Node> {
        let (col, line, origin, u) = {
            let b = ast.borrow();
            (b.col, b.line, b.origin, b.uniprocess().clone())
        };
        let prcds: NodeVec = new_vec();
        for p in u.prcds.borrow().clone().iter() {
            let np = self.explode_procedure(p)?;
            prcds.borrow_mut().push(np);
        }
        let body = self.explode_labeled_seq(&u.body, &|_| "Done".to_string())?;
        let mut n = Ast::new(Kind::Uniprocess(Uniprocess {
            name: u.name.clone(),
            decls: u.decls.clone(),
            defs: u.defs.clone(),
            macros: new_vec(),
            prcds,
            body,
        }));
        n.col = col;
        n.line = line;
        n.origin = origin;
        Ok(n.node())
    }

    fn explode_multiprocess(&mut self, ast: &Node) -> PResult<Node> {
        let (col, line, origin, m) = {
            let b = ast.borrow();
            (b.col, b.line, b.origin, b.multiprocess().clone())
        };
        let prcds: NodeVec = new_vec();
        for p in m.prcds.borrow().clone().iter() {
            let np = self.explode_procedure(p)?;
            prcds.borrow_mut().push(np);
        }
        let procs: NodeVec = new_vec();
        for p in m.procs.borrow().clone().iter() {
            let np = self.explode_process(p)?;
            procs.borrow_mut().push(np);
        }
        let mut n = Ast::new(Kind::Multiprocess(Multiprocess {
            name: m.name.clone(),
            decls: m.decls.clone(),
            defs: m.defs.clone(),
            macros: new_vec(),
            prcds,
            procs,
        }));
        n.col = col;
        n.line = line;
        n.origin = origin;
        Ok(n.node())
    }

    fn explode_procedure(&mut self, ast: &Node) -> PResult<Node> {
        let (col, line, origin, p) = {
            let b = ast.borrow();
            (b.col, b.line, b.origin, b.procedure().clone())
        };
        self.current_procedure = Some(p.name.clone());
        let body =
            self.explode_labeled_seq(&p.body, &|t: &Self| t.st.use_this(LABEL, "Error", ""))?;
        self.current_procedure = None;
        let mut np = new_procedure();
        np.name = p.name.clone();
        np.params = p.params.clone();
        np.decls = p.decls.clone();
        np.body = body;
        let mut n = Ast::new(Kind::Procedure(np));
        n.col = col;
        n.line = line;
        n.origin = origin;
        Ok(n.node())
    }

    fn explode_process(&mut self, ast: &Node) -> PResult<Node> {
        let (col, line, origin, p) = {
            let b = ast.borrow();
            (b.col, b.line, b.origin, b.process().clone())
        };
        let body = self.explode_labeled_seq(&p.body, &|_| "Done".to_string())?;
        let mut np = new_process();
        np.name = p.name.clone();
        np.is_eq = p.is_eq;
        np.id = p.id.clone();
        np.decls = p.decls.clone();
        np.body = body;
        let mut n = Ast::new(Kind::Process(np));
        n.col = col;
        n.line = line;
        n.origin = origin;
        Ok(n.node())
    }

    /// `CopyAndExplodeLastStmt`: returns (result1, result2, needsGoto).
    fn copy_and_explode_last_stmt(
        &mut self,
        stmts: &NodeVec,
        next: &str,
    ) -> PResult<(NodeVec, NodeVec, bool)> {
        let mut result1: NodeVec = new_vec();
        let result2: NodeVec = new_vec();
        let mut needs_goto = false;
        let last = stmts.borrow().last().cloned();
        if let Some(last) = last {
            result1 = stmts.clone();
            let k = last.borrow().k();
            match k {
                K::LabelIf => {
                    let (p0, p1) = self.explode_label_if(&last, next)?;
                    result1.borrow_mut().pop();
                    result1.borrow_mut().extend(p0);
                    result2.borrow_mut().extend(p1.borrow().iter().cloned());
                }
                K::LabelEither => {
                    let (p0, p1) = self.explode_label_either(&last, next)?;
                    result1.borrow_mut().pop();
                    result1.borrow_mut().extend(p0);
                    result2.borrow_mut().extend(p1.borrow().iter().cloned());
                }
                K::Goto => {
                    let to = last.borrow().goto().to.clone();
                    result1.borrow_mut().pop();
                    result1.borrow_mut().push(update_pc(&to));
                }
                K::Call => {
                    result1.borrow_mut().pop();
                    let v = self.explode_call(&last, next)?;
                    result1.borrow_mut().extend(v);
                }
                K::Return => {
                    result1.borrow_mut().pop();
                    let v = self.explode_return(&last, next)?;
                    result1.borrow_mut().extend(v);
                }
                K::CallReturn => {
                    result1.borrow_mut().pop();
                    let v = self.explode_call_return(&last, next)?;
                    result1.borrow_mut().extend(v);
                }
                K::CallGoto => {
                    result1.borrow_mut().pop();
                    let v = self.explode_call_goto(&last, next)?;
                    result1.borrow_mut().extend(v);
                }
                K::If => {
                    let x = last.borrow().if_().clone();
                    let (t0, t1, t2) = self.copy_and_explode_last_stmt(&x.then, next)?;
                    let (e0, e1, e2) = self.copy_and_explode_last_stmt(&x.els, next)?;
                    result2.borrow_mut().extend(t1.borrow().iter().cloned());
                    result2.borrow_mut().extend(e1.borrow().iter().cloned());
                    {
                        let mut b = last.borrow_mut();
                        let xm = b.if_mut();
                        xm.then = t0.clone();
                        xm.els = e0.clone();
                    }
                    if !self.omit_pc {
                        needs_goto = t2 && e2;
                        if !needs_goto {
                            if t2 {
                                t0.borrow_mut().push(update_pc(next));
                            }
                            if e2 {
                                e0.borrow_mut().push(update_pc(next));
                            }
                        }
                    }
                }
                K::Either => {
                    needs_goto = true;
                    let mut needs_goto_vec: Vec<bool> = Vec::new();
                    let ors = last.borrow().either().ors.clone();
                    let n = ors.borrow().len();
                    for i in 0..n {
                        let o = ors.borrow()[i].clone();
                        let (p0, p1, p2) = self.copy_and_explode_last_stmt(&o, next)?;
                        ors.borrow_mut()[i] = p0;
                        result2.borrow_mut().extend(p1.borrow().iter().cloned());
                        needs_goto = needs_goto && p2;
                        needs_goto_vec.push(p2);
                    }
                    if !self.omit_pc && !needs_goto {
                        let n = ors.borrow().len();
                        for i in 0..n {
                            if needs_goto_vec[i] {
                                let o = ors.borrow()[i].clone();
                                o.borrow_mut().push(update_pc(next));
                            }
                        }
                    }
                }
                K::With => {
                    let d = last.borrow().with().do_.clone();
                    let (p0, p1, p2) = self.copy_and_explode_last_stmt(&d, next)?;
                    last.borrow_mut().with_mut().do_ = p0;
                    result2.borrow_mut().extend(p1.borrow().iter().cloned());
                    needs_goto = p2;
                }
                _ => needs_goto = true,
            }
        } else {
            needs_goto = true;
        }
        if self.omit_pc {
            needs_goto = false;
        }
        Ok((result1, result2, needs_goto))
    }

    fn copy_and_explode_last_stmt_with_goto(
        &mut self,
        stmts: &NodeVec,
        next: &str,
    ) -> PResult<(NodeVec, NodeVec)> {
        let (r0, r1, r2) = self.copy_and_explode_last_stmt(stmts, next)?;
        if r2 {
            r0.borrow_mut().push(update_pc(next));
        }
        Ok((r0, r1))
    }

    fn explode_labeled_stmt(&mut self, ast: &Node, next: &str) -> PResult<Vec<Node>> {
        let (col, line, origin, ls) = {
            let b = ast.borrow();
            (b.col, b.line, b.origin, b.labeled_stmt().clone())
        };
        let first_is_while = ls
            .stmts
            .borrow()
            .first()
            .map(|s| s.borrow().k() == K::While)
            .unwrap_or(false);
        if first_is_while {
            return self.explode_while(ast, next);
        }
        let copy: NodeVec = vec_of(ls.stmts.borrow().clone());
        let (p0, p1) = self.copy_and_explode_last_stmt_with_goto(&copy, next)?;
        let mut result: Vec<Node> = Vec::new();
        if !self.omit_pc {
            p0.borrow_mut().insert(0, check_pc(&ls.label));
            let mut n = Ast::new(Kind::LabeledStmt(LabeledStmt {
                label: ls.label.clone(),
                stmts: p0,
            }));
            n.origin = origin;
            n.col = col;
            n.line = line;
            result.push(n.node());
        }
        result.extend(p1.borrow().iter().cloned());
        Ok(result)
    }

    fn explode_labeled_stmt_seq(&mut self, seq: &NodeVec, next: &str) -> PResult<Vec<Node>> {
        let items = seq.borrow().clone();
        let mut result = Vec::new();
        for i in 0..items.len() {
            let nxt = if i + 1 < items.len() {
                items[i + 1].borrow().labeled_stmt().label.clone()
            } else {
                next.to_string()
            };
            result.extend(self.explode_labeled_stmt(&items[i], &nxt)?);
        }
        Ok(result)
    }

    fn explode_while(&mut self, ast: &Node, next: &str) -> PResult<Vec<Node>> {
        let (col, line, origin, ls) = {
            let b = ast.borrow();
            (b.col, b.line, b.origin_nn(), b.labeled_stmt().clone())
        };
        let w_node = ls.stmts.borrow()[0].clone();
        let (w_origin, w) = {
            let b = w_node.borrow();
            (b.origin_nn(), b.while_().clone())
        };
        let newast_begin_loc = origin.begin;
        let while_begin_loc = w_origin.begin;
        let test_end = || -> PCalLocation {
            match w.test.borrow().origin {
                Some(o) => o.end,
                None => crate::debug::runtime_exception("NullPointerException"),
            }
        };
        let while_end_unlab_do_loc = {
            let ud = w.unlab_do.borrow();
            if !ud.is_empty() {
                ud[ud.len() - 1].borrow().origin_nn().end
            } else {
                test_end()
            }
        };
        let while_end_loc = if ls.stmts.borrow().len() != 1 {
            origin.end
        } else {
            while_end_unlab_do_loc
        };
        let stmts: NodeVec = new_vec();
        if !self.omit_pc {
            stmts.borrow_mut().push(check_pc(&ls.label));
        }
        let lab_do = w.lab_do.borrow().clone();
        let mut first_ls = lab_do.first().cloned();
        let unlab_do_next = match &first_ls {
            None => ls.label.clone(),
            Some(f) => f.borrow().labeled_stmt().label.clone(),
        };
        let ud_copy: NodeVec = vec_of(w.unlab_do.borrow().clone());
        let pair1 = self.copy_and_explode_last_stmt_with_goto(&ud_copy, &unlab_do_next)?;
        let mut rest_v = ls.stmts.borrow().clone();
        rest_v.remove(0);
        let rest: NodeVec = vec_of(rest_v);
        let pair2 = self.copy_and_explode_last_stmt_with_goto(&rest, next)?;
        let test_true = is_true(&w.test);
        if test_true {
            let items = pair1.0.borrow().clone();
            stmts.borrow_mut().extend(items);
        } else {
            let mut ifs = Ast::new(Kind::If(If {
                test: w.test.clone(),
                then: pair1.0.clone(),
                els: pair2.0.clone(),
            }));
            ifs.origin = Some(Region::new(while_begin_loc, while_end_loc));
            stmts.borrow_mut().push(ifs.node());
        }
        let mut newast = Ast::new(Kind::LabeledStmt(LabeledStmt {
            label: ls.label.clone(),
            stmts,
        }));
        newast.origin = Some(Region::new(newast_begin_loc, while_end_loc));
        newast.col = col;
        newast.line = line;
        let mut result: Vec<Node> = vec![newast.node()];
        for i in 0..lab_do.len() {
            let next_ls = lab_do.get(i + 1).cloned();
            let next_lsl = match &next_ls {
                None => ls.label.clone(),
                Some(n) => n.borrow().labeled_stmt().label.clone(),
            };
            let f = first_ls.clone().expect("firstLS");
            result.extend(self.explode_labeled_stmt(&f, &next_lsl)?);
            first_ls = next_ls;
        }
        result.extend(pair1.1.borrow().iter().cloned());
        if !test_true {
            result.extend(pair2.1.borrow().iter().cloned());
        }
        Ok(result)
    }

    fn explode_label_if(&mut self, ast: &Node, next: &str) -> PResult<(Vec<Node>, NodeVec)> {
        let (col, line, origin, li) = {
            let b = ast.borrow();
            (b.col, b.line, b.origin, b.label_if().clone())
        };
        let result2: NodeVec = new_vec();
        let lab_then = li.lab_then.borrow().clone();
        let lab_else = li.lab_else.borrow().clone();
        let mut first_then = lab_then.first().cloned();
        let mut first_else = lab_else.first().cloned();
        let then_next = match &first_then {
            None => next.to_string(),
            Some(f) => f.borrow().labeled_stmt().label.clone(),
        };
        let exploded_then =
            self.copy_and_explode_last_stmt_with_goto(&li.unlab_then, &then_next)?;
        let else_next = match &first_else {
            None => next.to_string(),
            Some(f) => f.borrow().labeled_stmt().label.clone(),
        };
        let exploded_else =
            self.copy_and_explode_last_stmt_with_goto(&li.unlab_else, &else_next)?;
        let mut newif = Ast::new(Kind::If(If {
            test: li.test.clone(),
            then: exploded_then.0.clone(),
            els: exploded_else.0.clone(),
        }));
        newif.col = col;
        newif.line = line;
        newif.origin = origin;
        let result1 = vec![newif.node()];
        let mut next_then = lab_then.get(1).cloned();
        let mut i = 0;
        while i < lab_then.len() {
            let ntl = match &next_then {
                None => next.to_string(),
                Some(n) => n.borrow().labeled_stmt().label.clone(),
            };
            let f = first_then.clone().expect("firstThen");
            let v = self.explode_labeled_stmt(&f, &ntl)?;
            result2.borrow_mut().extend(v);
            i += 1;
            first_then = next_then;
            next_then = lab_then.get(i + 1).cloned();
        }
        let mut next_else = lab_else.get(1).cloned();
        i = 0;
        while i < lab_else.len() {
            let nel = match &next_else {
                None => next.to_string(),
                Some(n) => n.borrow().labeled_stmt().label.clone(),
            };
            let f = first_else.clone().expect("firstElse");
            let v = self.explode_labeled_stmt(&f, &nel)?;
            result2.borrow_mut().extend(v);
            i += 1;
            first_else = next_else;
            next_else = lab_else.get(i + 1).cloned();
        }
        result2
            .borrow_mut()
            .extend(exploded_then.1.borrow().iter().cloned());
        result2
            .borrow_mut()
            .extend(exploded_else.1.borrow().iter().cloned());
        Ok((result1, result2))
    }

    fn explode_label_either(&mut self, ast: &Node, next: &str) -> PResult<(Vec<Node>, NodeVec)> {
        let (col, line, origin, le) = {
            let b = ast.borrow();
            (b.col, b.line, b.origin, b.label_either().clone())
        };
        let result2: NodeVec = new_vec();
        let ors: VecVec = new_vec();
        for clause in le.clauses.borrow().clone().iter() {
            let cl = clause.borrow().clause().clone();
            let cnext = match cl.lab_or.borrow().first() {
                Some(f) => f.borrow().labeled_stmt().label.clone(),
                None => next.to_string(),
            };
            let res = self.copy_and_explode_last_stmt_with_goto(&cl.unlab_or, &cnext)?;
            ors.borrow_mut().push(res.0.clone());
            result2.borrow_mut().extend(res.1.borrow().iter().cloned());
            let v = self.explode_labeled_stmt_seq(&cl.lab_or, next)?;
            result2.borrow_mut().extend(v);
        }
        let mut ne = Ast::new(Kind::Either(Either { ors }));
        ne.col = col;
        ne.line = line;
        ne.origin = origin;
        Ok((vec![ne.node()], result2))
    }

    fn push_record_fields(expr: &mut TLAExpr, decls: &NodeVec) {
        for d in decls.borrow().iter() {
            let var = d.borrow().pvar_decl().var.clone();
            expr.add_token(builtin_token(","));
            expr.add_line();
            expr.add_token(ident_token(&var));
            expr.add_token(builtin_token("|->"));
            expr.add_token(ident_token(&var));
        }
    }

    fn explode_call(&mut self, ast: &Node, next: &str) -> PResult<Vec<Node>> {
        let (line, col, c) = {
            let b = ast.borrow();
            (b.line, b.col, b.call().clone())
        };
        self.explode_call_impl(ast, line, col, &c.to, &c.args, next)
    }

    fn explode_call_impl(
        &mut self,
        ast: &Node,
        line: i32,
        col: i32,
        to_name: &str,
        args: &ExprVec,
        next: &str,
    ) -> PResult<Vec<Node>> {
        let mut result = Vec::new();
        let to = self.st.find_proc(to_name);
        if to == self.st.procs.len() {
            return Err(PcalError::at(
                format!("Call of non-existent procedure {}", to_name),
                ast,
            ));
        }
        let pe = &self.st.procs[to];
        let ass_v: NodeVec = new_vec();
        let mut expr = TLAExpr::new();
        expr.add_line();
        expr.add_token(builtin_token("<<"));
        expr.add_token(builtin_token("["));
        expr.add_token(ident_token("procedure"));
        expr.add_token(builtin_token("|->"));
        expr.add_token(string_token(to_name));
        expr.add_token(builtin_token(","));
        expr.add_line();
        expr.add_token(ident_token("pc"));
        expr.add_token(builtin_token("|->"));
        expr.add_token(string_token(next));
        Self::push_record_fields(&mut expr, &pe.decls);
        Self::push_record_fields(&mut expr, &pe.params);
        expr.add_token(builtin_token("]"));
        expr.add_token(builtin_token(">>"));
        expr.add_line();
        expr.add_token(builtin_token("\\o"));
        expr.add_token(added_token("stack"));
        make_new_stack_top_expr_pretty(&mut expr);
        expr.normalize();
        let sass = new_sass("stack", make_expr(Vec::new()), expr_of(expr), line, col);
        ass_v.borrow_mut().push(sass.node());
        if pe.params.borrow().len() != args.borrow().len() {
            return Err(PcalError::at(
                format!(
                    "Procedure {} called with wrong number of arguments",
                    to_name
                ),
                ast,
            ));
        }
        let mut begin_loc: Option<PCalLocation> = None;
        let mut end_loc: Option<PCalLocation> = None;
        let params_ = pe.params.borrow().clone();
        let np = params_.len();
        for (i, decl) in params_.iter().enumerate() {
            let (dorigin, var) = {
                let b = decl.borrow();
                (b.origin, b.pvar_decl().var.clone())
            };
            if i == 0 {
                begin_loc = Some(dorigin.unwrap_or_else(npe).begin);
            }
            if i == np - 1 {
                end_loc = Some(dorigin.unwrap_or_else(npe).end);
            }
            let rhs = args.borrow()[i].clone();
            let mut sass = new_sass(&var, make_expr(Vec::new()), rhs, line, col);
            sass.origin = dorigin;
            ass_v.borrow_mut().push(sass.node());
        }
        let mut ass = Ast::new(Kind::Assign(Assign { ass: ass_v }));
        ass.line = line;
        ass.col = col;
        if let Some(b) = begin_loc {
            ass.origin = Some(Region::new(b, end_loc.unwrap()));
        }
        result.push(ass.node());
        for decl in pe.decls.borrow().clone().iter() {
            let (dorigin, var, val) = {
                let b = decl.borrow();
                let d = b.pvar_decl();
                (b.origin, d.var.clone(), d.val.clone())
            };
            let mut sass = new_sass(&var, make_expr(Vec::new()), val, line, col);
            sass.origin = dorigin;
            let mut a = Ast::new(Kind::Assign(Assign {
                ass: vec_of(vec![sass.node()]),
            }));
            a.line = line;
            a.col = col;
            a.origin = dorigin;
            result.push(a.node());
        }
        result.push(update_pc_opt(&pe.i_pc));
        Ok(result)
    }

    fn explode_return(&mut self, ast: &Node, _next: &str) -> PResult<Vec<Node>> {
        let mut result = Vec::new();
        if ast.borrow().ret().from.is_none() {
            let cp = self.current_procedure.clone();
            ast.borrow_mut().ret_mut().from = cp;
        }
        let (line, col, origin, from) = {
            let b = ast.borrow();
            (b.line, b.col, b.origin, b.ret().from.clone())
        };
        let from = match from {
            None => {
                return Err(PcalError::at("`return' statement not in procedure", ast));
            }
            Some(f) => f,
        };
        let fidx = self.st.find_proc(&from);
        if fidx >= self.st.procs.len() {
            return Err(PcalError::at(
                "Error in procedure (perhaps name used elsewhere)",
                ast,
            ));
        }
        let pe = &self.st.procs[fidx];
        let sass = new_sass("pc", new_expr(), head_stack_dot("pc"), line, col);
        let mut ass = Ast::new(Kind::Assign(Assign {
            ass: vec_of(vec![sass.node()]),
        }));
        ass.line = line;
        ass.col = col;
        result.push(ass.node());
        let mut push_restore = |decl: &Node| {
            let var = decl.borrow().pvar_decl().var.clone();
            let mut sass = new_sass(&var, new_expr(), head_stack_dot(&var), line, col);
            sass.origin = origin;
            let mut ass = Ast::new(Kind::Assign(Assign {
                ass: vec_of(vec![sass.node()]),
            }));
            ass.line = line;
            ass.col = col;
            ass.origin = origin;
            result.push(ass.node());
        };
        for d in pe.decls.borrow().clone().iter() {
            push_restore(d);
        }
        for d in pe.params.borrow().clone().iter() {
            push_restore(d);
        }
        let mut expr = TLAExpr::new();
        expr.add_line();
        expr.add_token(ident_token("Tail"));
        expr.add_token(builtin_token("("));
        expr.add_token(added_token("stack"));
        expr.add_token(builtin_token(")"));
        expr.normalize();
        let mut sass = new_sass("stack", new_expr(), expr_of(expr), line, col);
        sass.origin = origin;
        let mut ass = Ast::new(Kind::Assign(Assign {
            ass: vec_of(vec![sass.node()]),
        }));
        ass.line = line;
        ass.col = col;
        ass.origin = origin;
        result.push(ass.node());
        Ok(result)
    }

    fn explode_call_return(&mut self, ast: &Node, _next: &str) -> PResult<Vec<Node>> {
        let mut result = Vec::new();
        let (line, col, loc, cr) = {
            let b = ast.borrow();
            (b.line, b.col, b.location(), b.call_return().clone())
        };
        let from = match &cr.from {
            None => {
                return Err(PcalError::new(format!(
                    "`return' statement following `call' at {} not in a procedure",
                    loc
                )))
            }
            Some(f) => f.clone(),
        };
        let fidx = self.st.find_proc(&from);
        if fidx >= self.st.procs.len() {
            crate::debug::runtime_exception("ArrayIndexOutOfBoundsException");
        }
        let to = self.st.find_proc(&cr.to);
        if to == self.st.procs.len() {
            return Err(PcalError::at(
                format!("Call of non-existent procedure {}", cr.to),
                ast,
            ));
        }
        let pe_from = &self.st.procs[fidx];
        let pe_to = &self.st.procs[to];
        let ass_v: NodeVec = new_vec();
        if from != cr.to {
            for d in pe_from.decls.borrow().iter() {
                let var = d.borrow().pvar_decl().var.clone();
                let sass = new_sass(&var, new_expr(), head_stack_dot(&var), line, col);
                ass_v.borrow_mut().push(sass.node());
            }
            let mut expr = TLAExpr::new();
            expr.add_line();
            expr.add_token(builtin_token("<<"));
            expr.add_token(builtin_token("["));
            expr.add_token(ident_token("procedure"));
            expr.add_token(builtin_token("|->"));
            expr.add_token(string_token(&cr.to));
            expr.add_token(builtin_token(","));
            expr.add_line();
            expr.add_token(ident_token("pc"));
            expr.add_token(builtin_token("|->"));
            expr.add_token(ident_token("Head"));
            expr.add_token(builtin_token("("));
            expr.add_token(added_token("stack"));
            expr.add_token(builtin_token(")"));
            expr.add_token(builtin_token("."));
            expr.add_token(ident_token("pc"));
            Self::push_record_fields(&mut expr, &pe_to.decls);
            Self::push_record_fields(&mut expr, &pe_to.params);
            expr.add_token(builtin_token("]"));
            expr.add_token(builtin_token(">>"));
            expr.add_line();
            expr.add_token(builtin_token("\\o"));
            expr.add_token(ident_token("Tail"));
            expr.add_token(builtin_token("("));
            expr.add_token(added_token("stack"));
            expr.add_token(builtin_token(")"));
            make_new_stack_top_expr_pretty(&mut expr);
            expr.normalize();
            let sass = new_sass("stack", make_expr(Vec::new()), expr_of(expr), line, col);
            ass_v.borrow_mut().push(sass.node());
        }
        if pe_to.params.borrow().len() != cr.args.borrow().len() {
            return Err(PcalError::at(
                format!("Procedure {} called with wrong number of arguments", cr.to),
                ast,
            ));
        }
        let mut begin_loc: Option<PCalLocation> = None;
        let mut end_loc: Option<PCalLocation> = None;
        let params_ = pe_to.params.borrow().clone();
        let np = params_.len();
        for (i, decl) in params_.iter().enumerate() {
            let (dorigin, var) = {
                let b = decl.borrow();
                (b.origin, b.pvar_decl().var.clone())
            };
            if i == 0 {
                begin_loc = Some(dorigin.unwrap_or_else(npe).begin);
            }
            if i == np - 1 {
                end_loc = Some(dorigin.unwrap_or_else(npe).end);
            }
            let rhs = cr.args.borrow()[i].clone();
            let sass = new_sass(&var, make_expr(Vec::new()), rhs, line, col);
            ass_v.borrow_mut().push(sass.node());
        }
        let mut ass = Ast::new(Kind::Assign(Assign { ass: ass_v }));
        ass.line = line;
        ass.col = col;
        if let Some(b) = begin_loc {
            ass.origin = Some(Region::new(b, end_loc.unwrap()));
        }
        result.push(ass.node());
        for decl in pe_to.decls.borrow().clone().iter() {
            let (dorigin, var, val) = {
                let b = decl.borrow();
                let d = b.pvar_decl();
                (b.origin, d.var.clone(), d.val.clone())
            };
            let mut sass = new_sass(&var, make_expr(Vec::new()), val, line, col);
            sass.origin = dorigin;
            let mut a = Ast::new(Kind::Assign(Assign {
                ass: vec_of(vec![sass.node()]),
            }));
            a.line = line;
            a.col = col;
            a.origin = dorigin;
            result.push(a.node());
        }
        result.push(update_pc_opt(&pe_to.i_pc));
        Ok(result)
    }

    fn explode_call_goto(&mut self, ast: &Node, _next: &str) -> PResult<Vec<Node>> {
        let (line, col, origin, cg) = {
            let b = ast.borrow();
            (b.line, b.col, b.origin, b.call_goto().clone())
        };
        let mut call = Ast::new(Kind::Call(Call {
            return_to: String::new(),
            to: cg.to.clone(),
            args: cg.args.clone(),
        }));
        call.line = line;
        call.col = col;
        call.origin = origin;
        let call = call.node();
        self.explode_call_impl(&call, line, col, &cg.to, &cg.args, &cg.after)
    }
}

fn npe() -> Region {
    crate::debug::runtime_exception("NullPointerException")
}

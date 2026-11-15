//! Port of `pcal.PcalFixIDs`: renames identifiers according to the
//! disambiguated symbol table.

use crate::ast::*;
use crate::debug::{PResult, PcalError};
use crate::expr::{expr_of, Expr, TLAExpr, TLAToken, IDENT};
use crate::symtab::{PcalSymTab, LABEL, PROCEDURE, PROCESS};

pub fn fix(ast: &Node, st: &mut PcalSymTab) -> PResult<()> {
    fix_sym(ast, "", st)?;
    if st.i_pc.is_some() {
        st.i_pc = st.use_this_opt(LABEL, &st.i_pc.clone(), "");
    }
    Ok(())
}

fn fix_sym(ast: &Node, context: &str, st: &mut PcalSymTab) -> PResult<()> {
    let k = ast.borrow().k();
    match k {
        K::Uniprocess => {
            let u = ast.borrow().uniprocess().clone();
            for d in u.decls.borrow().clone().iter() {
                fix_var_decl(d, "", st)?;
            }
            for p in u.prcds.borrow().clone().iter() {
                fix_procedure(p, st)?;
            }
            for s in u.body.borrow().clone().iter() {
                fix_labeled_stmt(s, "", st)?;
            }
        }
        K::Multiprocess => fix_multiprocess(ast, st)?,
        K::Procedure => fix_procedure(ast, st)?,
        K::Process => fix_process(ast, st)?,
        K::LabeledStmt => fix_labeled_stmt(ast, context, st)?,
        K::While => {
            let w = ast.borrow().while_().clone();
            for s in w.unlab_do.borrow().clone().iter() {
                fix_sym(s, context, st)?;
            }
            for s in w.lab_do.borrow().clone().iter() {
                fix_labeled_stmt(s, context, st)?;
            }
            fix_expr(&w.test, context, st)?;
        }
        K::Assign => {
            let a = ast.borrow().assign().clone();
            for s in a.ass.borrow().clone().iter() {
                fix_single_assign(s, context, st)?;
            }
        }
        K::SingleAssign => fix_single_assign(ast, context, st)?,
        K::Lhs => fix_lhs(ast, context, st)?,
        K::If => {
            let x = ast.borrow().if_().clone();
            for s in x.then.borrow().clone().iter() {
                fix_sym(s, context, st)?;
            }
            for s in x.els.borrow().clone().iter() {
                fix_sym(s, context, st)?;
            }
            fix_expr(&x.test, context, st)?;
        }
        K::With => {
            let x = ast.borrow().with().clone();
            fix_expr(&x.exp, context, st)?;
            for s in x.do_.borrow().clone().iter() {
                fix_sym(s, context, st)?;
            }
        }
        K::When => {
            let e = ast.borrow().when().exp.clone();
            fix_expr(&e, context, st)?;
        }
        K::PrintS => {
            let e = ast.borrow().prints().exp.clone();
            fix_expr(&e, context, st)?;
        }
        K::Assert => {
            let e = ast.borrow().assert_().exp.clone();
            fix_expr(&e, context, st)?;
        }
        K::Skip => {}
        K::LabelIf => {
            let x = ast.borrow().label_if().clone();
            fix_expr(&x.test, context, st)?;
            for s in x.unlab_then.borrow().clone().iter() {
                fix_sym(s, context, st)?;
            }
            for s in x.lab_then.borrow().clone().iter() {
                fix_labeled_stmt(s, context, st)?;
            }
            for s in x.unlab_else.borrow().clone().iter() {
                fix_sym(s, context, st)?;
            }
            for s in x.lab_else.borrow().clone().iter() {
                fix_labeled_stmt(s, context, st)?;
            }
        }
        K::Call => {
            let (rt, to, args) = {
                let b = ast.borrow();
                let c = b.call();
                (c.return_to.clone(), c.to.clone(), c.args.clone())
            };
            let nrt = st.use_this(PROCEDURE, &rt, context);
            let nto = st.use_this(PROCEDURE, &to, context);
            {
                let mut b = ast.borrow_mut();
                let c = b.call_mut();
                c.return_to = nrt;
                c.to = nto;
            }
            for e in args.borrow().clone().iter() {
                fix_expr(e, context, st)?;
            }
        }
        K::Return => {
            let from = ast.borrow().ret().from.clone();
            let nf = st.use_this_opt(PROCEDURE, &from, context);
            ast.borrow_mut().ret_mut().from = nf;
        }
        K::CallReturn => {
            let (from, to, args) = {
                let b = ast.borrow();
                let c = b.call_return();
                (c.from.clone(), c.to.clone(), c.args.clone())
            };
            let nf = st.use_this_opt(PROCEDURE, &from, context);
            let nto = st.use_this(PROCEDURE, &to, context);
            {
                let mut b = ast.borrow_mut();
                let c = b.call_return_mut();
                c.from = nf;
                c.to = nto;
            }
            for e in args.borrow().clone().iter() {
                fix_expr(e, context, st)?;
            }
        }
        K::CallGoto => {
            let (after, to, args) = {
                let b = ast.borrow();
                let c = b.call_goto();
                (c.after.clone(), c.to.clone(), c.args.clone())
            };
            let na = st.use_this(PROCEDURE, &after, context);
            let nto = st.use_this(PROCEDURE, &to, context);
            {
                let mut b = ast.borrow_mut();
                let c = b.call_goto_mut();
                c.after = na;
                c.to = nto;
            }
            for e in args.borrow().clone().iter() {
                fix_expr(e, context, st)?;
            }
        }
        K::Goto => {
            let (to, line, col) = {
                let b = ast.borrow();
                (b.goto().to.clone(), b.line, b.col)
            };
            if st.find_sym(LABEL, &to, context) == st.symtab.len() && to != "Done" {
                return Err(PcalError::new(format!(
                    "goto to non-existent label `{}' at line {}, column {}",
                    to, line, col
                )));
            }
            let nto = st.use_this(LABEL, &to, context);
            ast.borrow_mut().goto_mut().to = nto;
        }
        K::Either => {
            let x = ast.borrow().either().clone();
            for o in x.ors.borrow().clone().iter() {
                for s in o.borrow().clone().iter() {
                    fix_sym(s, context, st)?;
                }
            }
        }
        K::LabelEither => {
            let x = ast.borrow().label_either().clone();
            for c in x.clauses.borrow().clone().iter() {
                let cl = c.borrow().clause().clone();
                for s in cl.unlab_or.borrow().clone().iter() {
                    fix_sym(s, context, st)?;
                }
                for s in cl.lab_or.borrow().clone().iter() {
                    fix_labeled_stmt(s, context, st)?;
                }
            }
        }
        _ => {
            let s = ast_string(ast);
            crate::debug::report_bug(&format!("Unexpected AST type{}", s));
        }
    }
    Ok(())
}

fn name_to_num(nm: &str, names: &[String]) -> i32 {
    for (i, n) in names.iter().enumerate() {
        if n == nm {
            return i as i32;
        }
    }
    -1
}

fn fix_multiprocess(ast: &Node, st: &mut PcalSymTab) -> PResult<()> {
    let m = ast.borrow().multiprocess().clone();
    for d in m.decls.borrow().clone().iter() {
        fix_var_decl(d, "", st)?;
    }
    let mut procedure_names: Vec<String> = Vec::new();
    let mut procedures_called: Vec<Vec<String>> = Vec::new();
    let prcds = m.prcds.borrow().clone();
    for prcd in &prcds {
        fix_procedure(prcd, st)?;
        let b = prcd.borrow();
        let p = b.procedure();
        procedure_names.push(p.name.clone());
        procedures_called.push(p.procedures_called.borrow().clone());
    }
    let n = procedure_names.len();
    let mut path = vec![vec![false; n]; n];
    for i in 0..n {
        for j in 0..n {
            path[i][j] = name_to_num(&procedure_names[j], &procedures_called[i]) != -1;
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                path[i][j] = path[i][j] || (path[i][k] && path[k][j]);
            }
        }
    }
    for (i, prcd) in prcds.iter().enumerate() {
        let mut p_called = Vec::new();
        for j in 0..n {
            if path[i][j] {
                p_called.push(procedure_names[j].clone());
            }
        }
        prcd.borrow_mut().procedure_mut().procedures_called = vec_of(p_called);
    }
    for proc_ in m.procs.borrow().clone().iter() {
        fix_process(proc_, st)?;
        let pc = proc_.borrow().process().procedures_called.clone();
        let mut j = 0;
        while j < pc.borrow().len() {
            let p_name = pc.borrow()[j].clone();
            let p_num = name_to_num(&p_name, &procedure_names);
            if p_num == -1 {
                crate::debug::report_error(&format!("Could not find procedure name `{}'", p_name));
                return Ok(());
            }
            for k in 0..n {
                if path[p_num as usize][k] {
                    let callee = procedure_names[k].clone();
                    let present = pc.borrow().contains(&callee);
                    if !present {
                        pc.borrow_mut().push(callee);
                    }
                }
            }
            j += 1;
        }
    }
    Ok(())
}

fn fix_labels(v: &StrVec, name: &str, st: &PcalSymTab) {
    let n = v.borrow().len();
    for i in 0..n {
        let lbl = v.borrow()[i].clone();
        let nl = st.use_this(LABEL, &lbl, name);
        v.borrow_mut()[i] = nl;
    }
}

fn fix_procedure(ast: &Node, st: &mut PcalSymTab) -> PResult<()> {
    let p = ast.borrow().procedure().clone();
    for d in p.decls.borrow().clone().iter() {
        fix_pvar_decl(d, &p.name, st)?;
    }
    for d in p.params.borrow().clone().iter() {
        fix_pvar_decl(d, &p.name, st)?;
    }
    for s in p.body.borrow().clone().iter() {
        fix_labeled_stmt(s, &p.name, st)?;
    }
    let idx = st.find_proc(&p.name);
    if idx >= st.procs.len() {
        crate::debug::runtime_exception("ArrayIndexOutOfBoundsException");
    }
    fix_labels(&p.plus_labels, &p.name, st);
    fix_labels(&p.minus_labels, &p.name, st);
    let ipc = st.procs[idx].i_pc.clone();
    st.procs[idx].i_pc = st.use_this_opt(LABEL, &ipc, &p.name);
    let new_name = st.use_this(PROCEDURE, &p.name, "");
    ast.borrow_mut().procedure_mut().name = new_name.clone();
    st.procs[idx].name = new_name;
    Ok(())
}

fn fix_process(ast: &Node, st: &mut PcalSymTab) -> PResult<()> {
    let p = ast.borrow().process().clone();
    for d in p.decls.borrow().clone().iter() {
        fix_var_decl(d, &p.name, st)?;
    }
    for s in p.body.borrow().clone().iter() {
        fix_labeled_stmt(s, &p.name, st)?;
    }
    let idx = st.find_process(&p.name);
    if idx >= st.processes.len() {
        crate::debug::runtime_exception("ArrayIndexOutOfBoundsException");
    }
    fix_labels(&p.plus_labels, &p.name, st);
    fix_labels(&p.minus_labels, &p.name, st);
    let ipc = st.processes[idx].i_pc.clone();
    st.processes[idx].i_pc = st.use_this_opt(LABEL, &ipc, &p.name);
    let new_name = st.use_this(PROCESS, &p.name, "");
    ast.borrow_mut().process_mut().name = new_name.clone();
    st.processes[idx].name = new_name;
    Ok(())
}

fn fix_var_decl(ast: &Node, context: &str, st: &mut PcalSymTab) -> PResult<()> {
    let (var, val) = {
        let b = ast.borrow();
        let v = b.var_decl();
        (v.var.clone(), v.val.clone())
    };
    let nv = st.use_this_var(&var, context);
    ast.borrow_mut().var_decl_mut().var = nv;
    fix_expr(&val, context, st)
}

fn fix_pvar_decl(ast: &Node, context: &str, st: &mut PcalSymTab) -> PResult<()> {
    let (var, val) = {
        let b = ast.borrow();
        let v = b.pvar_decl();
        (v.var.clone(), v.val.clone())
    };
    let nv = st.use_this_var(&var, context);
    ast.borrow_mut().pvar_decl_mut().var = nv;
    fix_expr(&val, context, st)
}

fn fix_labeled_stmt(ast: &Node, context: &str, st: &mut PcalSymTab) -> PResult<()> {
    let (label, stmts) = {
        let b = ast.borrow();
        let l = b.labeled_stmt();
        (l.label.clone(), l.stmts.clone())
    };
    let nl = st.use_this(LABEL, &label, context);
    ast.borrow_mut().labeled_stmt_mut().label = nl;
    for s in stmts.borrow().clone().iter() {
        fix_sym(s, context, st)?;
    }
    Ok(())
}

fn fix_single_assign(ast: &Node, context: &str, st: &mut PcalSymTab) -> PResult<()> {
    let sa = ast.borrow().single_assign().clone();
    fix_lhs(&sa.lhs, context, st)?;
    fix_expr(&sa.rhs, context, st)
}

fn fix_lhs(ast: &Node, context: &str, st: &mut PcalSymTab) -> PResult<()> {
    let (var, sub) = {
        let b = ast.borrow();
        let l = b.lhs();
        (l.var.clone(), l.sub.clone())
    };
    let nv = st.use_this_var(&var, context);
    ast.borrow_mut().lhs_mut().var = nv;
    fix_expr(&sub, context, st)
}

/// `PcalFixIDs.FixExpr`
fn fix_expr(expr: &Expr, context: &str, st: &PcalSymTab) -> PResult<()> {
    let mut expr_vec: Vec<Expr> = Vec::new();
    let mut string_vec: Vec<String> = Vec::new();
    {
        let e = expr.borrow();
        for tv in &e.tokens {
            for tok in tv {
                let t = tok.borrow();
                if t.ttype == IDENT {
                    let use_me = st.use_this_var(&t.string, context);
                    if string_vec.contains(&t.string) || use_me == t.string {
                        continue;
                    }
                    string_vec.push(t.string.clone());
                    let mut exp = TLAExpr::new();
                    exp.add_line();
                    exp.add_token(TLAToken::new(&use_me, 0, IDENT).tok());
                    exp.normalize();
                    expr_vec.push(expr_of(exp));
                }
            }
        }
    }
    if !expr_vec.is_empty() {
        expr.borrow_mut()
            .substitute_for_all(&expr_vec, &string_vec, false)
            .map_err(|e| e.msg_only())?;
    }
    Ok(())
}

//! Port of `pcal.PcalTLAGen`: generates the TLA+ translation. The
//! TLA+-to-PlusCal source mapping (`mappingVector`, used only by the
//! Toolbox) is not ported; it does not influence the generated text.

use crate::ast::*;
use crate::changed::Changed;
use crate::debug::{PResult, PcalError};
use crate::expr::{expr_of, jlen, Expr, TLAExpr, TLAToken, ADDED, BUILTIN, IDENT};
use crate::params::g;
use crate::symtab::{PcalSymTab, PROCEDURE};
use std::rc::Rc;

pub struct PcalTLAGen<'a> {
    tlacode: Vec<String>,
    tlacode_next_line: String,
    self_: Option<Expr>,
    self_is_self: bool,
    vars: Vec<String>,
    vars_rc: Rc<Vec<String>>,
    pc_v: Vec<String>,
    ps_v: Vec<String>,
    st: &'a PcalSymTab,
    mp: bool,
    next_step: Vec<String>,
    next_step_self: Vec<String>,
    current_proc_name: String,
    wrap_column: i32,
    ss_wrap_column: i32,
    omit_pc: bool,
    omit_stuttering_when_done: bool,
    has_default_initialization: bool,
}

fn nspaces(n: i32) -> String {
    let mut s = String::new();
    let mut i = 0;
    while i < n {
        s.push(' ');
        i += 1;
    }
    s
}

fn empty_expr(e: &Expr) -> bool {
    e.borrow().tokens.is_empty()
}

/// Java `String.substring(a, b)` on code points.
fn substring(s: &str, a: i32, b: i32) -> String {
    let cs: Vec<char> = s.chars().collect();
    if a < 0 || b < a || b as usize > cs.len() {
        crate::debug::runtime_exception("StringIndexOutOfBoundsException");
    }
    cs[a as usize..b as usize].iter().collect()
}

/// Java `String.split("\n")` (trailing empty strings removed).
fn java_split_nl(s: &str) -> Vec<String> {
    let mut v: Vec<String> = s.split('\n').map(|x| x.to_string()).collect();
    while v.len() > 1 && v.last().map(|x| x.is_empty()).unwrap_or(false) {
        v.pop();
    }
    if v.len() == 1 && v[0].is_empty() && !s.is_empty() {
        v.pop();
    }
    v
}

/// `PcalTLAGen.NeedsParentheses` (note: Java only ever looks at line 0).
pub fn needs_parentheses(vec: &[String]) -> bool {
    if vec.is_empty() {
        return false;
    }
    let mut cur_char_num: usize = 0;
    let mut cur_line_num = 0;
    let mut paren_depth = 0;
    let mut in_string = false;
    let mut need_paren = false;
    while cur_line_num < vec.len() && !need_paren {
        let cur_line: Vec<char> = vec[0].chars().collect();
        while cur_char_num < cur_line.len() && !need_paren {
            let cur_char = cur_line[cur_char_num];
            if in_string {
                match cur_char {
                    '"' => in_string = false,
                    '\\' => cur_char_num += 1,
                    _ => {}
                }
            } else {
                let mut left_paren = false;
                let mut right_paren = false;
                let mut may_need_paren = false;
                let mut next_char = ' ';
                if cur_char_num + 1 < cur_line.len() {
                    next_char = cur_line[cur_char_num + 1];
                }
                match cur_char {
                    '"' => in_string = true,
                    '=' => may_need_paren = true,
                    '#' => may_need_paren = true,
                    '<' => {
                        if next_char == '<' {
                            cur_char_num += 1;
                            left_paren = true;
                        } else {
                            may_need_paren = true;
                        }
                    }
                    '>' => {
                        if next_char == '>' {
                            cur_char_num += 1;
                            right_paren = true;
                        } else {
                            may_need_paren = true;
                        }
                    }
                    '|' => {
                        if next_char == '-'
                            || (cur_char_num > 0 && cur_line[cur_char_num - 1] == '-')
                        {
                            may_need_paren = true;
                        }
                    }
                    '\\' => {
                        if !(next_char == ' ' || next_char == 'o' || next_char == 'X') {
                            may_need_paren = true;
                        }
                    }
                    '/' => {
                        if next_char == '\\' {
                            may_need_paren = true;
                        }
                    }
                    '(' | '[' | '{' => left_paren = true,
                    ')' | ']' | '}' => right_paren = true,
                    _ => {}
                }
                if may_need_paren && paren_depth == 0 {
                    need_paren = true;
                }
                if left_paren {
                    paren_depth += 1;
                }
                if right_paren {
                    if paren_depth == 0 {
                        need_paren = true;
                    }
                    paren_depth -= 1;
                }
            }
            cur_char_num += 1;
        }
        if in_string {
            need_paren = true;
        }
        cur_line_num += 1;
        cur_char_num = 0;
    }
    need_paren
}

/// `PcalTLAGen.SortSass`
fn sort_sass(vec: &NodeVec) -> NodeVec {
    let mut v = vec.borrow().clone();
    let mut r = Vec::new();
    let var_of = |n: &Node| -> String {
        let b = n.borrow();
        let lhs = b.single_assign().lhs.clone();
        let x = lhs.borrow().lhs().var.clone();
        x
    };
    while !v.is_empty() {
        let mut candidate = v[0].clone();
        let mut index_c = 0;
        for i in 1..v.len() {
            if java_compare(&var_of(&candidate), &var_of(&v[i])) > 0 {
                index_c = i;
                candidate = v[i].clone();
            }
        }
        r.push(candidate);
        v.remove(index_c);
    }
    vec_of(r)
}

/// Java `String.compareTo` (UTF-16 code unit order).
fn java_compare(a: &str, b: &str) -> i32 {
    let au: Vec<u16> = a.encode_utf16().collect();
    let bu: Vec<u16> = b.encode_utf16().collect();
    let n = au.len().min(bu.len());
    for i in 0..n {
        if au[i] != bu[i] {
            return au[i] as i32 - bu[i] as i32;
        }
    }
    au.len() as i32 - bu.len() as i32
}

/// `PcalTLAGen.selfAsExpr()`
fn self_as_expr() -> Expr {
    let mut e = TLAExpr::from_lines(vec![vec![TLAToken::new("self", 0, IDENT).tok()]]);
    e.normalize();
    expr_of(e)
}

/// `PcalTLAGen.SubExpr`
fn sub_expr(sub: Option<Expr>) -> Option<Expr> {
    let sub = sub?;
    let mut expr = sub.borrow().clone_and_normalize();
    for (i, line) in expr.tokens.iter_mut().enumerate() {
        for t in line.iter() {
            t.borrow_mut().column += 1;
        }
        if i == 0 {
            line.insert(0, TLAToken::new("[", 0, BUILTIN).tok());
        }
    }
    expr.add_token_offset(TLAToken::new("]", 0, BUILTIN).tok(), 0);
    Some(expr_of(expr))
}

struct FormulaPair {
    wf: String,
    sf: Option<String>,
}

impl FormulaPair {
    fn single_line(&self) -> String {
        match &self.sf {
            None => self.wf.clone(),
            Some(sf) => format!("{} /\\ {}", self.wf, sf),
        }
    }
    fn single_line_width(&self) -> i32 {
        match &self.sf {
            None => jlen(&self.wf),
            Some(sf) => jlen(&self.wf) + jlen(" /\\ ") + jlen(sf),
        }
    }
    fn multi_line(&self, col: i32) -> String {
        let val = format!("/\\ {}", self.wf);
        match &self.sf {
            None => val,
            Some(sf) => format!("{}\n{}/\\ {}", val, nspaces(col), sf),
        }
    }
}

struct ProcessFairness {
    prefix: Vec<String>,
    body_formulas: FormulaPair,
    prcd_formulas: Vec<FormulaPair>,
}

impl ProcessFairness {
    fn single_line_width(&self) -> i32 {
        let mut max_prefix_width = 0;
        let mut width = 0;
        if !self.prefix.is_empty() {
            for i in 0..self.prefix.len() - 1 {
                let line = &self.prefix[i];
                if jlen(line) > max_prefix_width {
                    max_prefix_width = jlen(line);
                }
                let last_line = &self.prefix[self.prefix.len() - 1];
                width = jlen(last_line);
            }
        }
        width += jlen(&self.body_formulas.wf);
        if let Some(sf) = &self.body_formulas.sf {
            width += jlen(sf);
        }
        for f in &self.prcd_formulas {
            width += f.single_line_width();
        }
        if max_prefix_width > width {
            return max_prefix_width;
        }
        width
    }

    fn prefix_as_string(&self, col: i32) -> String {
        let mut val = String::new();
        for (i, line) in self.prefix.iter().enumerate() {
            if i != 0 {
                val.push_str(&nspaces(col));
            }
            val.push_str(line);
            if i != self.prefix.len() - 1 {
                val.push('\n');
            }
        }
        val
    }

    fn single_line(&self, col: i32) -> String {
        let mut val = self.prefix_as_string(col);
        val.push_str(&self.body_formulas.wf);
        if let Some(sf) = &self.body_formulas.sf {
            val.push_str(" /\\ ");
            val.push_str(sf);
        }
        for f in &self.prcd_formulas {
            val.push_str(" /\\ ");
            val.push_str(&f.single_line());
        }
        val
    }

    fn fits_as_single_line(&self, col: i32, wrap: i32) -> bool {
        col + self.single_line_width() <= wrap
            || (self.body_formulas.sf.is_none() && self.prcd_formulas.is_empty())
    }

    fn format(&self, col: i32, wrap: i32) -> String {
        if self.fits_as_single_line(col, wrap) {
            return self.single_line(col);
        }
        let mut val = self.prefix_as_string(col);
        let mut prefix_width = 0;
        if !self.prefix.is_empty() {
            prefix_width = jlen(&self.prefix[self.prefix.len() - 1]);
        }
        let cur_col = col + prefix_width;
        let line = self.body_formulas.single_line();
        if cur_col + jlen(&line) + 3 <= wrap {
            val.push_str(&format!("/\\ {}", line));
        } else {
            val.push_str(&self.body_formulas.multi_line(cur_col));
        }
        for (i, form) in self.prcd_formulas.iter().enumerate() {
            let line = form.single_line();
            if i == 0 {
                val.push('\n');
            }
            val.push_str(&nspaces(cur_col));
            if cur_col + jlen(&line) + 3 <= wrap {
                val.push_str(&format!("/\\ {}\n", line));
            } else {
                val.push_str(&form.multi_line(cur_col));
            }
        }
        val
    }
}

impl<'a> PcalTLAGen<'a> {
    pub fn new(st: &'a PcalSymTab) -> Self {
        let (wrap_column, ss_wrap_column, omit_pc, omit_stuttering_when_done, hdi) = g(|g| {
            (
                g.wrap_column,
                g.ss_wrap_column,
                g.omit_pc,
                g.omit_stuttering_when_done,
                g.has_default_initialization,
            )
        });
        PcalTLAGen {
            tlacode: Vec::new(),
            tlacode_next_line: String::new(),
            self_: None,
            self_is_self: false,
            vars: Vec::new(),
            vars_rc: Rc::new(Vec::new()),
            pc_v: Vec::new(),
            ps_v: Vec::new(),
            st,
            mp: false,
            next_step: Vec::new(),
            next_step_self: Vec::new(),
            current_proc_name: String::new(),
            wrap_column,
            ss_wrap_column,
            omit_pc,
            omit_stuttering_when_done,
            has_default_initialization: hdi,
        }
    }

    /// `PcalTLAGen.generate`
    pub fn generate(mut self, ast: &Node, report: &[String]) -> PResult<Vec<String>> {
        for r in report {
            self.add_one_line_of_tla(r);
        }
        let k = ast.borrow().k();
        match k {
            K::Uniprocess => self.gen_uniprocess(ast)?,
            K::Multiprocess => self.gen_multiprocess(ast)?,
            _ => {}
        }
        Ok(self.tlacode)
    }

    fn is_procedure_var(&self, v: &str) -> bool {
        self.pc_v.iter().any(|x| x == v)
    }
    fn is_process_set_var(&self, v: &str) -> bool {
        self.ps_v.iter().any(|x| x == v)
    }

    fn gen_uniprocess(&mut self, ast: &Node) -> PResult<()> {
        let u = ast.borrow().uniprocess().clone();
        self.mp = false;
        self.current_proc_name = "Next".into();
        self.gen_vars_and_defs(&u.decls, Some(&u.prcds), None, &u.defs)?;
        self.gen_init(&u.decls, Some(&u.prcds), None)?;
        for p in u.prcds.borrow().clone().iter() {
            self.gen_procedure(p)?;
        }
        for ls in u.body.borrow().clone().iter() {
            let label = ls.borrow().labeled_stmt().label.clone();
            self.next_step.push(label);
            self.gen_labeled_stmt(ls, "")?;
        }
        self.gen_next();
        self.gen_spec();
        self.gen_termination();
        Ok(())
    }

    fn gen_multiprocess(&mut self, ast: &Node) -> PResult<()> {
        let m = ast.borrow().multiprocess().clone();
        self.mp = true;
        self.gen_vars_and_defs(&m.decls, Some(&m.prcds), Some(&m.procs), &m.defs)?;
        self.gen_proc_set();
        self.gen_init(&m.decls, Some(&m.prcds), Some(&m.procs))?;
        for p in m.prcds.borrow().clone().iter() {
            self.gen_procedure(p)?;
        }
        for p in m.procs.borrow().clone().iter() {
            self.gen_process(p)?;
        }
        self.gen_next();
        self.gen_spec();
        self.gen_termination();
        Ok(())
    }

    fn gen_disjunction_def(&mut self, name: &str, argument: &str, body: &[Node]) {
        let buf = format!("{}{} == ", name, argument);
        self.add_one_token_to_tla(&buf);
        let indent_spaces = nspaces(jlen(&buf) + 2);
        for (i, stmt) in body.iter().enumerate() {
            let disjunct = format!("{}{}", stmt.borrow().labeled_stmt().label, argument);
            if i != 0 && jlen(&self.tlacode_next_line) + 7 + jlen(&disjunct) > self.wrap_column {
                self.end_current_line_of_tla();
            }
            if i != 0 {
                let pre = if self.tlacode_next_line.is_empty() {
                    indent_spaces.clone()
                } else {
                    String::new()
                };
                self.add_one_token_to_tla(&format!("{} \\/ ", pre));
            }
            self.add_one_token_to_tla(&disjunct);
        }
        self.add_one_line_of_tla("");
    }

    fn gen_procedure(&mut self, ast: &Node) -> PResult<()> {
        let p = ast.borrow().procedure().clone();
        if self.mp {
            self.self_ = Some(self_as_expr());
            self.self_is_self = true;
            self.next_step_self.push(format!("{}(self)", p.name));
        } else {
            self.next_step.push(p.name.clone());
        }
        let body = p.body.borrow().clone();
        for stmt in &body {
            self.gen_labeled_stmt(stmt, "procedure")?;
        }
        let argument = if self.mp { "(self)" } else { "" };
        self.gen_disjunction_def(&p.name, argument, &body);
        Ok(())
    }

    fn gen_process(&mut self, ast: &Node) -> PResult<()> {
        let p = ast.borrow().process().clone();
        self.current_proc_name = p.name.clone();
        let mut is_set = true;
        if p.is_eq {
            self.self_ = Some(p.id.clone());
            self.self_is_self = false;
            is_set = false;
        } else {
            self.self_ = Some(self_as_expr());
            self.self_is_self = true;
        }
        if is_set {
            self.next_step_self.push(format!("{}(self)", p.name));
        } else {
            self.next_step.push(p.name.clone());
        }
        let body = p.body.borrow().clone();
        for stmt in &body {
            self.gen_labeled_stmt(stmt, "process")?;
        }
        if !self.omit_pc {
            let argument = if is_set { "(self)" } else { "" };
            self.gen_disjunction_def(&p.name, argument, &body);
        }
        Ok(())
    }

    fn gen_labeled_stmt(&mut self, ast: &Node, context: &str) -> PResult<()> {
        let ls = ast.borrow().labeled_stmt().clone();
        let mut action_name = ls.label.clone();
        if self.omit_pc {
            action_name = self.current_proc_name.clone();
        }
        let mut sb = action_name;
        let mut c = Changed::new(self.vars_rc.clone());
        if self.mp && (context == "procedure" || self.self_is_self) {
            sb.push_str("(self)");
        }
        sb.push_str(" == ");
        let col = jlen(&sb);
        sb.push_str("/\\ ");
        let def_start_line = self.tlacode.len();
        let col_after_and = jlen(&sb);
        let stmts = ls.stmts.borrow().clone();
        for stmt in &stmts {
            let len = jlen(&sb);
            self.gen_stmt(stmt, &mut c, context, &sb, len)?;
            sb = nspaces(col);
            sb.push_str("/\\ ");
        }
        let unc = c.unchanged_vec(self.wrap_column - col - jlen("/\\ UNCHANGED << "));
        if c.num_unchanged() > 1 {
            sb = nspaces(col);
            sb.push_str("/\\ UNCHANGED << ");
            let here = jlen(&sb);
            sb.push_str(&unc[0]);
            for u in unc.iter().skip(1) {
                self.add_one_line_of_tla(&sb);
                sb = nspaces(here);
                sb.push_str(u);
            }
            sb.push_str(" >>");
            self.add_one_token_to_tla(&sb);
        } else if c.num_unchanged() == 1 {
            let u = c.unchanged();
            if jlen(&u) > 5 {
                self.add_one_token_to_tla(&format!("{}/\\ UNCHANGED {}", nspaces(col), u));
            } else {
                self.add_one_token_to_tla(&format!("{}/\\ {}' = {}", nspaces(col), u, u));
            }
        } else if stmts.len() == 1 {
            for i in def_start_line..self.tlacode.len() {
                let line = self.tlacode[i].clone();
                if i == def_start_line {
                    self.tlacode[i] = format!(
                        "{}{}",
                        substring(&line, 0, col_after_and - 3),
                        substring(&line, col_after_and, jlen(&line))
                    );
                } else if jlen(&line) > 3 {
                    self.tlacode[i] = substring(&line, 3, jlen(&line));
                }
            }
        }
        self.add_one_line_of_tla("");
        Ok(())
    }

    fn gen_stmt(
        &mut self,
        ast: &Node,
        c: &mut Changed,
        context: &str,
        prefix: &str,
        col: i32,
    ) -> PResult<()> {
        let k = ast.borrow().k();
        match k {
            K::Assign => self.gen_assign(ast, c, context, prefix, col),
            K::If => self.gen_if(ast, c, context, prefix, col),
            K::Either => self.gen_either(ast, c, context, prefix, col),
            K::With => self.gen_with(ast, c, context, prefix, col),
            K::When => {
                let e = ast.borrow().when().exp.clone();
                self.add_one_token_to_tla(prefix);
                let s = sub_expr(self.self_ctx(context));
                let exp = self.add_subscripts_to_expr(&e, s.as_ref(), c)?;
                self.add_expr_to_tla(&exp);
                self.end_current_line_of_tla();
                Ok(())
            }
            K::PrintS => {
                let e = ast.borrow().prints().exp.clone();
                let s = sub_expr(self.self_ctx(context));
                let exp = self.add_subscripts_to_expr(&e, s.as_ref(), c)?;
                self.add_one_token_to_tla(&format!("{}PrintT(", prefix));
                self.add_expr_to_tla(&exp);
                self.add_one_token_to_tla(")");
                self.end_current_line_of_tla();
                Ok(())
            }
            K::Assert => {
                let (e, loc) = {
                    let b = ast.borrow();
                    (b.assert_().exp.clone(), b.location())
                };
                let s = sub_expr(self.self_ctx(context));
                let exp = self.add_subscripts_to_expr(&e, s.as_ref(), c)?;
                let mut sb = prefix.to_string();
                sb.push_str("Assert(");
                self.add_one_token_to_tla(&sb);
                self.add_expr_to_tla(&exp);
                let here = jlen(&sb);
                let sb = ", ".to_string();
                let sc = format!("\"Failure of assertion at {}.\")", loc);
                if jlen(&self.tlacode_next_line) + jlen(&sb) + jlen(&sc) < self.wrap_column {
                    self.add_one_token_to_tla(&format!("{}{}", sb, sc));
                } else {
                    self.add_one_token_to_tla(&sb);
                    self.end_current_line_of_tla();
                    self.add_one_token_to_tla(&format!("{}{}", nspaces(here), sc));
                }
                self.end_current_line_of_tla();
                Ok(())
            }
            K::Skip => {
                self.add_one_token_to_tla(prefix);
                self.add_one_token_to_tla("TRUE");
                self.end_current_line_of_tla();
                Ok(())
            }
            _ => {
                let s = ast_string(ast);
                crate::debug::report_bug(&format!("Unexpected AST type {}", s));
            }
        }
    }

    fn gen_assign(
        &mut self,
        ast: &Node,
        c: &mut Changed,
        context: &str,
        prefix: &str,
        _col: i32,
    ) -> PResult<()> {
        let mut c_this = Changed::copy(c);
        let mut sb = String::new();
        let sorted = {
            let ass = ast.borrow().assign().ass.clone();
            sort_sass(&ass)
        };
        ast.borrow_mut().assign_mut().ass = sorted.clone();
        let ass: Vec<Node> = sorted.borrow().clone();
        self.add_one_token_to_tla(prefix);
        let lhs_of = |n: &Node| -> (String, Expr, Expr) {
            let b = n.borrow();
            let sa = b.single_assign();
            let l = sa.lhs.borrow();
            let lh = l.lhs();
            (lh.var.clone(), lh.sub.clone(), sa.rhs.clone())
        };
        let mut i = 0usize;
        let mut has_multiple_vars = false;
        while i < ass.len() {
            let sf = &ass[i];
            let (sf_var, sf_sub, _) = lhs_of(sf);
            if !self.vars.contains(&sf_var) {
                return Err(PcalError::at(
                    format!("Assignment to undeclared variable {}", sf_var),
                    sf,
                ));
            }
            let i_first = i;
            let mut i_last = i;
            let mut has_assignment_with_no_subscript = false;
            let mut last_assignment_has_no_subscript = empty_expr(&sf_sub);
            let mut sl_var = lhs_of(&ass[i]).0;
            while i_last < ass.len() && sf_var == sl_var {
                if last_assignment_has_no_subscript {
                    has_assignment_with_no_subscript = true;
                }
                i_last += 1;
                if i_last < ass.len() {
                    let (v, s, _) = lhs_of(&ass[i_last]);
                    sl_var = v;
                    if empty_expr(&s) {
                        last_assignment_has_no_subscript = true;
                    }
                }
            }
            if i_last != ass.len() {
                has_multiple_vars = true;
            }
            let i_last = i_last - 1;
            if c_this.set(&sf_var) > 1 || (i_last > i_first && has_assignment_with_no_subscript) {
                return Err(PcalError::at(
                    format!("Multiple assignment to {}", sf_var),
                    ast,
                ));
            }
            if has_multiple_vars {
                sb.push_str("/\\ ");
            }
            if i_first == i_last {
                let (var, lsub, rhs0) = lhs_of(sf);
                let s1 = sub_expr(self.self_ctx(context));
                let sub = self.add_subscripts_to_expr(&lsub, s1.as_ref(), c)?;
                let s2 = sub_expr(self.self_ctx(context));
                let rhs = self.add_subscripts_to_expr(&rhs0, s2.as_ref(), c)?;
                if self.mp
                    && (var == "pc"
                        || self.is_procedure_var(&var)
                        || self.is_process_set_var(&var)
                        || var == "stack")
                {
                    sb.push_str(&var);
                    sb.push_str("' = [");
                    let wrap_col = jlen(&sb) + 2;
                    sb.push_str(&var);
                    sb.push_str(" EXCEPT ");
                    let self_e = match &self.self_ {
                        Some(s) => s.clone(),
                        None => crate::debug::runtime_exception("NullPointerException"),
                    };
                    let self_sv = self_e.borrow().to_string_vector();
                    if jlen(&sb) + jlen(prefix) > self.ss_wrap_column && self_sv.is_empty() {
                        self.add_one_line_of_tla(&sb);
                        sb = nspaces(wrap_col);
                    }
                    sb.push_str("![");
                    self.add_one_token_to_tla(&sb);
                    self.add_expr_to_tla(&self_e);
                    self.add_one_token_to_tla("]");
                    let sv = sub.borrow().to_string_vector();
                    if !sv.is_empty() {
                        self.add_expr_to_tla(&sub);
                    }
                    self.add_one_token_to_tla(" = ");
                    self.add_expr_to_tla(&rhs);
                    self.add_one_token_to_tla("]");
                    sb = String::new();
                } else if !empty_expr(&lsub) {
                    sb.push_str(&var);
                    sb.push_str("' = [");
                    sb.push_str(&var);
                    sb.push_str(" EXCEPT !");
                    self.add_one_token_to_tla(&sb);
                    self.add_expr_to_tla(&sub);
                    self.add_one_token_to_tla(" = ");
                    self.add_expr_to_tla(&rhs);
                    self.add_one_token_to_tla("]");
                    sb = String::new();
                } else {
                    sb.push_str(&var);
                    sb.push_str("' = ");
                    let needs_parens = needs_parentheses(&rhs.borrow().to_string_vector());
                    if needs_parens {
                        sb.push('(');
                    }
                    self.add_one_token_to_tla(&sb);
                    self.add_expr_to_tla(&rhs);
                    if needs_parens {
                        self.add_one_token_to_tla(")");
                    }
                    sb = String::new();
                }
            } else {
                let var = lhs_of(sf).0;
                sb.push_str(&var);
                sb.push_str("' = [");
                sb.push_str(&var);
                sb.push_str(" EXCEPT ");
                let mut cc = jlen(&sb);
                if i == 0 {
                    cc += jlen(prefix);
                }
                let subscript =
                    self.mp && (self.is_procedure_var(&var) || self.is_process_set_var(&var));
                let mut i_f = i_first;
                while i_f <= i_last {
                    let (_, lsub, rhs0) = lhs_of(&ass[i_f]);
                    let s1 = sub_expr(self.self_ctx(context));
                    let sub = self.add_subscripts_to_expr(&lsub, s1.as_ref(), c)?;
                    let s2 = sub_expr(self.self_ctx(context));
                    let rhs = self.add_subscripts_to_expr(&rhs0, s2.as_ref(), c)?;
                    sb.push('!');
                    if subscript {
                        sb.push('[');
                        self.add_one_token_to_tla(&sb);
                        let self_e = match self.self_ctx(context) {
                            Some(s) => s,
                            None => crate::debug::runtime_exception("NullPointerException"),
                        };
                        self.add_expr_to_tla(&self_e);
                        self.add_one_token_to_tla("]");
                    } else {
                        self.add_one_token_to_tla(&sb);
                    }
                    self.add_expr_to_tla(&sub);
                    self.add_one_token_to_tla(" = ");
                    self.add_expr_to_tla(&rhs);
                    self.add_one_token_to_tla(if i_f == i_last { "]" } else { "," });
                    sb = String::new();
                    if i_f < i_last {
                        self.end_current_line_of_tla();
                        sb.push_str(&nspaces(cc));
                    }
                    i_f += 1;
                }
            }
            i = i_last + 1;
            if i < ass.len() {
                self.end_current_line_of_tla();
                sb.push_str(&nspaces(jlen(prefix)));
            }
        }
        self.end_current_line_of_tla();
        c.merge(&c_this);
        Ok(())
    }

    fn gen_if(
        &mut self,
        ast: &Node,
        c: &mut Changed,
        context: &str,
        prefix: &str,
        _col: i32,
    ) -> PResult<()> {
        let x = ast.borrow().if_().clone();
        let mut c_then = Changed::copy(c);
        let mut c_else = Changed::copy(c);
        let mut sb = prefix.to_string();
        let s = sub_expr(self.self_ctx(context));
        let test = self.add_subscripts_to_expr(&x.test, s.as_ref(), c)?;
        sb.push_str("IF ");
        let mut here = jlen(&sb);
        self.add_one_token_to_tla(&sb);
        self.add_expr_to_tla(&test);
        self.end_current_line_of_tla();
        sb = nspaces(here);
        sb.push_str("THEN ");
        here = jlen(&sb);
        sb.push_str("/\\ ");
        for st in x.then.borrow().clone().iter() {
            self.gen_stmt(st, &mut c_then, context, &sb, here + 3)?;
            sb = format!("{}/\\ ", nspaces(here));
        }
        let mut line_unc_then = self.tlacode.len();
        self.add_one_line_of_tla(&sb);
        sb = format!("{}ELSE ", nspaces(here - jlen("THEN ")));
        here = jlen(&sb);
        let els = x.els.borrow().clone();
        if els.is_empty() {
            sb.push_str("/\\ TRUE");
            self.add_one_line_of_tla(&sb);
            sb = format!("{}/\\ ", nspaces(here));
        } else {
            sb.push_str("/\\ ");
            for st in &els {
                self.gen_stmt(st, &mut c_else, context, &sb, here + 3)?;
                sb = format!("{}/\\ ", nspaces(here));
            }
        }
        if c_else.num_unchanged_rel(&c_then) > 1 {
            let unc_else = c_else.unchanged_rel_vec(
                &c_then,
                self.wrap_column - jlen(&sb) - jlen("UNCHANGED << "),
            );
            sb.push_str("UNCHANGED << ");
            let cc = jlen(&sb);
            sb.push_str(&unc_else[0]);
            for u in unc_else.iter().skip(1) {
                self.add_one_line_of_tla(&sb);
                sb = nspaces(cc);
                sb.push_str(u);
            }
            sb.push_str(" >>");
            self.add_one_token_to_tla(&sb);
            self.end_current_line_of_tla();
        } else if c_else.num_unchanged_rel(&c_then) == 1 {
            let uc = c_else.unchanged_rel(&c_then);
            if jlen(&uc) > 5 {
                sb.push_str(&format!("UNCHANGED {}", uc));
            } else {
                sb.push_str(&format!("{}' = {}", uc, uc));
            }
            self.add_one_token_to_tla(&sb);
            self.end_current_line_of_tla();
        }
        sb = self.tlacode[line_unc_then].clone();
        self.tlacode.remove(line_unc_then);
        if c_then.num_unchanged_rel(&c_else) > 1 {
            let unc_then = c_then.unchanged_rel_vec(
                &c_else,
                self.wrap_column - jlen(&sb) - jlen("UNCHANGED << "),
            );
            sb.push_str("UNCHANGED << ");
            let cc = jlen(&sb);
            sb.push_str(&unc_then[0]);
            for u in unc_then.iter().skip(1) {
                self.tlacode.insert(line_unc_then, sb.clone());
                line_unc_then += 1;
                sb = nspaces(cc);
                sb.push_str(u);
            }
            sb.push_str(" >>");
            self.tlacode.insert(line_unc_then, sb);
        } else if c_then.num_unchanged_rel(&c_else) == 1 {
            let uc = c_then.unchanged_rel(&c_else);
            if jlen(&uc) > 5 {
                sb.push_str(&format!("UNCHANGED {}", uc));
            } else {
                sb.push_str(&format!("{}' = {}", uc, uc));
            }
            self.tlacode.insert(line_unc_then, sb);
        }
        c.merge(&c_then);
        c.merge(&c_else);
        Ok(())
    }

    fn gen_either(
        &mut self,
        ast: &Node,
        c: &mut Changed,
        context: &str,
        prefix: &str,
        _col: i32,
    ) -> PResult<()> {
        let ors = ast.borrow().either().ors.borrow().clone();
        let mut all_c = Changed::copy(c);
        let mut c_ors: Vec<Changed> = Vec::new();
        let mut uc_locs: Vec<usize> = Vec::new();
        let mut sb = prefix.to_string();
        let prefix_indent = jlen(&sb);
        sb.push_str("\\/ ");
        let here = jlen(&sb);
        for (i, or_clause) in ors.iter().enumerate() {
            if i != 0 {
                sb = format!("{}\\/ ", nspaces(prefix_indent));
            }
            sb.push_str("/\\ ");
            let mut c_c = Changed::copy(c);
            for st in or_clause.borrow().clone().iter() {
                self.gen_stmt(st, &mut c_c, context, &sb, here + 3)?;
                sb = format!("{}/\\ ", nspaces(here));
            }
            all_c.merge(&c_c);
            c_ors.push(c_c);
            uc_locs.push(self.tlacode.len());
            self.add_one_line_of_tla("Replace by UNCHANGED");
        }
        let mut i = ors.len();
        while i > 0 {
            i -= 1;
            self.tlacode.remove(uc_locs[i]);
            let num_unchanged = c_ors[i].num_unchanged_rel(&all_c);
            let not_changed = c_ors[i].unchanged_rel(&all_c);
            if num_unchanged > 1 {
                let line = format!("{}/\\ UNCHANGED <<{}>>", nspaces(here), not_changed);
                self.tlacode.insert(uc_locs[i], line);
            } else if num_unchanged == 1 {
                let line = if jlen(&not_changed) > 5 {
                    format!("{}/\\ UNCHANGED {}", nspaces(here), not_changed)
                } else {
                    format!("{}/\\ {}' = {}", nspaces(here), not_changed, not_changed)
                };
                self.tlacode.insert(uc_locs[i], line);
            }
        }
        c.merge(&all_c);
        Ok(())
    }

    fn gen_with(
        &mut self,
        ast: &Node,
        c: &mut Changed,
        context: &str,
        prefix: &str,
        col: i32,
    ) -> PResult<()> {
        let x = ast.borrow().with().clone();
        let mut sb = prefix.to_string();
        let s = sub_expr(self.self_ctx(context));
        let exp = self.add_subscripts_to_expr(&x.exp, s.as_ref(), c)?;
        let do_ = x.do_.borrow().clone();
        if x.is_eq {
            sb.push_str("LET ");
            sb.push_str(&x.var);
            sb.push_str(" == ");
            self.add_one_token_to_tla(&sb);
            self.add_expr_to_tla(&exp);
            self.add_one_token_to_tla(" IN");
            self.end_current_line_of_tla();
        } else {
            sb.push_str("\\E ");
            sb.push_str(&x.var);
            sb.push_str(" \\in ");
            self.add_one_token_to_tla(&sb);
            self.add_expr_to_tla(&exp);
            self.add_one_token_to_tla(":");
            self.end_current_line_of_tla();
        }
        sb = nspaces(col + 2);
        if do_.len() > 1 {
            sb.push_str("/\\ ");
        }
        for st in &do_ {
            let len = jlen(&sb);
            self.gen_stmt(st, c, context, &sb, len)?;
            sb = format!("{}/\\ ", nspaces(col + 2));
        }
        Ok(())
    }

    fn gen_vars_and_defs(
        &mut self,
        globals: &NodeVec,
        procs: Option<&NodeVec>,
        processes: Option<&NodeVec>,
        defs: &Expr,
    ) -> PResult<()> {
        let mut l_vars: Vec<String> = Vec::new();
        let mut g_vars: Vec<String> = Vec::new();
        if !self.omit_pc {
            g_vars.push("pc".into());
            self.vars.push("pc".into());
        }
        for d in globals.borrow().iter() {
            let v = d.borrow().var_decl().var.clone();
            g_vars.push(v.clone());
            self.vars.push(v);
        }
        if let Some(procs) = procs {
            if !procs.borrow().is_empty() {
                g_vars.push("stack".into());
                self.vars.push("stack".into());
            }
            for p in procs.borrow().iter() {
                let pr = p.borrow().procedure().clone();
                for d in pr.params.borrow().iter() {
                    let v = d.borrow().pvar_decl().var.clone();
                    l_vars.push(v.clone());
                    self.vars.push(v.clone());
                    self.pc_v.push(v);
                }
                for d in pr.decls.borrow().iter() {
                    let v = d.borrow().pvar_decl().var.clone();
                    l_vars.push(v.clone());
                    self.vars.push(v.clone());
                    self.pc_v.push(v);
                }
            }
        }
        if let Some(processes) = processes {
            for p in processes.borrow().iter() {
                let pr = p.borrow().process().clone();
                for d in pr.decls.borrow().iter() {
                    let v = d.borrow().var_decl().var.clone();
                    l_vars.push(v.clone());
                    self.vars.push(v.clone());
                    if !pr.is_eq {
                        self.ps_v.push(v);
                    }
                }
            }
        }
        self.vars_rc = Rc::new(self.vars.clone());
        if self.has_default_initialization {
            self.add_one_line_of_tla("CONSTANT defaultInitValue");
        }
        if empty_expr(defs) {
            g_vars.extend(l_vars.iter().cloned());
            self.gen_var_decl(&g_vars);
        } else {
            self.gen_var_decl(&g_vars);
            self.add_one_line_of_tla("");
            self.add_one_line_of_tla("(* define statement *)");
            self.add_expr_to_tla(defs);
            self.add_one_line_of_tla("");
            self.gen_var_decl(&l_vars);
            g_vars.extend(l_vars.iter().cloned());
        }
        self.add_one_line_of_tla("");
        if g_vars.is_empty() {
            return Err(PcalError::new("The algorithm has no variables."));
        }
        self.add_one_token_to_tla("vars == << ");
        let indent = jlen(&self.tlacode_next_line);
        for (i, vbl) in g_vars.iter().enumerate() {
            if i > 0 {
                self.add_one_token_to_tla(", ");
            }
            if jlen(&self.tlacode_next_line) + jlen(vbl) + 1 > self.wrap_column {
                self.end_current_line_of_tla();
                self.tlacode_next_line = nspaces(indent);
            }
            self.add_one_token_to_tla(vbl);
        }
        if jlen(&self.tlacode_next_line) + jlen(" >>") + 1 > self.wrap_column {
            self.end_current_line_of_tla();
            self.tlacode_next_line = nspaces(jlen("vars =="));
        }
        self.add_one_token_to_tla(" >>");
        self.add_one_line_of_tla("");
        Ok(())
    }

    fn gen_var_decl(&mut self, var_vec: &[String]) {
        if var_vec.is_empty() {
            return;
        }
        if var_vec.len() > 1 {
            self.add_one_token_to_tla("VARIABLES ");
        } else {
            self.add_one_token_to_tla("VARIABLE ");
        }
        for (i, vbl) in var_vec.iter().enumerate() {
            if i > 0 {
                self.add_one_token_to_tla(", ");
            }
            if jlen(&self.tlacode_next_line) + jlen(vbl) + 1 > self.wrap_column {
                self.end_current_line_of_tla();
                if var_vec.len() > 1 {
                    self.tlacode_next_line
                        .push_str(&nspaces(jlen("VARIABLES ")));
                } else {
                    self.tlacode_next_line.push_str(&nspaces(jlen("VARIABLE ")));
                }
            }
            self.add_one_token_to_tla(vbl);
        }
        self.end_current_line_of_tla();
    }

    fn gen_proc_set(&mut self) {
        if self.st.processes.is_empty() {
            return;
        }
        self.add_one_token_to_tla("ProcSet == ");
        for (i, proc_) in self.st.processes.iter().enumerate() {
            if i > 0 {
                self.add_one_token_to_tla(" \\cup ");
            }
            self.add_one_token_to_tla(if proc_.is_eq { "{" } else { "(" });
            let id = proc_.id.clone();
            self.add_expr_to_tla(&id);
            self.add_one_token_to_tla(if proc_.is_eq { "}" } else { ")" });
        }
        self.end_current_line_of_tla();
        self.add_one_line_of_tla("");
    }

    fn add_var_decl_to_tla(&mut self, var: &str, is_eq: bool, val: &Expr, is: &str) {
        let mut is = is.to_string();
        is.push_str("/\\ ");
        self.add_one_token_to_tla(&is);
        let mut is = var.to_string();
        if is_eq {
            is.push_str(" = ");
        } else {
            is.push_str(" \\in ");
        }
        self.add_one_token_to_tla(&is);
        let needs_parens = needs_parentheses(&val.borrow().to_string_vector());
        if needs_parens {
            self.add_one_token_to_tla("(");
        }
        self.add_expr_to_tla(val);
        if needs_parens {
            self.add_one_token_to_tla(")");
        }
        self.end_current_line_of_tla();
    }

    fn gen_init(
        &mut self,
        globals: &NodeVec,
        procs: Option<&NodeVec>,
        processes: Option<&NodeVec>,
    ) -> PResult<()> {
        let col = jlen("Init == ");
        let mut is = String::from("Init == ");
        let globals_v = globals.borrow().clone();
        if !globals_v.is_empty() {
            is.push_str("(* Global variables *)");
            self.add_one_line_of_tla(&is);
            is = nspaces(col);
            for d in &globals_v {
                let v = d.borrow().var_decl().clone();
                self.add_var_decl_to_tla(&v.var, v.is_eq, &v.val, &is);
                is = nspaces(col);
            }
        }
        let empty_changed = || Changed::new(Rc::new(Vec::new()));
        if let Some(procs) = procs {
            for p in procs.borrow().clone().iter() {
                let pr = p.borrow().procedure().clone();
                if pr.params.borrow().is_empty() && pr.decls.borrow().is_empty() {
                    continue;
                }
                is.push_str("(* Procedure ");
                is.push_str(&pr.name);
                is.push_str(" *)");
                self.add_one_line_of_tla(&is);
                is = nspaces(col);
                let all: Vec<Node> = pr
                    .params
                    .borrow()
                    .iter()
                    .chain(pr.decls.borrow().iter())
                    .cloned()
                    .collect();
                for decl in &all {
                    let d = decl.borrow().pvar_decl().clone();
                    if !self.mp {
                        self.add_var_decl_to_tla(&d.var, true, &d.val, &is);
                    } else {
                        is.push_str("/\\ ");
                        self.add_one_token_to_tla(&is);
                        is = d.var.clone();
                        is.push_str(" = ");
                        is.push_str("[ self \\in ProcSet |-> ");
                        self.add_one_token_to_tla(&is);
                        let s = sub_expr(self.self_ctx("procedure"));
                        let e =
                            self.add_subscripts_to_expr(&d.val, s.as_ref(), &empty_changed())?;
                        self.add_expr_to_tla(&e);
                        self.add_one_token_to_tla("]");
                        self.end_current_line_of_tla();
                    }
                    is = nspaces(col);
                }
            }
        }
        if let Some(processes) = processes {
            for p in processes.borrow().clone().iter() {
                let pr = p.borrow().process().clone();
                let decls = pr.decls.borrow().clone();
                if decls.is_empty() {
                    continue;
                }
                is.push_str("(* Process ");
                is.push_str(&pr.name);
                is.push_str(" *)");
                self.add_one_line_of_tla(&is);
                is = nspaces(col);
                for decl in &decls {
                    let d = decl.borrow().var_decl().clone();
                    is.push_str("/\\ ");
                    self.add_one_token_to_tla(&is);
                    if pr.is_eq {
                        is = d.var.clone();
                        if d.is_eq {
                            is.push_str(" = ");
                        } else {
                            is.push_str(" \\in ");
                        }
                        self.add_one_token_to_tla(&is);
                        self.add_expr_to_tla(&d.val);
                    } else if d.is_eq {
                        is = d.var.clone();
                        is.push_str(" = [self \\in ");
                        self.add_one_token_to_tla(&is);
                        self.add_expr_to_tla(&pr.id);
                        self.add_one_token_to_tla(" |-> ");
                        let s = sub_expr(self.self_ctx("procedure"));
                        let e =
                            self.add_subscripts_to_expr(&d.val, s.as_ref(), &empty_changed())?;
                        self.add_expr_to_tla(&e);
                        self.add_one_token_to_tla("]");
                    } else {
                        let mut subexpr = pr.id.borrow().clone_and_normalize();
                        let mut expr = TLAExpr::new();
                        expr.add_line();
                        expr.add_token(TLAToken::new("[", 0, BUILTIN).tok());
                        expr.add_token(TLAToken::new("CHOOSE", 1, BUILTIN).tok());
                        expr.add_token(TLAToken::new("self", 8, IDENT).tok());
                        expr.add_token(TLAToken::new("\\in ", 13, BUILTIN).tok());
                        expr.normalize();
                        expr.origin = subexpr.origin;
                        subexpr.prepend(&expr, 1).map_err(|e| e.msg_only())?;
                        let mut expr = TLAExpr::new();
                        expr.add_line();
                        expr.add_token(TLAToken::new(":", 0, BUILTIN).tok());
                        expr.add_token(TLAToken::new("TRUE", 2, BUILTIN).tok());
                        expr.add_token(TLAToken::new("]", 6, BUILTIN).tok());
                        expr.prepend(&subexpr, 1).map_err(|e| e.msg_only())?;
                        let expr = expr_of(expr);
                        is = d.var.clone();
                        is.push_str(" \\in [");
                        self.add_one_token_to_tla(&is);
                        self.add_expr_to_tla(&pr.id);
                        self.add_one_token_to_tla(" -> ");
                        let e =
                            self.add_subscripts_to_expr(&d.val, Some(&expr), &empty_changed())?;
                        self.add_expr_to_tla(&e);
                        self.add_one_token_to_tla("]");
                    }
                    self.end_current_line_of_tla();
                    is = nspaces(col);
                }
            }
        }
        if let Some(procs) = procs {
            if !procs.borrow().is_empty() {
                if self.mp {
                    is.push_str("/\\ stack = [self \\in ProcSet |-> << >>]");
                } else {
                    is.push_str("/\\ stack = << >>");
                }
                self.add_one_line_of_tla(&is);
                is = nspaces(col);
            }
        }
        if !self.omit_pc {
            if self.mp {
                let n = self.st.processes.len();
                let use_case = n != 1;
                if use_case {
                    is.push_str("/\\ pc = [self \\in ProcSet |-> CASE ");
                } else {
                    is.push_str("/\\ pc = [self \\in ProcSet |-> ");
                }
                let col_pc = jlen(&is) - 3;
                for p in 0..n {
                    let (is_eq, id, ipc) = {
                        let pe = &self.st.processes[p];
                        (pe.is_eq, pe.id.clone(), pe.i_pc.clone())
                    };
                    let ipc = ipc.unwrap_or_else(|| "null".into());
                    if use_case {
                        is.push_str("self ");
                        if is_eq {
                            is.push_str("= ");
                        } else {
                            is.push_str("\\in ");
                        }
                        self.add_one_token_to_tla(&is);
                        self.add_expr_to_tla(&id);
                        is = String::from(" -> \"");
                        is.push_str(&ipc);
                        if p == n - 1 {
                            is.push_str("\"]");
                        } else {
                            is.push('"');
                        }
                    } else {
                        is.push_str(&format!("\"{}\"]", ipc));
                    }
                    self.add_one_token_to_tla(&is);
                    self.end_current_line_of_tla();
                    is = nspaces(col_pc);
                    if p + 1 < n {
                        is.push_str("[] ");
                    }
                }
            } else {
                let ipc = self.st.i_pc.clone().unwrap_or_else(|| "null".into());
                is.push_str(&format!("/\\ pc = \"{}\"", ipc));
                self.add_one_line_of_tla(&is);
            }
        }
        self.add_one_line_of_tla("");
        Ok(())
    }

    fn gen_next(&mut self) {
        if self.omit_pc && !self.mp {
            return;
        }
        let no_done_disjunct = g(|g| g.no_done_disjunct);
        let mut next_s: Vec<String> = Vec::new();
        if !(no_done_disjunct || self.omit_stuttering_when_done) {
            self.add_one_line_of_tla(
                "(* Allow infinite stuttering to prevent deadlock on termination. *)",
            );
            let mut sb = String::from("Terminating == ");
            if self.mp {
                sb.push_str("/\\ \\A self \\in ProcSet: pc[self] = \"Done\"");
                self.add_one_line_of_tla(&sb);
                sb = nspaces(jlen("Terminating == "));
                sb.push_str("/\\ UNCHANGED vars");
            } else {
                sb.push_str("pc = \"Done\" /\\ UNCHANGED vars");
            }
            self.add_one_line_of_tla(&sb);
            self.add_one_line_of_tla("");
        }
        let mut sb = String::new();
        let max = self.wrap_column - jlen("Next == \\/ ");
        for a in &self.next_step {
            if jlen(a) + jlen(" \\/ ") + jlen(&sb) > max {
                next_s.push(sb.clone());
                sb = String::new();
            }
            if !sb.is_empty() {
                sb.push_str(" \\/ ");
            }
            sb.push_str(a);
        }
        if !sb.is_empty() {
            next_s.push(sb);
        }
        let mut next_ss: Vec<String> = Vec::new();
        let next_ss_start = "(\\E self \\in ProcSet: ";
        let mut sb = String::new();
        let max = self.wrap_column - jlen("Next == \\/ (\\E self \\in ProcSet: \\/ ");
        if self.mp && !self.st.procs.is_empty() {
            for p in &self.st.procs {
                if jlen(&p.name) + jlen("(self) \\/ ") + jlen(&sb) > max {
                    next_ss.push(sb.clone());
                    sb = String::new();
                }
                if !sb.is_empty() {
                    sb.push_str(" \\/ ");
                }
                sb.push_str(&p.name);
                sb.push_str("(self)");
            }
            if !sb.is_empty() {
                next_ss.push(format!("{})", sb));
            }
        }
        let mut next_ssp: Vec<Vec<String>> = Vec::new();
        if self.mp && !self.st.processes.is_empty() {
            for p in &self.st.processes {
                if p.is_eq {
                    continue;
                }
                let mut vec = Vec::new();
                let mut sb = String::from("(\\E self \\in ");
                let sv = p.id.borrow().to_string_vector();
                let col = jlen(&sb);
                sb.push_str(&sv[0]);
                for s in sv.iter().skip(1) {
                    vec.push(sb.clone());
                    sb = nspaces(col);
                    sb.push_str(s);
                }
                sb.push_str(": ");
                sb.push_str(&p.name);
                sb.push_str("(self))");
                vec.push(sb);
                next_ssp.push(vec);
            }
        }
        let mut sb = String::from("Next == ");
        let col = jlen(&sb) + 2;
        for s in &next_s {
            sb.push_str(s);
            self.add_one_line_of_tla(&sb);
            sb = format!("{} \\/ ", nspaces(col));
        }
        if !next_ss.is_empty() {
            sb.push_str(next_ss_start);
            let col2 = jlen(&sb);
            if next_ss.len() > 1 {
                sb.push_str(" \\/ ");
            }
            for s in &next_ss {
                sb.push_str(s);
                self.add_one_line_of_tla(&sb);
                sb = format!("{} \\/ ", nspaces(col2));
            }
            sb = format!("{} \\/ ", nspaces(col));
        }
        for (i, v) in next_ssp.iter().enumerate() {
            for line in v {
                sb.push_str(line);
                self.add_one_line_of_tla(&sb);
                if next_s.is_empty() && next_ss.is_empty() && i == 0 {
                    sb = nspaces(col - 2);
                } else {
                    sb = nspaces(col + 4);
                }
            }
            sb = format!("{} \\/ ", nspaces(col));
        }
        if !(no_done_disjunct || self.omit_stuttering_when_done) {
            sb.push_str("Terminating");
            self.add_one_line_of_tla(&sb);
        }
        self.add_one_line_of_tla("");
    }

    fn gen_spec(&mut self) {
        let (fairness_option, fair_algorithm) =
            g(|g| (g.fairness_option.clone(), g.fair_algorithm));
        let safety_formula = "Init /\\ [][Next]_vars";
        if fairness_option == "nof" || (!self.mp && fairness_option.is_empty()) {
            self.add_one_line_of_tla(&format!("Spec == {}", safety_formula));
            self.add_one_line_of_tla("");
            return;
        }
        let mut wf_next_conj = false;
        if fairness_option == "wfNext"
            || fair_algorithm
            || (!self.mp && (fairness_option == "wf" || fairness_option == "sf"))
        {
            wf_next_conj = true;
        }
        let mut proc_fairness_formulas: Vec<ProcessFairness> = Vec::new();
        if self.mp {
            for p in &self.st.processes {
                let p_ast = p.ast.borrow().process().clone();
                let fairness = p_ast.fairness;
                if fairness == UNFAIR_PROC {
                    continue;
                }
                let xf = if fairness == WF_PROC { "WF" } else { "SF" };
                let p_self = p.id.borrow().to_string_vector();
                let mut make_let_in = false;
                let mut q_self = "self".to_string();
                if p.is_eq {
                    if p_self.len() > 1 {
                        make_let_in = true;
                    } else {
                        q_self = p_self[0].clone();
                    }
                }
                let mut prefix = Vec::new();
                if make_let_in || !p.is_eq {
                    let prefix_size = p_self.len();
                    let (prefix_begin, prefix_end) = if p.is_eq {
                        ("LET self == ", "")
                    } else {
                        ("\\A self \\in ", " : ")
                    };
                    let padding = nspaces(jlen(prefix_begin));
                    for (j, l) in p_self.iter().enumerate() {
                        let mut line = if j == 0 {
                            format!("{}{}", prefix_begin, l)
                        } else {
                            format!("{}{}", padding, l)
                        };
                        if j == prefix_size - 1 {
                            line.push_str(prefix_end);
                        }
                        prefix.push(line);
                    }
                    if make_let_in {
                        prefix.push("IN ".into());
                    }
                }
                let minus_fmt = |minus: &[String], q_self: &str| -> String {
                    let mut s = String::new();
                    if !minus.is_empty() {
                        s.push_str("(pc[");
                        s.push_str(q_self);
                        if minus.len() == 1 {
                            s.push_str("] # \"");
                            s.push_str(&minus[0]);
                            s.push('"');
                        } else {
                            s.push_str("] \\notin {\"");
                            for (j, m) in minus.iter().enumerate() {
                                s.push_str(m);
                                if j == minus.len() - 1 {
                                    s.push_str("\"}");
                                } else {
                                    s.push_str("\", \"");
                                }
                            }
                        }
                        s.push_str(") /\\ ");
                    }
                    s
                };
                let mut wf_sb = format!("{}_vars(", xf);
                wf_sb.push_str(&minus_fmt(&p_ast.minus_labels.borrow(), &q_self));
                let p_name = if !p.is_eq {
                    format!("{}(self)", p.name)
                } else {
                    p.name.clone()
                };
                wf_sb.push_str(&p_name);
                wf_sb.push(')');
                let plus = p_ast.plus_labels.borrow().clone();
                let sf_sb = if xf == "WF" && !plus.is_empty() {
                    let mut s = String::new();
                    for (j, l) in plus.iter().enumerate() {
                        if j != 0 {
                            s.push_str(" /\\ ");
                        }
                        s.push_str("SF_vars(");
                        s.push_str(l);
                        if !p.is_eq {
                            s.push_str("(self)");
                        }
                        s.push(')');
                    }
                    Some(s)
                } else {
                    None
                };
                let mut prcd_formulas = Vec::new();
                for original_name in p_ast.procedures_called.borrow().iter() {
                    let name = self.st.use_this(PROCEDURE, original_name, "");
                    let procedure_index = self.st.find_proc(&name);
                    if procedure_index >= self.st.procs.len() {
                        crate::debug::runtime_exception("ArrayIndexOutOfBoundsException");
                    }
                    let pe = &self.st.procs[procedure_index];
                    let prc_ast = pe.ast.borrow().procedure().clone();
                    let mut wf_prc_sb = format!("{}_vars(", xf);
                    wf_prc_sb.push_str(&minus_fmt(&prc_ast.minus_labels.borrow(), &q_self));
                    wf_prc_sb.push_str(&format!("{}({})", pe.name, q_self));
                    wf_prc_sb.push(')');
                    let pplus = prc_ast.plus_labels.borrow().clone();
                    let sf_prc_sb = if xf == "WF" && !pplus.is_empty() {
                        let mut s = String::new();
                        for (j, l) in pplus.iter().enumerate() {
                            if j != 0 {
                                s.push_str(" /\\ ");
                            }
                            s.push_str("SF_vars(");
                            s.push_str(l);
                            s.push_str(&format!("({})", q_self));
                            s.push(')');
                        }
                        Some(s)
                    } else {
                        None
                    };
                    prcd_formulas.push(FormulaPair {
                        wf: wf_prc_sb,
                        sf: sf_prc_sb,
                    });
                }
                proc_fairness_formulas.push(ProcessFairness {
                    prefix,
                    body_formulas: FormulaPair {
                        wf: wf_sb,
                        sf: sf_sb,
                    },
                    prcd_formulas,
                });
            }
        }
        if !wf_next_conj && proc_fairness_formulas.is_empty() {
            self.add_one_line_of_tla(&format!("Spec == {}", safety_formula));
            self.add_one_line_of_tla("");
            return;
        }
        self.add_one_line_of_tla(&format!("Spec == /\\ {}", safety_formula));
        let indent = jlen("Spec == /\\ ");
        if wf_next_conj {
            self.add_one_line_of_tla("        /\\ WF_vars(Next)");
        }
        for pf in &proc_fairness_formulas {
            let s = format!("        /\\ {}", pf.format(indent, self.wrap_column));
            for l in java_split_nl(&s) {
                self.add_one_line_of_tla(&l);
            }
        }
        self.add_one_line_of_tla("");
    }

    fn gen_termination(&mut self) {
        if self.omit_pc || self.omit_stuttering_when_done {
            return;
        }
        let mut sb = String::from("Termination == <>(");
        if self.mp {
            sb.push_str("\\A self \\in ProcSet: pc[self]");
        } else {
            sb.push_str("pc");
        }
        sb.push_str(" = \"Done\")");
        self.add_one_line_of_tla(&sb);
        self.add_one_line_of_tla("");
    }

    /// `PcalTLAGen.AddSubscriptsToExpr`
    fn add_subscripts_to_expr(
        &self,
        exprn: &Expr,
        sub: Option<&Expr>,
        c: &Changed,
    ) -> PResult<Expr> {
        let mut expr_vec: Vec<Expr> = Vec::new();
        let mut string_vec: Vec<String> = Vec::new();
        let mut expr = exprn.borrow().clone_and_normalize();
        for tv in &expr.tokens {
            for tok in tv {
                let t = tok.borrow();
                let prime = t.ttype == IDENT && c.is_changed(&t.string);
                let subr = sub.is_some()
                    && (t.ttype == ADDED
                        || (self.mp
                            && t.ttype == IDENT
                            && (self.is_procedure_var(&t.string)
                                || self.is_process_set_var(&t.string))));
                if (subr || prime) && !string_vec.contains(&t.string) {
                    string_vec.push(t.string.clone());
                    let mut exp = TLAExpr::new();
                    exp.add_line();
                    let mut nt = t.clone();
                    nt.source = None;
                    nt.column = 0;
                    exp.add_token(nt.tok());
                    if prime {
                        exp.add_token_offset(TLAToken::new("'", 0, BUILTIN).tok(), 0);
                    }
                    if subr {
                        let mut subexp = sub.unwrap().borrow().clone_and_normalize();
                        exp.normalize();
                        subexp.prepend(&exp, 0).map_err(|e| e.msg_only())?;
                        exp = subexp;
                    }
                    expr_vec.push(expr_of(exp));
                }
            }
        }
        if !expr_vec.is_empty() {
            expr.substitute_for_all(&expr_vec, &string_vec, false)
                .map_err(|e| e.msg_only())?;
        }
        Ok(expr_of(expr))
    }

    /// `PcalTLAGen.Self(context)`
    fn self_ctx(&self, context: &str) -> Option<Expr> {
        if self.mp {
            if context == "procedure" {
                Some(self_as_expr())
            } else {
                self.self_.clone()
            }
        } else {
            None
        }
    }

    fn add_one_token_to_tla(&mut self, token: &str) {
        self.tlacode_next_line.push_str(token);
    }

    fn add_one_line_of_tla(&mut self, line: &str) {
        self.end_current_line_of_tla();
        if line.is_empty() {
            self.tlacode.push(String::new());
            return;
        }
        self.add_one_token_to_tla(line);
        self.end_current_line_of_tla();
    }

    fn end_current_line_of_tla(&mut self) {
        if !self.tlacode_next_line.is_empty() {
            let l = std::mem::take(&mut self.tlacode_next_line);
            self.tlacode.push(l);
        }
    }

    fn add_expr_to_tla(&mut self, expr: &Expr) {
        let sv = expr.borrow().to_string_vector();
        let indent = jlen(&self.tlacode_next_line);
        let mut next_line = 0usize;
        let first = |sv: &Vec<String>| -> String {
            match sv.first() {
                Some(s) => s.clone(),
                None => crate::debug::runtime_exception("ArrayIndexOutOfBoundsException"),
            }
        };
        if indent != 0 {
            let s0 = first(&sv);
            self.tlacode_next_line.push_str(&s0);
            next_line = 1;
            if sv.len() > 1 {
                self.end_current_line_of_tla();
            }
        }
        if sv.len() > 1 {
            let spaces = nspaces(indent);
            while next_line < sv.len() - 1 {
                self.tlacode.push(format!("{}{}", spaces, sv[next_line]));
                next_line += 1;
            }
            self.tlacode_next_line = format!("{}{}", spaces, sv[next_line]);
        } else if indent == 0 {
            let s0 = first(&sv);
            self.tlacode_next_line.push_str(&s0);
        }
    }
}

//! Port of `pcal.ParseAlgorithm`.

use crate::ast::*;
use crate::charreader::PcalCharReader;
use crate::debug::{self, PResult, PcalError};
use crate::expr::{expr_of, jlen, Expr, IntPair, PCalLocation, Region, TLAExpr, IDENT};
use crate::params::{self, g, version_to_number};
use crate::tokenize::Tokenizer;
use std::collections::HashSet;

pub struct Parser {
    reader: PcalCharReader,
    tk: Tokenizer,
    pub current_procedure: Option<String>,
    plus_labels: StrVec,
    minus_labels: StrVec,
    procedures_called: StrVec,
    goto_used: bool,
    goto_done_used: bool,
    pub omit_pc: bool,
    pub omit_stuttering_when_done: bool,
    pub has_default_initialization: bool,
    has_label: bool,
    all_labels: HashSet<String>,
    next_label_num: i32,
    added_labels: Vec<String>,
    added_labels_locs: Vec<String>,
    procedures: NodeVec,
    p_syntax: bool,
    c_syntax: bool,
    in_get_macro: bool,
    get_label_location: Option<PCalLocation>,
    lat: [String; 10],
    lat_size: usize,
    cur_tok_col: [i32; 10],
    cur_tok_line: [i32; 10],
    last_tok_col: i32,
    last_tok_line: i32,
    last_tok_string: String,
}

fn last_of(v: &NodeVec) -> Node {
    let b = v.borrow();
    match b.last() {
        Some(n) => n.clone(),
        None => debug::runtime_exception("ArrayIndexOutOfBoundsException"),
    }
}

fn first_of(v: &NodeVec) -> Node {
    let b = v.borrow();
    match b.first() {
        Some(n) => n.clone(),
        None => debug::runtime_exception("ArrayIndexOutOfBoundsException"),
    }
}

fn expr_origin_end(e: &Expr) -> PCalLocation {
    match e.borrow().origin {
        Some(r) => r.end,
        None => debug::runtime_exception("NullPointerException"),
    }
}

fn node_origin(n: &Node) -> Region {
    n.borrow().origin_nn()
}

fn is_in(elt: &str, set: &[String]) -> bool {
    set.iter().any(|s| s == elt)
}

fn has_empty_intersection(s: &[String], t: &[String]) -> bool {
    !t.iter().any(|x| is_in(x, s))
}

fn union(s: &[String], t: &[String]) -> Vec<String> {
    let mut result = s.to_vec();
    for x in t {
        if !is_in(x, &result) {
            result.push(x.clone());
        }
    }
    result
}

impl Parser {
    /// `ParseAlgorithm.Init`
    pub fn new(reader: PcalCharReader) -> Self {
        let old = g(|g| g.input_version_number) < version_to_number("1.5");
        Parser {
            reader,
            tk: Tokenizer::new(),
            current_procedure: None,
            plus_labels: new_vec(),
            minus_labels: new_vec(),
            procedures_called: new_vec(),
            goto_used: false,
            goto_done_used: false,
            omit_pc: !old,
            omit_stuttering_when_done: !old,
            has_default_initialization: false,
            has_label: false,
            all_labels: HashSet::new(),
            next_label_num: 1,
            added_labels: Vec::new(),
            added_labels_locs: Vec::new(),
            procedures: new_vec(),
            p_syntax: false,
            c_syntax: false,
            in_get_macro: false,
            get_label_location: None,
            lat: Default::default(),
            lat_size: 0,
            cur_tok_col: [0; 10],
            cur_tok_line: [0; 10],
            last_tok_col: 0,
            last_tok_line: 0,
            last_tok_string: String::new(),
        }
    }

    fn parsing_error<T>(&self, msg: &str) -> PResult<T> {
        Err(PcalError::new(format!(
            "{}\n    line {}, column {}",
            msg, self.last_tok_line, self.last_tok_col
        )))
    }

    fn sync_globals(&self) {
        g(|g| {
            g.omit_pc = self.omit_pc;
            g.omit_stuttering_when_done = self.omit_stuttering_when_done;
            g.has_default_initialization = self.has_default_initialization;
        });
    }

    /// `ParseAlgorithm.getAlgorithm`. Java runtime exceptions raised while
    /// parsing are reported as "Unknown error at or before".
    pub fn get_algorithm(&mut self, fair_algorithm: bool) -> PResult<Node> {
        let r = debug::catch_runtime(|| self.get_algorithm_inner(fair_algorithm));
        let res = match r {
            Ok(res) => res,
            Err(payload) => {
                if payload.is::<debug::ReportBugError>() {
                    self.sync_globals();
                    std::panic::resume_unwind(payload);
                }
                self.parsing_error("Unknown error at or before")
            }
        };
        self.sync_globals();
        res
    }

    fn get_algorithm_inner(&mut self, fair_algorithm: bool) -> PResult<Node> {
        if fair_algorithm {
            let next_token = self.get_alg_token()?;
            if next_token != params::BEGIN_FAIR_ALG2 {
                return self.parsing_error(&format!(
                    "`{}' not followed by `{}'",
                    params::BEGIN_FAIR_ALG,
                    params::BEGIN_FAIR_ALG2
                ));
            }
            g(|g| g.fair_algorithm = true);
        }
        let name = self.get_alg_token()?;
        if self.peek_at_alg_token(1)? == "{" {
            self.c_syntax = true;
            self.must_gobble_this("{")?;
        } else {
            self.p_syntax = true;
        }
        let mut vdecls = new_vec();
        if self.peek_at_alg_token(1)? == "variable" || self.peek_at_alg_token(1)? == "variables" {
            vdecls = self.get_var_decls()?;
        }
        let mut defs = crate::expr::new_expr();
        if self.peek_at_alg_token(1)? == "define" {
            self.must_gobble_this("define")?;
            if self.c_syntax {
                self.gobble_this("{", &[])?;
            }
            defs = self.get_define_expr()?;
            if self.p_syntax {
                self.gobble_this("end", &[])?;
                self.gobble_this("define", &[])?;
            } else {
                self.gobble_this("}", &[])?;
            }
            self.gobble_this(";", &[])?;
        }
        let macros: NodeVec = new_vec();
        while self.peek_at_alg_token(1)? == "macro" {
            let m = self.get_macro(&macros)?;
            macros.borrow_mut().push(m);
        }
        while self.peek_at_alg_token(1)? == "procedure" {
            let p = self.get_procedure()?;
            self.procedures.borrow_mut().push(p);
            self.omit_pc = false;
        }
        let (alg_line, alg_col) = g(|g| (g.alg_line, g.alg_column));
        if (self.peek_at_alg_token(1)? == "fair"
            && (self.peek_at_alg_token(2)? == "process"
                || (self.peek_at_alg_token(2)? == "+" && self.peek_at_alg_token(3)? == "process")))
            || self.peek_at_alg_token(1)? == "process"
        {
            let multiproc_begin = PCalLocation::new(alg_line, alg_col);
            let procs: NodeVec = new_vec();
            let prcds = self.procedures.clone();
            while self.peek_at_alg_token(1)? == "fair" || self.peek_at_alg_token(1)? == "process" {
                let mut fairness = UNFAIR_PROC;
                if self.peek_at_alg_token(1)? == "fair" {
                    self.must_gobble_this("fair")?;
                    if self.peek_at_alg_token(1)? == "+" {
                        self.must_gobble_this("+")?;
                        fairness = SF_PROC;
                    } else {
                        fairness = WF_PROC;
                    }
                } else {
                    let fo = g(|g| g.fairness_option.clone());
                    if fo == "wf" {
                        fairness = WF_PROC;
                    } else if fo == "sf" {
                        fairness = SF_PROC;
                    }
                }
                let proc_ = self.get_process()?;
                proc_.borrow_mut().process_mut().fairness = fairness;
                procs.borrow_mut().push(proc_);
            }
            if self.p_syntax {
                self.gobble_this("end", &[])?;
                self.gobble_this("algorithm", &[])?;
            } else {
                self.gobble_this("}", &[])?;
            }
            check_for_duplicate_macros(&macros)?;
            let mut omit_stuttering_when_done_value = false;
            let proc_list: Vec<Node> = procs.borrow().clone();
            for proc_ in &proc_list {
                let body = proc_.borrow().process().body.clone();
                self.expand_macros_in_stmt_seq(&body, &macros)?;
                self.add_labels_to_stmt_seq(&body)?;
                let nb = self.make_labeled_stmt_seq(&body)?;
                proc_.borrow_mut().process_mut().body = nb.clone();
                self.omit_stuttering_when_done = true;
                self.check_body(&nb);
                omit_stuttering_when_done_value =
                    omit_stuttering_when_done_value || self.omit_stuttering_when_done;
            }
            self.omit_stuttering_when_done = omit_stuttering_when_done_value;
            let prcd_list: Vec<Node> = prcds.borrow().clone();
            for prcd in &prcd_list {
                let (pname, body) = {
                    let b = prcd.borrow();
                    let p = b.procedure();
                    (p.name.clone(), p.body.clone())
                };
                self.current_procedure = Some(pname);
                self.expand_macros_in_stmt_seq(&body, &macros)?;
                self.add_labels_to_stmt_seq(&body)?;
                let nb = self.make_labeled_stmt_seq(&body)?;
                prcd.borrow_mut().procedure_mut().body = nb;
            }
            if !self.added_labels.is_empty() {
                if !g(|g| g.label_flag) {
                    self.added_messages_error()?;
                }
                if g(|g| g.report_labels_flag) {
                    self.report_labels();
                } else {
                    debug::report_info("Labels added.");
                }
            }
            if self.goto_done_used {
                self.omit_pc = false;
                self.omit_stuttering_when_done = false;
            }
            if self.goto_used {
                self.omit_pc = false;
            }
            let mut mp = Ast::new(Kind::Multiprocess(Multiprocess {
                name,
                decls: vdecls,
                defs,
                macros,
                prcds,
                procs,
            }));
            mp.origin = Some(Region::new(multiproc_begin, self.get_last_location_end()));
            Ok(mp.node())
        } else {
            let uniproc_begin = PCalLocation::new(alg_line, alg_col);
            let prcds = self.procedures.clone();
            if g(|g| g.input_version_number) == version_to_number("1.5")
                && self.peek_at_alg_token(1)? == "fair"
            {
                self.gobble_this("fair", &[])?;
                if self.peek_at_alg_token(1)? == "+" {
                    self.gobble_this("+", &[])?;
                }
                g(|g| g.fairness_option = "wf".into());
            }
            if fair_algorithm {
                let fo = g(|g| g.fairness_option.clone());
                if !fo.is_empty() && fo != "wf" && fo != "wfNext" {
                    debug::report_warning(&format!(
                        "Option `{}' specified for --fair algorithm.",
                        fo
                    ));
                }
                g(|g| g.fairness_option = "wf".into());
            }
            self.gobble_begin_or_left_brace()?;
            let body = self.get_stmt_seq()?;
            check_for_duplicate_macros(&macros)?;
            self.expand_macros_in_stmt_seq(&body, &macros)?;
            let prcd_list: Vec<Node> = prcds.borrow().clone();
            for prcd in &prcd_list {
                let (pname, pbody) = {
                    let b = prcd.borrow();
                    let p = b.procedure();
                    (p.name.clone(), p.body.clone())
                };
                self.current_procedure = Some(pname);
                self.expand_macros_in_stmt_seq(&pbody, &macros)?;
                self.add_labels_to_stmt_seq(&pbody)?;
                let nb = self.make_labeled_stmt_seq(&pbody)?;
                prcd.borrow_mut().procedure_mut().body = nb;
            }
            if self.c_syntax {
                self.gobble_this("}", &[])?;
                self.gobble_this("}", &[])?;
            } else {
                self.gobble_this("end", &[])?;
                self.gobble_this("algorithm", &[])?;
            }
            self.add_labels_to_stmt_seq(&body)?;
            let body = self.make_labeled_stmt_seq(&body)?;
            if !self.added_labels.is_empty() {
                if self.has_label && !g(|g| g.label_flag) {
                    self.added_messages_error()?;
                }
                if g(|g| g.report_labels_flag) {
                    self.report_labels();
                } else {
                    debug::report_info("Labels added.");
                }
            }
            if self.goto_used {
                self.omit_pc = false;
            }
            if self.goto_done_used {
                self.omit_pc = false;
                self.omit_stuttering_when_done = false;
            } else {
                self.check_body(&body);
            }
            let mut up = Ast::new(Kind::Uniprocess(Uniprocess {
                name,
                decls: vdecls,
                defs,
                macros,
                prcds,
                body,
            }));
            up.origin = Some(Region::new(uniproc_begin, self.get_last_location_end()));
            Ok(up.node())
        }
    }

    fn check_body(&mut self, body: &NodeVec) {
        let body = body.borrow().clone();
        if body.is_empty() {
            return;
        }
        if body.len() > 1 || body[0].borrow().k() != K::LabeledStmt {
            self.omit_pc = false;
            self.omit_stuttering_when_done = false;
            return;
        }
        let stmts = body[0].borrow().labeled_stmt().stmts.borrow().clone();
        if stmts.is_empty() {
            return;
        }
        if stmts.len() > 1 || stmts[0].borrow().k() != K::While {
            self.omit_pc = false;
            self.omit_stuttering_when_done = false;
            return;
        }
        let w = stmts[0].borrow().while_().clone();
        let test = w.test.borrow();
        if test.tokens.len() != 1 {
            self.omit_pc = false;
            self.omit_stuttering_when_done = false;
            return;
        }
        let line = &test.tokens[0];
        if line.len() != 1 {
            self.omit_pc = false;
            self.omit_stuttering_when_done = false;
            return;
        }
        if line[0].borrow().string != "TRUE" {
            self.omit_pc = false;
            self.omit_stuttering_when_done = false;
            return;
        }
        if !w.lab_do.borrow().is_empty() {
            self.omit_pc = false;
        }
        for obj in w.unlab_do.borrow().iter() {
            let k = obj.borrow().k();
            if k == K::LabelIf || k == K::LabelEither || k == K::LabeledStmt {
                self.omit_pc = false;
                return;
            }
        }
    }

    fn added_messages_error(&self) -> PResult<()> {
        let mut msg = if self.added_labels.len() > 1 {
            "Missing labels at the following locations:".to_string()
        } else {
            "Missing label at the following location:".to_string()
        };
        for loc in &self.added_labels_locs {
            msg.push_str("\n     ");
            msg.push_str(loc);
        }
        Err(PcalError::new(msg))
    }

    fn report_labels(&self) {
        if self.added_labels.len() > 1 {
            debug::report_info("The following labels were added:");
        } else {
            debug::report_info("The following label was added:");
        }
        for (l, loc) in self.added_labels.iter().zip(self.added_labels_locs.iter()) {
            debug::report_info(&format!("  {} at {}", l, loc));
        }
    }

    fn get_procedure(&mut self) -> PResult<Node> {
        self.gobble_this("procedure", &[])?;
        let begin_loc = self.get_last_location_start();
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        let name = self.get_alg_token()?;
        self.current_procedure = Some(name.clone());
        self.plus_labels = new_vec();
        self.minus_labels = new_vec();
        self.procedures_called = new_vec();
        self.gobble_this("(", &[])?;
        let params_ = new_vec();
        let mut look_for_comma = false;
        while self.peek_at_alg_token(1)? != ")" {
            if look_for_comma {
                self.gobble_this(",", &[])?;
            }
            let pv = self.get_pvar_decl()?;
            params_.borrow_mut().push(pv);
            look_for_comma = true;
        }
        self.must_gobble_this(")")?;
        let decls = if self.peek_at_alg_token(1)? == "begin" || self.peek_at_alg_token(1)? == "{" {
            new_vec()
        } else {
            self.get_pvar_decls()?
        };
        self.gobble_begin_or_left_brace()?;
        let body = self.get_stmt_seq()?;
        self.gobble_end_or_right_brace("procedure")?;
        let end_loc = self.get_last_location_end();
        if self.peek_at_alg_token(1)? == ";" {
            self.get_alg_token()?;
        }
        self.current_procedure = None;
        let mut a = Ast::new(Kind::Procedure(Procedure {
            name,
            minus_labels: self.minus_labels.clone(),
            plus_labels: self.plus_labels.clone(),
            procedures_called: self.procedures_called.clone(),
            params: params_,
            decls,
            body,
        }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(begin_loc, end_loc));
        Ok(a.node())
    }

    fn get_process(&mut self) -> PResult<Node> {
        self.gobble_this("process", &[])?;
        let begin_loc = self.get_last_location_start();
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        if self.c_syntax {
            self.gobble_this("(", &[])?;
        }
        let name = self.get_alg_token()?;
        let is_eq = self.gobble_equal_or_if()?;
        let id = self.get_expr()?;
        self.plus_labels = new_vec();
        self.minus_labels = new_vec();
        self.procedures_called = new_vec();
        if self.c_syntax {
            self.gobble_this(")", &[])?;
        }
        if id.borrow().tokens.is_empty() {
            return self.parsing_error("Empty process id at ");
        }
        let decls = if self.peek_at_alg_token(1)? == "begin" || self.peek_at_alg_token(1)? == "{" {
            new_vec()
        } else {
            self.get_var_decls()?
        };
        self.gobble_begin_or_left_brace()?;
        let body = self.get_stmt_seq()?;
        self.gobble_end_or_right_brace("process")?;
        let end_loc = self.get_last_location_end();
        if self.peek_at_alg_token(1)? == ";" {
            self.get_alg_token()?;
        }
        let mut p = new_process();
        p.name = name;
        p.is_eq = is_eq;
        p.id = id;
        p.decls = decls;
        p.body = body;
        p.plus_labels = self.plus_labels.clone();
        p.minus_labels = self.minus_labels.clone();
        p.procedures_called = self.procedures_called.clone();
        let mut a = Ast::new(Kind::Process(p));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(begin_loc, end_loc));
        Ok(a.node())
    }

    fn get_pvar_decls(&mut self) -> PResult<NodeVec> {
        let tok = self.peek_at_alg_token(1)?;
        if tok == "variables" {
            self.must_gobble_this("variables")?;
        } else {
            self.gobble_this("variable", &[])?;
        }
        let result = new_vec();
        while !(self.peek_at_alg_token(1)? == "begin" || self.peek_at_alg_token(1)? == "{") {
            let d = self.get_pvar_decl()?;
            result.borrow_mut().push(d);
            self.gobble_comma_or_semicolon()?;
        }
        Ok(result)
    }

    fn get_pvar_decl(&mut self) -> PResult<Node> {
        let var = self.get_alg_token()?;
        let begin_loc = self.get_last_location_start();
        let mut end_loc = self.get_last_location_end();
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        let mut val = default_var_init();
        if self.peek_at_alg_token(1)? == "=" {
            self.gobble_this("=", &[])?;
            val = self.get_expr()?;
            end_loc = expr_origin_end(&val);
            if val.borrow().tokens.is_empty() {
                return self.parsing_error("Missing expression at ");
            }
        } else {
            self.has_default_initialization = true;
        }
        let mut a = Ast::new(Kind::PVarDecl(PVarDecl { var, val }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(begin_loc, end_loc));
        Ok(a.node())
    }

    fn get_var_decls(&mut self) -> PResult<NodeVec> {
        let tok = self.peek_at_alg_token(1)?;
        if tok == "variables" {
            self.must_gobble_this("variables")?;
        } else {
            self.gobble_this("variable", &[])?;
        }
        let result = new_vec();
        loop {
            let t = self.peek_at_alg_token(1)?;
            if matches!(
                t.as_str(),
                "begin" | "{" | "procedure" | "process" | "fair" | "define" | "macro"
            ) {
                break;
            }
            let d = self.get_var_decl()?;
            result.borrow_mut().push(d);
        }
        Ok(result)
    }

    fn get_var_decl(&mut self) -> PResult<Node> {
        let var = self.get_alg_token()?;
        let begin_loc = self.get_last_location_start();
        let mut end_loc = self.get_last_location_end();
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        let mut val = default_var_init();
        let mut is_eq = true;
        let t = self.peek_at_alg_token(1)?;
        if t == "=" || t == "\\in" || t == "∈" {
            is_eq = self.gobble_equal_or_if()?;
            val = self.get_expr()?;
            end_loc = expr_origin_end(&val);
            if val.borrow().tokens.is_empty() {
                return self.parsing_error("Missing expression at ");
            }
        } else {
            self.has_default_initialization = true;
        }
        self.gobble_comma_or_semicolon()?;
        let mut a = Ast::new(Kind::VarDecl(VarDecl { var, is_eq, val }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(begin_loc, end_loc));
        Ok(a.node())
    }

    fn get_expr(&mut self) -> PResult<Expr> {
        self.get_expr_internal(false)
    }

    fn get_define_expr(&mut self) -> PResult<Expr> {
        self.get_expr_internal(true)
    }

    fn get_expr_internal(&mut self, define_block: bool) -> PResult<Expr> {
        if self.lat_size != 0 {
            debug::report_bug("ParseAlgorithm: GetExpr called after lookahead");
        }
        let mut result = if define_block {
            self.tk.tokenize_define_block(&mut self.reader)
        } else {
            self.tk.tokenize_expr(&mut self.reader)
        }
        .map_err(|e| e.msg_only())?;
        self.lat[self.lat_size] = self.tk.delimiter.clone();
        self.cur_tok_col[self.lat_size] = self.tk.delimiter_col;
        self.cur_tok_line[self.lat_size] = self.tk.delimiter_line;
        self.lat_size += 1;
        if !result.tokens.is_empty() {
            let begin = match result.tokens[0][0].borrow().source {
                Some(r) => r.begin,
                None => debug::runtime_exception("NullPointerException"),
            };
            let last_line = &result.tokens[result.tokens.len() - 1];
            if last_line.is_empty() {
                crate::expr::tla2tex_report_bug("Unexpected Event in ParseAlgorithm.GetExpr");
            }
            let end = match last_line[last_line.len() - 1].borrow().source {
                Some(r) => r.end,
                None => debug::runtime_exception("NullPointerException"),
            };
            result.origin = Some(Region::new(begin, end));
        } else {
            result.origin = None;
        }
        Ok(expr_of(result))
    }

    fn get_while(&mut self) -> PResult<Node> {
        self.must_gobble_this("while")?;
        let begin_loc = self.get_last_location_start();
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        if self.c_syntax {
            self.gobble_this("(", &[])?;
        }
        let test = self.get_expr()?;
        if self.c_syntax {
            self.gobble_this(")", &[])?;
        }
        if test.borrow().tokens.is_empty() {
            return self.parsing_error("Empty while test at ");
        }
        let unlab_do;
        if self.p_syntax {
            self.gobble_this("do", &[])?;
            unlab_do = self.get_stmt_seq()?;
            self.gobble_this("end", &[])?;
            self.gobble_this("while", &[])?;
            self.gobble_this(";", &[])?;
        } else {
            unlab_do = self.get_c_stmt()?;
        }
        if unlab_do.borrow().is_empty() {
            return self.parsing_error("Missing body of while statement at");
        }
        let end = node_origin(&last_of(&unlab_do)).end;
        let mut a = Ast::new(Kind::While(While {
            test,
            unlab_do,
            lab_do: new_vec(),
        }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(begin_loc, end));
        Ok(a.node())
    }

    fn get_label(&mut self) -> PResult<String> {
        let mut next_label = String::new();
        if self.is_label_next()? {
            next_label = self.get_alg_token()?;
            self.get_label_location = Some(PCalLocation::new(
                self.last_tok_line - 1,
                self.last_tok_col - 1,
            ));
            if self.in_get_macro {
                return self.parsing_error("A label may not appear in a macro.");
            }
            if next_label == "Done" {
                return self.parsing_error("Cannot use `Done' as a label.");
            }
            if next_label == "Error" {
                return self.parsing_error("Cannot use `Error' as a label.");
            }
            self.gobble_this(":", &[])?;
            self.has_label = true;
            self.all_labels.insert(next_label.clone());
            if self.peek_at_alg_token(1)? == "+" {
                self.gobble_this("+", &[])?;
                self.plus_labels.borrow_mut().push(next_label.clone());
                self.omit_pc = false;
            } else if self.peek_at_alg_token(1)? == "-" {
                self.gobble_this("-", &[])?;
                self.minus_labels.borrow_mut().push(next_label.clone());
                self.omit_pc = false;
            }
        }
        Ok(next_label)
    }

    fn get_stmt_seq(&mut self) -> PResult<NodeVec> {
        let result: NodeVec = new_vec();
        let mut tok = self.peek_at_alg_token(1)?;
        while !((self.p_syntax && (tok == "end" || tok == "else" || tok == "elsif" || tok == "or"))
            || (self.c_syntax && tok == "}"))
        {
            let next_label = self.get_label()?;
            let label_loc = self.get_label_location;
            if self.c_syntax && self.peek_at_alg_token(1)? == "{" {
                let v = self.get_c_stmt_seq(&next_label)?;
                let items = v.borrow().clone();
                result.borrow_mut().extend(items);
            } else {
                let stmt = self.get_stmt()?;
                {
                    let mut s = stmt.borrow_mut();
                    s.lbl = next_label;
                    s.lbl_location = label_loc;
                }
                result.borrow_mut().push(stmt);
            }
            tok = self.peek_at_alg_token(1)?;
        }
        if self.c_syntax && result.borrow().is_empty() {
            return self.parsing_error("Empty statement list");
        }
        Ok(result)
    }

    fn get_stmt(&mut self) -> PResult<Node> {
        let next_tok = self.peek_at_alg_token(1)?;
        match next_tok.as_str() {
            "if" => return self.get_if(0),
            "either" => return self.get_either(),
            "with" => return self.get_with(0),
            "when" => return self.get_when(true),
            "await" => return self.get_when(false),
            "print" => return self.get_print_s(),
            "assert" => return self.get_assert(),
            "skip" => return self.get_skip(),
            "call" => return self.get_call_or_call_return_or_call_goto(),
            "return" => return self.get_return(),
            "goto" => return self.get_goto(),
            "while" => return self.get_while(),
            _ => {}
        }
        if self.peek_past_alg_token(1)?.starts_with('(') {
            return self.get_macro_call();
        }
        self.get_assign()
    }

    fn get_c_stmt_seq(&mut self, lbl: &str) -> PResult<NodeVec> {
        let lbl_location = self.get_label_location;
        self.must_gobble_this("{")?;
        let sseq = self.get_stmt_seq()?;
        self.gobble_this("}", &[])?;
        self.gobble_this(";", &[])?;
        if !lbl.is_empty() {
            let first = first_of(&sseq);
            if !first.borrow().lbl.is_empty() {
                return Err(PcalError::at("Duplicate labeling of statement", &first));
            }
            let mut f = first.borrow_mut();
            f.lbl = lbl.to_string();
            f.lbl_location = lbl_location;
        }
        Ok(sseq)
    }

    fn get_c_stmt(&mut self) -> PResult<NodeVec> {
        let label = self.get_label()?;
        let label_location = self.get_label_location;
        if self.peek_at_alg_token(1)? == "{" {
            return self.get_c_stmt_seq(&label);
        }
        let stmt = self.get_stmt()?;
        {
            let mut s = stmt.borrow_mut();
            s.lbl = label;
            s.lbl_location = label_location;
        }
        Ok(vec_of(vec![stmt]))
    }

    fn is_label_next(&mut self) -> PResult<bool> {
        let tok = self.peek_at_alg_token(1)?;
        if matches!(
            tok.as_str(),
            "while"
                | "if"
                | "assert"
                | "print"
                | "else"
                | "elsif"
                | "either"
                | "or"
                | "end"
                | "with"
                | "when"
                | "await"
                | "skip"
                | "call"
                | "return"
                | "goto"
        ) {
            return Ok(false);
        }
        let tok: Vec<char> = self.reader.peek().chars().collect();
        if tok.is_empty() || tok[0] != ':' || (tok.len() > 1 && tok[1] == '=') {
            return Ok(false);
        }
        Ok(true)
    }

    fn get_if(&mut self, depth: i32) -> PResult<Node> {
        if depth == 0 {
            self.must_gobble_this("if")?;
        } else {
            self.must_gobble_this("elsif")?;
        }
        let begin_loc = self.get_last_location_start();
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        if self.c_syntax {
            self.gobble_this("(", &[])?;
        }
        let test = self.get_expr()?;
        if self.c_syntax {
            self.gobble_this(")", &[])?;
        }
        if test.borrow().tokens.is_empty() {
            return self.parsing_error("Empty if test at ");
        }

        let unlab_then = if self.p_syntax {
            self.gobble_this("then", &[])?;
            self.get_stmt_seq()?
        } else {
            self.get_c_stmt()?
        };
        let next_tok = self.peek_at_alg_token(1)?;
        let unlab_else: NodeVec;
        if self.p_syntax {
            if next_tok == "else" {
                self.must_gobble_this("else")?;
                unlab_else = self.get_stmt_seq()?;
            } else if next_tok == "elsif" {
                let inner_if = self.get_if(depth + 1)?;
                unlab_else = vec_of(vec![inner_if]);
            } else if next_tok == "end" {
                unlab_else = new_vec();
            } else {
                return self.parsing_error("Expecting \"else\", \"elsif\", or \"end\"");
            }
            if depth == 0 {
                self.gobble_this("end", &[])?;
                self.gobble_this("if", &[])?;
                self.gobble_this(";", &[])?;
            }
        } else if next_tok == "else" {
            self.must_gobble_this("else")?;
            unlab_else = self.get_c_stmt()?;
        } else {
            unlab_else = new_vec();
        }
        let last_stmt = if !unlab_else.borrow().is_empty() {
            last_of(&unlab_else)
        } else {
            last_of(&unlab_then)
        };
        let end = node_origin(&last_stmt).end;
        let mut a = Ast::new(Kind::LabelIf(LabelIf {
            test,
            unlab_then,
            lab_then: new_vec(),
            unlab_else,
            lab_else: new_vec(),
        }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(begin_loc, end));
        Ok(a.node())
    }

    fn get_either(&mut self) -> PResult<Node> {
        self.must_gobble_this("either")?;
        let begin_loc = self.get_last_location_start();
        let mut a = Ast::new(Kind::LabelEither(LabelEither { clauses: new_vec() }));
        a.col = self.last_tok_col;
        a.line = self.last_tok_line;
        let result = a.node();
        let clauses = result.borrow().label_either().clauses.clone();
        let mut done = false;
        let mut has_or = false;
        while !done {
            let unlab_or = if self.p_syntax {
                self.get_stmt_seq()?
            } else {
                self.get_c_stmt()?
            };
            if unlab_or.borrow().is_empty() {
                return Err(PcalError::at(
                    "`either' statement with empty `or' clause",
                    &result,
                ));
            }
            let b = node_origin(&first_of(&unlab_or)).begin;
            let e = node_origin(&last_of(&unlab_or)).end;
            let mut c = Ast::new(Kind::Clause(Clause {
                unlab_or,
                lab_or: new_vec(),
            }));
            c.origin = Some(Region::new(b, e));
            clauses.borrow_mut().push(c.node());
            let next_tok = self.peek_at_alg_token(1)?;
            if next_tok == "or" {
                self.must_gobble_this("or")?;
                has_or = true;
            } else {
                done = true;
            }
        }
        if self.p_syntax {
            self.must_gobble_this("end")?;
            self.gobble_this("either", &[])?;
            self.gobble_this(";", &[])?;
        }
        if !has_or {
            return Err(PcalError::at("`either' statement has no `or'", &result));
        }
        let end = node_origin(&last_of(&clauses)).end;
        result.borrow_mut().origin = Some(Region::new(begin_loc, end));
        Ok(result)
    }

    fn get_with(&mut self, depth: i32) -> PResult<Node> {
        self.inner_get_with(depth, None)
    }

    fn inner_get_with(&mut self, depth: i32, begin_loc: Option<PCalLocation>) -> PResult<Node> {
        let mut beg_loc = begin_loc;
        if depth == 0 {
            self.gobble_this("with", &[])?;
            beg_loc = Some(self.get_last_location_start());
            if self.c_syntax {
                self.gobble_this("(", &[])?;
            }
        }
        let mut a = Ast::new(Kind::With(With {
            var: String::new(),
            is_eq: true,
            exp: crate::expr::new_expr(),
            do_: new_vec(),
        }));
        a.col = self.last_tok_col;
        a.line = self.last_tok_line;
        let result = a.node();
        let var = self.get_alg_token()?;
        result.borrow_mut().with_mut().var = var;
        let is_eq = self.gobble_equal_or_if()?;
        result.borrow_mut().with_mut().is_eq = is_eq;
        let exp = self.get_expr()?;
        result.borrow_mut().with_mut().exp = exp.clone();
        if self.p_syntax || self.peek_at_alg_token(1)? != ")" {
            self.gobble_comma_or_semicolon()?;
        }
        if exp.borrow().tokens.is_empty() {
            return self.parsing_error("Empty with expression at ");
        }
        let do_;
        if self.p_syntax && self.peek_at_alg_token(1)? == "do" {
            self.gobble_this("do", &[])?;
            do_ = self.get_stmt_seq()?;
            self.gobble_this("end", &[])?;
            self.gobble_this("with", &[])?;
            self.gobble_this(";", &[])?;
        } else if self.c_syntax && self.peek_at_alg_token(1)? == ")" {
            self.must_gobble_this(")")?;
            do_ = self.get_c_stmt()?;
        } else {
            let inner = self.inner_get_with(depth + 1, beg_loc)?;
            do_ = vec_of(vec![inner]);
        }
        result.borrow_mut().with_mut().do_ = do_.clone();
        let last = do_.borrow().last().cloned();
        match last {
            None => {
                return Err(PcalError::at("Missing body of with statement", &result));
            }
            Some(l) => {
                let end = node_origin(&l).end;
                let begin = match beg_loc {
                    Some(b) => b,
                    None => debug::runtime_exception("NullPointerException"),
                };
                result.borrow_mut().origin = Some(Region::new(begin, end));
            }
        }
        Ok(result)
    }

    fn get_assign(&mut self) -> PResult<Node> {
        let col = self.cur_tok_col[0] + 1;
        let line = self.cur_tok_line[0] + 1;
        let ass: NodeVec = new_vec();
        let first = self.get_single_assign()?;
        ass.borrow_mut().push(first);
        while self.peek_at_alg_token(1)? == "||" || self.peek_at_alg_token(1)? == "‖" {
            self.get_alg_token()?;
            match self.get_single_assign() {
                Ok(s) => ass.borrow_mut().push(s),
                Err(_) => return self.parsing_error("Bad assignment statement at "),
            }
        }
        self.gobble_this(";", &[])?;
        let first = first_of(&ass);
        let last = last_of(&ass);
        let b = node_origin(&first).begin;
        let e = node_origin(&last).end;
        let mut a = Ast::new(Kind::Assign(Assign { ass }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(b, e));
        Ok(a.node())
    }

    fn get_single_assign(&mut self) -> PResult<Node> {
        let col = self.cur_tok_col[0] + 1;
        let line = self.cur_tok_line[0] + 1;
        let lhs = self.get_lhs()?;
        self.gobble_this(":=", &["≔"])?;
        let rhs = self.get_expr()?;
        if rhs.borrow().tokens.is_empty() {
            return self.parsing_error("Empty right-hand side of assignment at ");
        }
        let b = node_origin(&lhs).begin;
        let e = expr_origin_end(&rhs);
        let mut a = Ast::new(Kind::SingleAssign(SingleAssign { lhs, rhs }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(b, e));
        Ok(a.node())
    }

    fn get_lhs(&mut self) -> PResult<Node> {
        let col = self.cur_tok_col[0] + 1;
        let line = self.cur_tok_line[0] + 1;
        let var = self.get_alg_token().map_err(|e| e.msg_only())?;
        let begin_loc = self.get_last_location_start();
        let mut end_loc = self.get_last_location_end();
        let sub = self.get_expr().map_err(|e| e.msg_only())?;
        if let Some(o) = sub.borrow().origin {
            end_loc = o.end;
        }
        let mut a = Ast::new(Kind::Lhs(Lhs { var, sub }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(begin_loc, end_loc));
        Ok(a.node())
    }

    fn get_print_s(&mut self) -> PResult<Node> {
        self.must_gobble_this("print")?;
        let begin_loc = self.get_last_location_start();
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        let exp = self.get_expr()?;
        if exp.borrow().tokens.is_empty() {
            return self.parsing_error("Empty expression in print statement at ");
        }
        let end = expr_origin_end(&exp);
        let mut a = Ast::new(Kind::PrintS(ExpStmt { exp }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(begin_loc, end));
        self.gobble_this(";", &[])?;
        Ok(a.node())
    }

    fn get_assert(&mut self) -> PResult<Node> {
        self.must_gobble_this("assert")?;
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        let exp = self.get_expr()?;
        if exp.borrow().tokens.is_empty() {
            return self.parsing_error("Empty expression in assert statement at ");
        }
        self.gobble_this(";", &[])?;
        let end = expr_origin_end(&exp);
        let mut a = Ast::new(Kind::Assert(ExpStmt { exp }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(PCalLocation::new(line - 1, col - 1), end));
        Ok(a.node())
    }

    fn get_skip(&mut self) -> PResult<Node> {
        self.must_gobble_this("skip")?;
        let mut a = Ast::new(Kind::Skip);
        a.col = self.last_tok_col;
        a.line = self.last_tok_line;
        a.origin = Some(Region::from_width(
            self.last_tok_line - 1,
            self.last_tok_col - 1,
            4,
        ));
        self.gobble_this(";", &[])?;
        Ok(a.node())
    }

    fn get_when(&mut self, is_when: bool) -> PResult<Node> {
        if is_when {
            self.must_gobble_this("when")?;
        } else {
            self.must_gobble_this("await")?;
        }
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        let exp = self.get_expr()?;
        let end = expr_origin_end(&exp);
        let mut a = Ast::new(Kind::When(ExpStmt { exp: exp.clone() }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(PCalLocation::new(line - 1, col - 1), end));
        if exp.borrow().tokens.is_empty() {
            return self.parsing_error("Empty expression in when statement at ");
        }
        self.gobble_this(";", &[])?;
        Ok(a.node())
    }

    fn get_call(&mut self) -> PResult<Node> {
        self.must_gobble_this("call")?;
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        let to = self.get_alg_token()?;
        self.gobble_this("(", &[])?;
        let args: ExprVec = new_vec();
        let mut more_args = !self.peek_past_alg_token(0)?.starts_with(')');
        while more_args {
            let e = self.get_expr()?;
            let empty = e.borrow().tokens.is_empty();
            args.borrow_mut().push(e);
            if empty {
                return self.parsing_error("Empty argument in call statement at ");
            }
            if self.peek_at_alg_token(1)? != ")" {
                self.gobble_this(",", &[])?;
            } else {
                more_args = false;
            }
        }
        self.gobble_this(")", &[])?;
        let origin = Region::new(
            PCalLocation::new(line - 1, col - 1),
            PCalLocation::new(self.last_tok_line - 1, self.last_tok_col),
        );
        self.gobble_this(";", &[])?;
        {
            let mut pc = self.procedures_called.borrow_mut();
            if !pc.contains(&to) {
                pc.push(to.clone());
            }
        }
        let mut a = Ast::new(Kind::Call(Call {
            return_to: String::new(),
            to,
            args,
        }));
        a.col = col;
        a.line = line;
        a.origin = Some(origin);
        Ok(a.node())
    }

    fn get_return(&mut self) -> PResult<Node> {
        self.must_gobble_this("return")?;
        let mut a = Ast::new(Kind::Return(Return {
            from: self.current_procedure.clone(),
        }));
        a.col = self.last_tok_col;
        a.line = self.last_tok_line;
        a.origin = Some(Region::from_width(
            self.last_tok_line - 1,
            self.last_tok_col - 1,
            6,
        ));
        self.gobble_this(";", &[])?;
        Ok(a.node())
    }

    fn get_call_or_call_return_or_call_goto(&mut self) -> PResult<Node> {
        let the_call = self.get_call()?;
        if self.peek_at_alg_token(1)? == "return" {
            self.must_gobble_this("return")?;
            let end = PCalLocation::new(self.last_tok_line - 1, self.last_tok_col + 5);
            self.gobble_this(";", &[])?;
            let tc = the_call.borrow();
            let c = tc.call();
            let mut a = Ast::new(Kind::CallReturn(CallReturn {
                from: self.current_procedure.clone(),
                to: c.to.clone(),
                args: c.args.clone(),
            }));
            a.col = tc.col;
            a.line = tc.line;
            a.origin = Some(Region::new(tc.origin_nn().begin, end));
            Ok(a.node())
        } else if self.peek_at_alg_token(1)? == "goto" {
            self.must_gobble_this("goto")?;
            let after = self.get_alg_token()?;
            let tc = the_call.borrow();
            let c = tc.call();
            let to = c.to.clone();
            let end = PCalLocation::new(self.last_tok_line - 1, self.last_tok_col - 1 + jlen(&to));
            let mut a = Ast::new(Kind::CallGoto(CallGoto {
                after,
                to: to.clone(),
                args: c.args.clone(),
            }));
            a.col = tc.col;
            a.line = tc.line;
            a.origin = Some(Region::new(tc.origin_nn().begin, end));
            self.goto_used = true;
            if to == "Done" || to == "\"Done\"" {
                self.goto_done_used = true;
            }
            drop(tc);
            self.gobble_this(";", &[])?;
            Ok(a.node())
        } else {
            Ok(the_call)
        }
    }

    fn get_goto(&mut self) -> PResult<Node> {
        self.must_gobble_this("goto")?;
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        let to = self.get_alg_token()?;
        let mut a = Ast::new(Kind::Goto(Goto { to: to.clone() }));
        a.col = col;
        a.line = line;
        a.origin = Some(Region::new(
            PCalLocation::new(line - 1, col - 1),
            PCalLocation::new(self.last_tok_line - 1, self.last_tok_col - 1 + jlen(&to)),
        ));
        self.goto_used = true;
        if to == "Done" || to == "\"Done\"" {
            self.goto_done_used = true;
        }
        self.gobble_this(";", &[])?;
        Ok(a.node())
    }

    fn get_macro(&mut self, macros: &NodeVec) -> PResult<Node> {
        self.in_get_macro = true;
        self.must_gobble_this("macro")?;
        let begin_loc = self.get_last_location_start();
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        let name = self.get_alg_token()?;
        self.gobble_this("(", &[])?;
        let params_: StrVec = new_vec();
        let mut look_for_comma = false;
        while self.peek_at_alg_token(1)? != ")" {
            if look_for_comma {
                self.gobble_this(",", &[])?;
            }
            let p = self.get_alg_token()?;
            params_.borrow_mut().push(p);
            look_for_comma = true;
        }
        self.must_gobble_this(")")?;
        self.gobble_begin_or_left_brace()?;
        let body = self.get_stmt_seq()?;
        self.gobble_end_or_right_brace("macro")?;
        let origin = Region::new(begin_loc, self.get_last_location_end());
        if self.peek_at_alg_token(1)? == ";" {
            self.get_alg_token()?;
        }
        self.expand_macros_in_stmt_seq(&body, macros)?;
        self.in_get_macro = false;
        let mut a = Ast::new(Kind::Macro(Macro {
            name,
            params: params_,
            body,
        }));
        a.col = col;
        a.line = line;
        a.origin = Some(origin);
        Ok(a.node())
    }

    fn get_macro_call(&mut self) -> PResult<Node> {
        let name = self.get_alg_token()?;
        let begin_loc = self.get_last_location_start();
        let col = self.last_tok_col;
        let line = self.last_tok_line;
        self.must_gobble_this("(")?;
        let args: ExprVec = new_vec();
        let mut more_args = !self.peek_past_alg_token(0)?.starts_with(')');
        while more_args {
            let e = self.get_expr()?;
            let empty = e.borrow().tokens.is_empty();
            args.borrow_mut().push(e);
            if empty {
                return self.parsing_error("Empty argument in call statement at ");
            }
            if self.peek_at_alg_token(1)? != ")" {
                self.gobble_this(",", &[])?;
            } else {
                more_args = false;
            }
        }
        self.gobble_this(")", &[])?;
        let origin = Region::new(begin_loc, self.get_last_location_end());
        self.gobble_this(";", &[])?;
        let mut a = Ast::new(Kind::MacroCall(MacroCall { name, args }));
        a.col = col;
        a.line = line;
        a.origin = Some(origin);
        Ok(a.node())
    }

    // ---------------------------------------------------------------------
    // Label insertion
    // ---------------------------------------------------------------------

    fn add_labels_to_stmt_seq(&mut self, stmtseq: &NodeVec) -> PResult<()> {
        let mut out = Vec::new();
        self.inner_add_labels(stmtseq, true, false, &[], &mut out)?;
        Ok(())
    }

    fn inner_add_labels(
        &mut self,
        stmtseq: &NodeVec,
        first_labeled: bool,
        in_with: bool,
        in_assigned: &[String],
        out_assigned: &mut Vec<String>,
    ) -> PResult<bool> {
        *out_assigned = in_assigned.to_vec();
        let mut next_step_needs_label = first_labeled;
        let mut had_or_added_label = false;
        let mut i = 0;
        while i < stmtseq.borrow().len() {
            let stmt = stmtseq.borrow()[i].clone();
            if !stmt.borrow().lbl.is_empty() {
                had_or_added_label = true;
                out_assigned.clear();
                if in_with {
                    return Err(PcalError::at("Label in `with' statement", &stmt));
                }
            }
            if next_step_needs_label {
                if in_with {
                    return Err(PcalError::at(
                        "Statement follows `call' or `return' inside a `with' statement.",
                        &stmt,
                    ));
                }
                self.needs_label(&stmt);
                next_step_needs_label = false;
                had_or_added_label = true;
                out_assigned.clear();
            }
            let k = stmt.borrow().k();
            match k {
                K::LabelIf => {
                    let obj = stmt.borrow().label_if().clone();
                    let mut then_assigned = Vec::new();
                    let mut else_assigned = Vec::new();
                    let oa = out_assigned.clone();
                    next_step_needs_label = self.inner_add_labels(
                        &obj.unlab_then,
                        false,
                        in_with,
                        &oa,
                        &mut then_assigned,
                    )?;
                    let oa = out_assigned.clone();
                    next_step_needs_label = self.inner_add_labels(
                        &obj.unlab_else,
                        false,
                        in_with,
                        &oa,
                        &mut else_assigned,
                    )? || next_step_needs_label;
                    *out_assigned = union(&then_assigned, &else_assigned);
                }
                K::LabelEither => {
                    let obj = stmt.borrow().label_either().clone();
                    let mut new_out_assigned: Vec<String> = Vec::new();
                    let clauses = obj.clauses.borrow().clone();
                    for clause in &clauses {
                        let unlab_or = clause.borrow().clause().unlab_or.clone();
                        let mut or_assigned = Vec::new();
                        let oa = out_assigned.clone();
                        next_step_needs_label = self.inner_add_labels(
                            &unlab_or,
                            false,
                            in_with,
                            &oa,
                            &mut or_assigned,
                        )? || next_step_needs_label;
                        new_out_assigned = union(&or_assigned, &new_out_assigned);
                    }
                    *out_assigned = new_out_assigned;
                }
                K::While => {
                    let obj = stmt.borrow().while_().clone();
                    if in_with {
                        return Err(PcalError::at("`while' inside a `with' statement", &stmt));
                    }
                    self.needs_label(&stmt);
                    had_or_added_label = true;
                    out_assigned.clear();
                    let mut new_out_assigned = Vec::new();
                    let oa = out_assigned.clone();
                    self.inner_add_labels(&obj.unlab_do, false, false, &oa, &mut new_out_assigned)?;
                    next_step_needs_label = false;
                }
                K::With => {
                    let obj = stmt.borrow().with().clone();
                    let mut new_in_assigned = Vec::new();
                    if in_with {
                        new_in_assigned = in_assigned.to_vec();
                    }
                    let mut new_out_assigned = Vec::new();
                    next_step_needs_label = self.inner_add_labels(
                        &obj.do_,
                        false,
                        true,
                        &new_in_assigned,
                        &mut new_out_assigned,
                    )?;
                    *out_assigned = new_out_assigned;
                    if !in_with && !has_empty_intersection(in_assigned, out_assigned) {
                        self.needs_label(&stmt);
                        had_or_added_label = true;
                        out_assigned.clear();
                    }
                }
                K::Assign => {
                    let ass = stmt.borrow().assign().ass.borrow().clone();
                    let mut assigned_vbls: Vec<String> = Vec::new();
                    for sa in &ass {
                        let vbl = {
                            let b = sa.borrow();
                            let lhs = b.single_assign().lhs.clone();
                            let v = lhs.borrow().lhs().var.clone();
                            v
                        };
                        if !is_in(&vbl, &assigned_vbls) {
                            assigned_vbls.push(vbl);
                        }
                    }
                    if has_empty_intersection(out_assigned, &assigned_vbls) {
                        *out_assigned = union(out_assigned, &assigned_vbls);
                    } else {
                        if in_with {
                            return Err(PcalError::at(
                                "Second assignment to same variable inside a `with' statement",
                                &stmt,
                            ));
                        }
                        self.needs_label(&stmt);
                        had_or_added_label = true;
                        *out_assigned = assigned_vbls;
                    }
                    next_step_needs_label = false;
                }
                _ => {
                    next_step_needs_label = false;
                    let mut assigned_vbls: Vec<String> = Vec::new();
                    let mut is_call_or_return = false;
                    let mut sets_prcd_vbls = false;
                    match k {
                        K::Call => {
                            is_call_or_return = true;
                            if Some(stmt.borrow().call().to.clone()) == self.current_procedure {
                                sets_prcd_vbls = true;
                            }
                        }
                        K::CallGoto => {
                            is_call_or_return = true;
                            if Some(stmt.borrow().call_goto().to.clone()) == self.current_procedure
                            {
                                sets_prcd_vbls = true;
                            }
                        }
                        K::Return | K::CallReturn => {
                            is_call_or_return = true;
                            sets_prcd_vbls = true;
                        }
                        K::Goto => {
                            next_step_needs_label = true;
                        }
                        _ => {}
                    }
                    if is_call_or_return {
                        next_step_needs_label = true;
                        assigned_vbls.push("stack".into());
                        if sets_prcd_vbls {
                            let procs = self.procedures.borrow().clone();
                            for prcd in &procs {
                                let p = prcd.borrow().procedure().clone();
                                for d in p.params.borrow().iter() {
                                    assigned_vbls.push(d.borrow().pvar_decl().var.clone());
                                }
                                for d in p.decls.borrow().iter() {
                                    assigned_vbls.push(d.borrow().pvar_decl().var.clone());
                                }
                            }
                        }
                    }
                    if has_empty_intersection(out_assigned, &assigned_vbls) {
                        *out_assigned = union(out_assigned, &assigned_vbls);
                    } else {
                        if in_with {
                            return Err(PcalError::at(
                                "Call or return makes second assignment to a variable inside a `with' statement",
                                &stmt,
                            ));
                        }
                        self.needs_label(&stmt);
                        had_or_added_label = true;
                        *out_assigned = assigned_vbls;
                    }
                }
            }
            i += 1;
        }
        Ok(had_or_added_label || next_step_needs_label)
    }

    fn needs_label(&mut self, stmt: &Node) {
        if stmt.borrow().lbl.is_empty() {
            let root = g(|g| g.label_root.clone());
            let mut lbl = format!("{}{}", root, self.next_label_num);
            self.next_label_num += 1;
            while self.all_labels.contains(&lbl) {
                lbl = format!("{}{}", root, self.next_label_num);
                self.next_label_num += 1;
            }
            stmt.borrow_mut().lbl = lbl.clone();
            self.added_labels.push(lbl);
            let loc = stmt.borrow().location();
            self.added_labels_locs.push(loc);
        }
    }

    fn make_labeled_stmt_seq(&mut self, stmtseq: &NodeVec) -> PResult<NodeVec> {
        let result = inner_make_labeled_stmt_seq(stmtseq);
        self.check_labeled_stmt_seq(&result)?;
        Ok(result)
    }

    fn check_labeled_stmt_seq(&mut self, stmtseq: &NodeVec) -> PResult<()> {
        let items = stmtseq.borrow().clone();
        for s in &items {
            let stmts = s.borrow().labeled_stmt().stmts.clone();
            self.classify_stmt_seq(&stmts)?;
        }
        Ok(())
    }

    fn classify_stmt_seq(&mut self, stmtseq: &NodeVec) -> PResult<i32> {
        let mut result = 0;
        let mut i = 0;
        while i < stmtseq.borrow().len() {
            let node = stmtseq.borrow()[i].clone();
            let k = node.borrow().k();
            match k {
                K::LabelIf => {
                    result = self.classify_if(&node)?;
                    if result < 2 {
                        let li = node.borrow().label_if().clone();
                        let mut new_if = Ast::new(Kind::If(If {
                            test: li.test,
                            then: li.unlab_then,
                            els: li.unlab_else,
                        }));
                        new_if.origin = node.borrow().origin;
                        stmtseq.borrow_mut()[i] = new_if.node();
                    }
                }
                K::LabelEither => {
                    result = self.classify_either(&node)?;
                    if result < 2 {
                        let clauses = node.borrow().label_either().clauses.borrow().clone();
                        let ors: Vec<NodeVec> = clauses
                            .iter()
                            .map(|c| c.borrow().clause().unlab_or.clone())
                            .collect();
                        let mut new_either = Ast::new(Kind::Either(Either { ors: vec_of(ors) }));
                        new_either.origin = node.borrow().origin;
                        stmtseq.borrow_mut()[i] = new_either.node();
                    }
                }
                K::With => {
                    let d = node.borrow().with().do_.clone();
                    result = self.classify_stmt_seq(&d)?;
                    if result == 2 {
                        let loc = node.borrow().location();
                        return Err(PcalError::new(format!(
                            "with statement at {} contains a labeled statement",
                            loc
                        )));
                    }
                }
                K::While => {
                    if i != 0 {
                        debug::report_bug(
                            "ParseAlgorithm.ClassifyStmtSeq encountered `while' not at beginning of StmtSeq.",
                        );
                    }
                    let w = node.borrow().while_().clone();
                    self.classify_stmt_seq(&w.unlab_do)?;
                    self.check_labeled_stmt_seq(&w.lab_do)?;
                }
                K::Call => {
                    let len = stmtseq.borrow().len();
                    if !(i + 1 < len && stmtseq.borrow()[i + 1].borrow().k() == K::Return) {
                        result = 1;
                    }
                }
                K::Return | K::CallReturn => {
                    if self.current_procedure.is_none() {
                        let loc = node.borrow().location();
                        return Err(PcalError::new(format!(
                            "return statement not in a procedure at {}",
                            loc
                        )));
                    }
                    result = 1;
                }
                K::Goto | K::CallGoto => {
                    result = 1;
                }
                K::Assign | K::When | K::PrintS | K::Assert | K::Skip | K::MacroCall => {}
                other => {
                    debug::report_bug(&format!(
                        "ParseAlgorithm.ClassifyStmtSeq encountered the unexpected statement type class pcal.AST${:?}",
                        other
                    ));
                }
            }
            if result > 0 {
                let len = stmtseq.borrow().len();
                if i == len - 1 {
                    return Ok(result);
                } else {
                    let nxt = stmtseq.borrow()[i + 1].clone();
                    let loc = nxt.borrow().location();
                    debug::report_bug(&format!(
                        "Translator discovered later than it should have  that\n  Statement at {} must have a label",
                        loc
                    ));
                }
            }
            i += 1;
        }
        Ok(result)
    }

    fn classify_if(&mut self, node: &Node) -> PResult<i32> {
        let li = node.borrow().label_if().clone();
        let then_class = self.classify_stmt_seq(&li.unlab_then)?;
        let mut is_labeled = false;
        if !li.lab_then.borrow().is_empty() {
            is_labeled = true;
            self.check_labeled_stmt_seq(&li.lab_then)?;
        }
        let else_class = self.classify_stmt_seq(&li.unlab_else)?;
        if !li.lab_else.borrow().is_empty() {
            is_labeled = true;
            self.check_labeled_stmt_seq(&li.lab_else)?;
        }
        if is_labeled || then_class == 2 || else_class == 2 {
            return Ok(2);
        }
        if then_class + else_class > 0 {
            return Ok(1);
        }
        Ok(0)
    }

    fn classify_either(&mut self, node: &Node) -> PResult<i32> {
        let clauses = node.borrow().label_either().clauses.borrow().clone();
        let mut the_class = 0;
        for c in &clauses {
            let cl = c.borrow().clause().clone();
            let unlab_class = self.classify_stmt_seq(&cl.unlab_or)?;
            if unlab_class > the_class {
                the_class = unlab_class;
            }
            if !cl.lab_or.borrow().is_empty() {
                the_class = 2;
                self.check_labeled_stmt_seq(&cl.lab_or)?;
            }
        }
        Ok(the_class)
    }

    // ---------------------------------------------------------------------
    // Macro expansion
    // ---------------------------------------------------------------------

    fn expand_macros_in_stmt_seq(&mut self, stmtseq: &NodeVec, macros: &NodeVec) -> PResult<()> {
        let mut i: i64 = 0;
        while (i as usize) < stmtseq.borrow().len() {
            let node = stmtseq.borrow()[i as usize].clone();
            let k = node.borrow().k();
            match k {
                K::LabelIf => {
                    let li = node.borrow().label_if().clone();
                    self.expand_macros_in_stmt_seq(&li.unlab_then, macros)?;
                    self.expand_macros_in_stmt_seq(&li.unlab_else, macros)?;
                }
                K::LabelEither => {
                    let clauses = node.borrow().label_either().clauses.borrow().clone();
                    for c in &clauses {
                        let u = c.borrow().clause().unlab_or.clone();
                        self.expand_macros_in_stmt_seq(&u, macros)?;
                    }
                }
                K::With => {
                    let d = node.borrow().with().do_.clone();
                    self.expand_macros_in_stmt_seq(&d, macros)?;
                }
                K::While => {
                    let d = node.borrow().while_().unlab_do.clone();
                    self.expand_macros_in_stmt_seq(&d, macros)?;
                }
                K::MacroCall => {
                    let expansion = expand_macro_call(&node, macros)?;
                    let mut v = stmtseq.borrow_mut();
                    v.remove(i as usize);
                    let mut j = expansion.len();
                    while j > 0 {
                        v.insert(i as usize, expansion[j - 1].clone());
                        j -= 1;
                    }
                    i = i + expansion.len() as i64 - 1;
                }
                _ => {}
            }
            i += 1;
        }
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Token-level helpers
    // ---------------------------------------------------------------------

    fn gobble_comma_or_semicolon(&mut self) -> PResult<()> {
        let nxt = self.peek_at_alg_token(1)?;
        if nxt == "," {
            self.gobble_this(",", &[])
        } else {
            self.gobble_this(";", &[])
        }
    }

    fn gobble_begin_or_left_brace(&mut self) -> PResult<()> {
        if self.p_syntax {
            self.gobble_this("begin", &[])
        } else if self.c_syntax {
            self.gobble_this("{", &[])
        } else {
            debug::report_bug("Syntax not initialized.");
        }
    }

    fn gobble_end_or_right_brace(&mut self, s: &str) -> PResult<()> {
        if self.p_syntax {
            self.gobble_this("end", &[])?;
            self.gobble_this(s, &[])
        } else if self.c_syntax {
            self.gobble_this("}", &[])
        } else {
            debug::report_bug("Bad call of GobbleEndRightBrace");
        }
    }

    fn gobble_this(&mut self, s: &str, alternate: &[&str]) -> PResult<()> {
        if s == ";" {
            let nxt = self.peek_at_alg_token(1)?;
            if matches!(
                nxt.as_str(),
                "end"
                    | "begin"
                    | "else"
                    | "elsif"
                    | "or"
                    | "do"
                    | "macro"
                    | "procedure"
                    | "process"
                    | "fair"
                    | "define"
                    | "}"
                    | "{"
            ) {
                return Ok(());
            }
            if matches!(
                nxt.as_str(),
                "if" | "either"
                    | "while"
                    | "with"
                    | "call"
                    | "return"
                    | "goto"
                    | "print"
                    | "assert"
                    | "skip"
            ) {
                return Err(PcalError::new(format!(
                    "Missing `;' before line {}, column {}",
                    self.cur_tok_line[0] + 1,
                    self.cur_tok_col[0] + 1
                )));
            }
        }
        let tok = self.get_alg_token()?;
        if tok != s && !alternate.iter().any(|a| *a == tok) {
            return self.parsing_error(&format!("Expected \"{}\" but found \"{}\"", s, tok));
        }
        Ok(())
    }

    fn must_gobble_this(&mut self, s: &str) -> PResult<()> {
        let tok = self.get_alg_token().map_err(|e| e.msg_only())?;
        if tok != s {
            return self.parsing_error(&format!("Expected \"{}\" but found \"{}\"", s, tok));
        }
        Ok(())
    }

    fn gobble_equal_or_if(&mut self) -> PResult<bool> {
        let tok = self.get_alg_token()?;
        if tok == "=" {
            return Ok(true);
        }
        if tok == "\\in" || tok == "∈" {
            return Ok(false);
        }
        self.parsing_error(&format!(
            "Expected \"=\" or \"\\in\"  but found \"{}\"",
            tok
        ))
    }

    fn get_last_location_start(&self) -> PCalLocation {
        PCalLocation::new(self.last_tok_line - 1, self.last_tok_col - 1)
    }

    fn get_last_location_end(&self) -> PCalLocation {
        PCalLocation::new(
            self.last_tok_line - 1,
            self.last_tok_col - 1 + jlen(&self.last_tok_string),
        )
    }

    fn get_alg_token(&mut self) -> PResult<String> {
        if self.lat_size == 0 {
            self.reader.peek();
            self.last_tok_col = self.reader.get_column_number() + 1;
            self.last_tok_line = self.reader.get_line_number() + 1;
            let tok = self
                .tk
                .get_algorithm_token(&mut self.reader)
                .map_err(|e| e.msg_only())?;
            self.last_tok_string = tok.clone();
            return Ok(tok);
        }
        self.last_tok_col = self.cur_tok_col[0] + 1;
        self.last_tok_line = self.cur_tok_line[0] + 1;
        let result = std::mem::take(&mut self.lat[0]);
        for i in 1..self.lat_size {
            self.lat[i - 1] = std::mem::take(&mut self.lat[i]);
            self.cur_tok_col[i - 1] = self.cur_tok_col[i];
            self.cur_tok_line[i - 1] = self.cur_tok_line[i];
        }
        self.lat_size -= 1;
        self.last_tok_string = result.clone();
        Ok(result)
    }

    fn peek_at_alg_token(&mut self, tok_num: usize) -> PResult<String> {
        while self.lat_size < tok_num {
            if self.reader.peek() == "\t" {
                return Err(PcalError::new(format!(
                    "Premature end of file, perhaps because of unclosed comment, near\n    line {}, column {}",
                    self.cur_tok_line[self.lat_size] + 1,
                    self.cur_tok_col[self.lat_size] + 1
                )));
            }
            self.cur_tok_col[self.lat_size] = self.reader.get_column_number();
            self.cur_tok_line[self.lat_size] = self.reader.get_line_number();
            let t = self
                .tk
                .get_algorithm_token(&mut self.reader)
                .map_err(|e| e.msg_only())?;
            self.lat[self.lat_size] = t;
            self.lat_size += 1;
        }
        Ok(self.lat[tok_num - 1].clone())
    }

    fn peek_past_alg_token(&mut self, tok_num: usize) -> PResult<String> {
        if tok_num < self.lat_size {
            debug::report_bug(
                "ParseAlgorithm.PeekPastAlgToken called to peek after a token\n    it has already peeked at",
            );
        }
        while tok_num > self.lat_size {
            let t = self
                .tk
                .get_algorithm_token(&mut self.reader)
                .map_err(|e| e.msg_only())?;
            self.lat[self.lat_size] = t;
            self.lat_size += 1;
        }
        Ok(self.reader.peek())
    }
}

/// `ParseAlgorithm.InnerMakeLabeledStmtSeq`
fn inner_make_labeled_stmt_seq(stmtseq: &NodeVec) -> NodeVec {
    let result: NodeVec = new_vec();
    let mut next_stmt = 0usize;
    let len = || stmtseq.borrow().len();
    while next_stmt < len() {
        let mut stmt = stmtseq.borrow()[next_stmt].clone();
        let (col, line, mcol, mline, lbl, lbl_loc) = {
            let s = stmt.borrow();
            (
                s.col,
                s.line,
                s.macro_col,
                s.macro_line,
                s.lbl.clone(),
                s.lbl_location,
            )
        };
        debug::assert_msg(!lbl.is_empty(), "Missing Label in MakeLabeledStmtSeq");
        if lbl.is_empty() {
            crate::expr::tla2tex_report_bug(
                "ParseAlgorithmInnerMakeLabeledStmtSeq found null label starting labeled stmt seq",
            );
        }
        let stmts: NodeVec = new_vec();
        let mut lstmt_begin: Option<PCalLocation> = None;
        if !lbl.is_empty() {
            lstmt_begin = lbl_loc;
        }
        let mut first_time = true;
        while next_stmt < len() && (first_time || stmt.borrow().lbl.is_empty()) {
            first_time = false;
            stmts.borrow_mut().push(stmt.clone());
            next_stmt += 1;
            if next_stmt < len() {
                stmt = stmtseq.borrow()[next_stmt].clone();
            }
        }
        fix_stmt_seq(&stmts);
        let number_of_stmts = stmts.borrow().len();
        if number_of_stmts == 0 {
            crate::expr::tla2tex_report_bug(
                "Found empty statement sequence in InnerMakeLabeledStmtSeq",
            );
        }
        if lstmt_begin.is_none() {
            lstmt_begin = Some(node_origin(&stmts.borrow()[0]).begin);
        }
        let lstmt_end = node_origin(&stmts.borrow()[number_of_stmts - 1]).end;
        let mut l = Ast::new(Kind::LabeledStmt(LabeledStmt { label: lbl, stmts }));
        l.col = col;
        l.line = line;
        l.macro_col = mcol;
        l.macro_line = mline;
        l.origin = Some(Region::new(lstmt_begin.unwrap(), lstmt_end));
        result.borrow_mut().push(l.node());
    }
    result
}

/// Splits `curr` into its unlabeled prefix (returned as a new vector) and the
/// rest (left in `curr`), like the loops of `FixStmtSeq`.
fn split_unlabeled(curr: &NodeVec) -> NodeVec {
    let unlab: NodeVec = new_vec();
    loop {
        let first = curr.borrow().first().cloned();
        match first {
            Some(f) if f.borrow().lbl.is_empty() => {
                unlab.borrow_mut().push(f);
                curr.borrow_mut().remove(0);
            }
            _ => break,
        }
    }
    unlab
}

/// `ParseAlgorithm.FixStmtSeq`
fn fix_stmt_seq(stmtseq: &NodeVec) {
    let items = stmtseq.borrow().clone();
    for stmt in &items {
        let k = stmt.borrow().k();
        match k {
            K::LabelIf => {
                let curr = stmt.borrow().label_if().unlab_then.clone();
                let ut = split_unlabeled(&curr);
                stmt.borrow_mut().label_if_mut().unlab_then = ut.clone();
                fix_stmt_seq(&ut);
                let lt = inner_make_labeled_stmt_seq(&curr);
                stmt.borrow_mut().label_if_mut().lab_then = lt;
                let curr = stmt.borrow().label_if().unlab_else.clone();
                let ue = split_unlabeled(&curr);
                stmt.borrow_mut().label_if_mut().unlab_else = ue.clone();
                fix_stmt_seq(&ue);
                let le = inner_make_labeled_stmt_seq(&curr);
                stmt.borrow_mut().label_if_mut().lab_else = le;
            }
            K::LabelEither => {
                let clauses = stmt.borrow().label_either().clauses.borrow().clone();
                for clause in &clauses {
                    let curr = clause.borrow().clause().unlab_or.clone();
                    let uo = split_unlabeled(&curr);
                    clause.borrow_mut().clause_mut().unlab_or = uo.clone();
                    fix_stmt_seq(&uo);
                    let lo = inner_make_labeled_stmt_seq(&curr);
                    clause.borrow_mut().clause_mut().lab_or = lo;
                }
            }
            K::While => {
                let curr = stmt.borrow().while_().unlab_do.clone();
                let ud = split_unlabeled(&curr);
                stmt.borrow_mut().while_mut().unlab_do = ud.clone();
                fix_stmt_seq(&ud);
                let ld = inner_make_labeled_stmt_seq(&curr);
                stmt.borrow_mut().while_mut().lab_do = ld;
            }
            _ => {}
        }
    }
}

fn check_for_duplicate_macros(macros: &NodeVec) -> PResult<()> {
    let names: Vec<String> = macros
        .borrow()
        .iter()
        .map(|m| m.borrow().macro_().name.clone())
        .collect();
    for i in 0..names.len() {
        for j in (i + 1)..names.len() {
            if names[i] == names[j] {
                return Err(PcalError::new(format!(
                    "Multiple definitions of macro name `{}'",
                    names[i]
                )));
            }
        }
    }
    Ok(())
}

/// `ParseAlgorithm.ExpandMacroCall`
fn expand_macro_call(call: &Node, macros: &NodeVec) -> PResult<Vec<Node>> {
    let (cname, cargs, cline, ccol, clbl, clbl_loc, corigin, cloc) = {
        let c = call.borrow();
        let mc = c.macro_call();
        (
            mc.name.clone(),
            mc.args.clone(),
            c.line,
            c.col,
            c.lbl.clone(),
            c.lbl_location,
            c.origin,
            c.location(),
        )
    };
    let mut macro_def: Option<Node> = None;
    for md in macros.borrow().iter() {
        if md.borrow().macro_().name == cname {
            macro_def = Some(md.clone());
        }
    }
    let macro_def = match macro_def {
        None => {
            return Err(PcalError::new(format!(
                "Macro {} undefined,\n    at {}",
                cname, cloc
            )))
        }
        Some(m) => m,
    };
    let md = macro_def.borrow().macro_().clone();
    let num_of_args = cargs.borrow().len();
    if md.params.borrow().len() != num_of_args {
        return Err(PcalError::new(format!(
            "Macro {} called with wrong number of arguments at \n    {}",
            cname, cloc
        )));
    }
    let args = cargs.borrow().clone();
    let params_ = md.params.borrow().clone();
    let result = substitute_in_stmt_seq(&md.body, &args, &params_, cline, ccol)?;
    let items = result.borrow().clone();
    if let Some(first) = items.first() {
        {
            let mut f = first.borrow_mut();
            f.lbl = clbl;
            f.lbl_location = clbl_loc;
        }
        if let Some(co) = corigin {
            first.borrow_mut().macro_origin_begin = Some(co.begin);
            let last = items.last().unwrap();
            last.borrow_mut().macro_origin_end = Some(co.end);
        }
    }
    Ok(items)
}

fn substitute_in_labeled_stmt_seq(
    stmts: &NodeVec,
    args: &[Expr],
    params_: &[String],
) -> PResult<NodeVec> {
    let result = new_vec();
    let items = stmts.borrow().clone();
    for s in &items {
        let r = substitute_in_labeled_stmt(s, args, params_)?;
        result.borrow_mut().push(r);
    }
    Ok(result)
}

fn substitute_in_labeled_stmt(stmt: &Node, args: &[Expr], params_: &[String]) -> PResult<Node> {
    let (label, stmts, origin) = {
        let s = stmt.borrow();
        let l = s.labeled_stmt();
        (l.label.clone(), l.stmts.clone(), s.origin)
    };
    let new_stmts = substitute_in_stmt_seq(&stmts, args, params_, -1, 0)?;
    let mut r = Ast::new(Kind::LabeledStmt(LabeledStmt {
        label,
        stmts: new_stmts,
    }));
    r.origin = origin;
    Ok(r.node())
}

fn substitute_in_stmt_seq(
    stmts: &NodeVec,
    args: &[Expr],
    params_: &[String],
    macro_line: i32,
    macro_col: i32,
) -> PResult<NodeVec> {
    let result = new_vec();
    let items = stmts.borrow().clone();
    for s in &items {
        let r = substitute_in_stmt(s, args, params_, macro_line, macro_col)?;
        result.borrow_mut().push(r);
    }
    Ok(result)
}

fn subst_expr(e: &Expr, args: &[Expr], params_: &[String]) -> PResult<Expr> {
    let mut c = e.borrow().clone_and_normalize();
    c.substitute_for_all(args, params_, true)?;
    Ok(expr_of(c))
}

/// `ParseAlgorithm.SubstituteInStmt`
fn substitute_in_stmt(
    stmt: &Node,
    args: &[Expr],
    params_: &[String],
    macro_line: i32,
    macro_col: i32,
) -> PResult<Node> {
    let r = substitute_in_stmt_inner(stmt, args, params_, macro_line, macro_col);
    r.map_err(|e| e.msg_only())
}

fn substitute_in_stmt_inner(
    stmt: &Node,
    args: &[Expr],
    params_: &[String],
    macro_line: i32,
    macro_col: i32,
) -> PResult<Node> {
    let (col, line, mcol, mline, origin, kind) = {
        let s = stmt.borrow();
        (
            s.col,
            s.line,
            s.macro_col,
            s.macro_line,
            s.origin,
            s.kind.clone(),
        )
    };
    let new_kind = match kind {
        Kind::Assign(a) => {
            let ass = new_vec();
            for sa in a.ass.borrow().clone().iter() {
                let n = substitute_in_single_assign(sa, args, params_, macro_line, macro_col)?;
                ass.borrow_mut().push(n);
            }
            Kind::Assign(Assign { ass })
        }
        Kind::If(x) => {
            let test = subst_expr(&x.test, args, params_)?;
            let then = substitute_in_stmt_seq(&x.then, args, params_, macro_line, macro_col)?;
            let els = substitute_in_stmt_seq(&x.els, args, params_, macro_line, macro_col)?;
            Kind::If(If { test, then, els })
        }
        Kind::Either(x) => {
            let ors = new_vec();
            for o in x.ors.borrow().clone().iter() {
                let n = substitute_in_stmt_seq(o, args, params_, macro_line, macro_col)?;
                ors.borrow_mut().push(n);
            }
            Kind::Either(Either { ors })
        }
        Kind::With(x) => {
            let exp = subst_expr(&x.exp, args, params_)?;
            let do_ = substitute_in_stmt_seq(&x.do_, args, params_, macro_line, macro_col)?;
            Kind::With(With {
                var: x.var.clone(),
                is_eq: x.is_eq,
                exp,
                do_,
            })
        }
        Kind::When(x) => Kind::When(ExpStmt {
            exp: subst_expr(&x.exp, args, params_)?,
        }),
        Kind::Assert(x) => Kind::Assert(ExpStmt {
            exp: subst_expr(&x.exp, args, params_)?,
        }),
        Kind::Skip => Kind::Skip,
        Kind::PrintS(x) => Kind::PrintS(ExpStmt {
            exp: subst_expr(&x.exp, args, params_)?,
        }),
        Kind::While(x) => {
            let test = subst_expr(&x.test, args, params_)?;
            let unlab_do =
                substitute_in_stmt_seq(&x.unlab_do, args, params_, macro_line, macro_col)?;
            let lab_do = substitute_in_labeled_stmt_seq(&x.lab_do, args, params_)?;
            Kind::While(While {
                test,
                unlab_do,
                lab_do,
            })
        }
        Kind::LabelIf(x) => {
            let test = subst_expr(&x.test, args, params_)?;
            let unlab_then =
                substitute_in_stmt_seq(&x.unlab_then, args, params_, macro_line, macro_col)?;
            let lab_then = substitute_in_labeled_stmt_seq(&x.lab_then, args, params_)?;
            let unlab_else =
                substitute_in_stmt_seq(&x.unlab_else, args, params_, macro_line, macro_col)?;
            let lab_else = substitute_in_labeled_stmt_seq(&x.lab_else, args, params_)?;
            Kind::LabelIf(LabelIf {
                test,
                unlab_then,
                lab_then,
                unlab_else,
                lab_else,
            })
        }
        Kind::LabelEither(x) => {
            let clauses = new_vec();
            for oc in x.clauses.borrow().clone().iter() {
                let (cl, corigin) = {
                    let b = oc.borrow();
                    (b.clause().clone(), b.origin)
                };
                let lab_or = substitute_in_labeled_stmt_seq(&cl.lab_or, args, params_)?;
                let unlab_or =
                    substitute_in_stmt_seq(&cl.unlab_or, args, params_, macro_line, macro_col)?;
                let mut nc = Ast::new(Kind::Clause(Clause { unlab_or, lab_or }));
                nc.origin = corigin;
                clauses.borrow_mut().push(nc.node());
            }
            Kind::LabelEither(LabelEither { clauses })
        }
        Kind::Call(x) => {
            let a = x.args.borrow().clone();
            Kind::Call(Call {
                return_to: x.return_to.clone(),
                to: x.to.clone(),
                args: vec_of(TLAExpr::seq_substitute_for_all(&a, args, params_)?),
            })
        }
        Kind::Return(x) => Kind::Return(Return { from: x.from }),
        Kind::CallReturn(x) => {
            let a = x.args.borrow().clone();
            Kind::CallReturn(CallReturn {
                from: x.from.clone(),
                to: x.to.clone(),
                args: vec_of(TLAExpr::seq_substitute_for_all(&a, args, params_)?),
            })
        }
        Kind::CallGoto(x) => {
            let a = x.args.borrow().clone();
            Kind::CallGoto(CallGoto {
                after: x.after.clone(),
                to: x.to.clone(),
                args: vec_of(TLAExpr::seq_substitute_for_all(&a, args, params_)?),
            })
        }
        Kind::Goto(x) => Kind::Goto(Goto { to: x.to }),
        _ => {
            let loc = stmt.borrow().location();
            debug::report_bug(&format!(
                "Found unexpected statement type in macro at{}",
                loc
            ));
        }
    };
    let is_skip = matches!(new_kind, Kind::Skip);
    let mut r = Ast::new(new_kind);
    r.col = col;
    r.line = line;
    if !is_skip {
        // Java's Skip case does not copy macroCol/macroLine.
        r.macro_col = mcol;
        r.macro_line = mline;
    }
    r.origin = origin;
    if macro_line > 0 {
        r.macro_line = macro_line;
        r.macro_col = macro_col;
    }
    Ok(r.node())
}

/// `ParseAlgorithm.SubstituteInSingleAssign`
fn substitute_in_single_assign(
    assgn: &Node,
    args: &[Expr],
    params_: &[String],
    macro_line: i32,
    macro_col: i32,
) -> PResult<Node> {
    let (col, line, mcol, mline, origin, sa) = {
        let s = assgn.borrow();
        (
            s.col,
            s.line,
            s.macro_col,
            s.macro_line,
            s.origin,
            s.single_assign().clone(),
        )
    };
    let mut result = Ast::new(Kind::Base);
    result.origin = origin;
    result.col = col;
    result.line = line;
    result.macro_col = mcol;
    result.macro_line = mline;
    if macro_line > 0 {
        result.macro_line = macro_line;
        result.macro_col = macro_col;
    }
    let rhs = subst_expr(&sa.rhs, args, params_)?;
    let old_lhs = sa.lhs.borrow().lhs().clone();
    let mut lhs_sub = old_lhs.sub.clone();
    if !old_lhs.sub.borrow().tokens.is_empty() {
        lhs_sub = subst_expr(&old_lhs.sub, args, params_)?;
    }
    let mut lhs_var = old_lhs.var.clone();
    let found = params_.iter().position(|p| *p == lhs_var);
    if let Some(i) = found {
        let sub_for_var = args[i].clone();
        let var_token = sub_for_var.borrow().token_at(IntPair::new(0, 0));
        let (vstr, vtype) = {
            let t = var_token.borrow();
            (t.string.clone(), t.ttype)
        };
        if vtype != IDENT {
            return Err(PcalError::new(format!(
                "Macro expansion substitutes `{}' for assignment variable\n    at {}",
                vstr,
                result.location()
            )));
        }
        lhs_var = vstr;
        let stepped = sub_for_var.borrow().step_coord(IntPair::new(0, 0), 1);
        if stepped.is_some() {
            let mut expr_copy = sub_for_var.borrow().clone_and_normalize();
            expr_copy.tokens[0].remove(0);
            expr_copy.normalize();
            if lhs_sub.borrow().tokens.is_empty() {
                lhs_sub = expr_of(expr_copy);
            } else {
                lhs_sub.borrow_mut().prepend(&expr_copy, 0)?;
            }
        }
    }
    let mut lhs = Ast::new(Kind::Lhs(Lhs {
        var: lhs_var,
        sub: lhs_sub,
    }));
    lhs.origin = origin;
    result.kind = Kind::SingleAssign(SingleAssign {
        lhs: lhs.node(),
        rhs,
    });
    Ok(result.node())
}

// ---------------------------------------------------------------------------
// Static helpers on the input text (used by trans.performTranslation)
// ---------------------------------------------------------------------------

fn chars(s: &str) -> Vec<char> {
    s.chars().collect()
}

/// `ParseAlgorithm.uncomment`
pub fn uncomment(inp: &mut [String], beg_line: usize, beg_col: usize) -> PResult<()> {
    let mut line = beg_line;
    let mut col = beg_col;
    let mut not_done = true;
    let mut comment_depth = 0;
    let first: Vec<char> = chars(&inp[line]);
    let mut new_line: String = first[..col].iter().collect();
    while not_done && line < inp.len() {
        let old_line = chars(&inp[line]);
        let mut in_string = false;
        let n = old_line.len();
        while not_done && col < n {
            let in_char = old_line[col];
            let mut out_char = in_char;
            if in_char == '(' && !in_string && col + 1 < n && old_line[col + 1] == '*' {
                comment_depth += 1;
                out_char = ' ';
                col += 1;
                new_line.push(out_char);
            } else if in_char == '*' && !in_string && col + 1 < n && old_line[col + 1] == ')' {
                if comment_depth == 0 {
                    new_line.push(in_char);
                    out_char = ')';
                    col += 1;
                    not_done = false;
                } else {
                    comment_depth -= 1;
                    out_char = ' ';
                    col += 1;
                    new_line.push(out_char);
                }
            } else if comment_depth == 0 {
                if in_string {
                    if in_char == '"' {
                        in_string = false;
                    } else if in_char == '\\' && col + 1 < n {
                        new_line.push(in_char);
                        out_char = old_line[col + 1];
                        col += 1;
                    }
                } else if in_char == '\\' && col + 1 < n && old_line[col + 1] == '*' {
                    out_char = ' ';
                    col = n;
                } else if in_char == '"' {
                    in_string = true;
                }
            } else {
                out_char = ' ';
            }
            new_line.push(out_char);
            col += 1;
        }
        if in_string {
            return Err(PcalError::new(format!(
                "Unterminated string in line {}",
                line + 1
            )));
        }
        inp[line] = std::mem::take(&mut new_line);
        col = 0;
        line += 1;
    }
    Ok(())
}

/// `ParseAlgorithm.ProcessOptions`
pub fn process_options(inp: &[String], cur_loc: &mut IntPair) -> i32 {
    let cur_line = goto_next_non_space(inp, cur_loc);
    if substr_from(&cur_line, cur_loc.two).starts_with("options") {
        cur_loc.two += 7;
        let mut cur_line = goto_next_non_space(inp, cur_loc);
        if !substr_from(&cur_line, cur_loc.two).starts_with('(') {
            cur_loc.one = inp.len() as i32;
            debug::report_error("`PlusCal options' not followed by '('");
            return crate::trans::STATUS_EXIT_WITH_ERRORS;
        }
        cur_loc.two += 1;
        cur_line = goto_next_non_space(inp, cur_loc);
        let mut args_vec: Vec<String> = Vec::new();
        while (cur_loc.one as usize) < inp.len() && char_at(&cur_line, cur_loc.two) != ')' {
            if char_at(&cur_line, cur_loc.two) == ',' {
                cur_loc.two += 1;
            } else {
                let end_of_arg = next_delimiter_col(&cur_line, cur_loc.two);
                let cl = chars(&cur_line);
                args_vec.push(
                    cl[cur_loc.two as usize..end_of_arg as usize]
                        .iter()
                        .collect(),
                );
                cur_loc.two = end_of_arg;
            }
            cur_line = goto_next_non_space(inp, cur_loc);
        }
        if (cur_loc.one as usize) >= inp.len() {
            debug::report_error("No closing ')' found in options statement");
            return crate::trans::STATUS_EXIT_WITH_ERRORS;
        }
        cur_loc.two += 1;
        goto_next_non_space(inp, cur_loc);
        args_vec.push(String::new());
        let status = crate::trans::parse_and_process_arguments(&args_vec);
        if status != crate::trans::STATUS_OK {
            return status;
        }
    }
    crate::trans::STATUS_OK
}

fn char_at(s: &str, i: i32) -> char {
    match s.chars().nth(i as usize) {
        Some(c) if i >= 0 => c,
        _ => debug::runtime_exception("StringIndexOutOfBoundsException"),
    }
}

fn substr_from(s: &str, i: i32) -> String {
    let cs = chars(s);
    if i < 0 || i as usize > cs.len() {
        debug::runtime_exception("StringIndexOutOfBoundsException");
    }
    cs[i as usize..].iter().collect()
}

/// `ParseAlgorithm.FindToken`
pub fn find_token(
    token: &str,
    input: &[String],
    cur_loc: &mut IntPair,
    error_msg: &str,
) -> PResult<()> {
    let mut found = false;
    while !found && (cur_loc.one as usize) < input.len() {
        let cur_line = goto_next_non_space(input, cur_loc);
        let cl = chars(&cur_line);
        if substr_from(&cur_line, cur_loc.two).starts_with(token) {
            let end_loc = cur_loc.two + jlen(token);
            if end_loc as usize >= cl.len()
                || !(cl[end_loc as usize].is_alphabetic() || cl[end_loc as usize] == '_')
            {
                found = true;
                cur_loc.two = end_loc;
            }
        }
        cur_loc.two = next_space_col(&cur_line, cur_loc.two);
    }
    if !found {
        return Err(PcalError::new(error_msg));
    }
    Ok(())
}

/// Index of the first char of `s[col..]` satisfying `is_delim` (Java's
/// `str.substring(col).split(regex)[0].length()` idiom).
fn next_col_by(s: &str, col: i32, is_delim: impl Fn(&[char], usize) -> bool) -> i32 {
    let cl = chars(s);
    if col < 0 || col as usize > cl.len() {
        debug::runtime_exception("StringIndexOutOfBoundsException");
    }
    let mut i = col as usize;
    while i < cl.len() && !is_delim(&cl, i) {
        i += 1;
    }
    i as i32
}

fn next_delimiter_col(s: &str, col: i32) -> i32 {
    next_col_by(s, col, |c, i| c[i] == ' ' || c[i] == ',' || c[i] == ')')
}

fn next_space_col(s: &str, col: i32) -> i32 {
    next_col_by(s, col, |c, i| c[i] == ' ')
}

/// `ParseAlgorithm.NextNonIdChar`
pub fn next_non_id_char(s: &str, col: i32) -> i32 {
    let cl = chars(s);
    let mut cur_col = col as usize;
    let mut c = cl[col as usize];
    while cur_col < cl.len() && (c.is_alphabetic() || c.is_numeric() || c == '_') {
        cur_col += 1;
        if cur_col < cl.len() {
            c = cl[cur_col];
        }
    }
    cur_col as i32
}

/// `ParseAlgorithm.GotoNextNonSpace`
pub fn goto_next_non_space(input: &[String], cur_loc: &mut IntPair) -> String {
    let mut found = false;
    while !found && (cur_loc.one as usize) < input.len() {
        let line = chars(&input[cur_loc.one as usize]);
        while !found && (cur_loc.two as usize) < line.len() {
            if line[cur_loc.two as usize] == ' ' {
                cur_loc.two += 1;
            } else {
                found = true;
            }
        }
        if !found {
            cur_loc.one += 1;
            cur_loc.two = 0;
        }
    }
    if (cur_loc.one as usize) < input.len() {
        return input[cur_loc.one as usize].clone();
    }
    String::new()
}

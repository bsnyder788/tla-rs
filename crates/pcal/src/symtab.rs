//! Port of `pcal.PcalSymTab`.

use crate::ast::*;
use crate::debug::{PResult, PcalError};
use crate::expr::Expr;

pub const NUM_VTYPES: i32 = 7;
pub const GLOBAL: i32 = 0;
pub const LABEL: i32 = 1;
pub const PROCEDURE: i32 = 2;
pub const PROCESS: i32 = 3;
pub const PROCESSVAR: i32 = 4;
pub const PROCEDUREVAR: i32 = 5;
pub const PARAMETER: i32 = 6;

const TYPE_PREFIX: [&str; 7] = ["", "", "", "", "", "", ""];
pub const VTYPE_NAME: [&str; 7] = [
    "Global variable",
    "Label",
    "Procedure",
    "Process",
    "Process variable",
    "Procedure variable",
    "Parameter",
];

pub struct SymTabEntry {
    pub vtype: i32,
    pub id: String,
    pub context: String,
    pub c_type: String,
    pub line: i32,
    pub col: i32,
    pub use_this: String,
}

pub struct ProcedureEntry {
    pub name: String,
    pub params: NodeVec,
    pub decls: NodeVec,
    pub i_pc: Option<String>,
    pub ast: Node,
}

pub struct ProcessEntry {
    pub name: String,
    pub is_eq: bool,
    pub id: Expr,
    pub decls: NodeVec,
    pub i_pc: Option<String>,
    pub ast: Node,
}

fn first_label(body: &NodeVec) -> Option<String> {
    let b = body.borrow();
    if b.is_empty() {
        None
    } else {
        Some(b[0].borrow().labeled_stmt().label.clone())
    }
}

pub struct PcalSymTab {
    pub symtab: Vec<SymTabEntry>,
    pub procs: Vec<ProcedureEntry>,
    pub processes: Vec<ProcessEntry>,
    pub disambiguate_report: Vec<String>,
    pub error_report: String,
    pub i_pc: Option<String>,
}

impl PcalSymTab {
    pub fn new(ast: &Node) -> PResult<Self> {
        let mut st = PcalSymTab {
            symtab: Vec::new(),
            procs: Vec::new(),
            processes: Vec::new(),
            disambiguate_report: Vec::new(),
            error_report: String::new(),
            i_pc: None,
        };
        st.insert_sym(GLOBAL, "pc", "", "", 0, 0);
        st.extract_sym(ast);
        if !st.error_report.is_empty() {
            return Err(PcalError::new(st.error_report.clone()));
        }
        Ok(st)
    }

    pub fn insert_sym(
        &mut self,
        vtype: i32,
        id: &str,
        context: &str,
        c_type: &str,
        line: i32,
        col: i32,
    ) -> bool {
        if vtype == PROCEDUREVAR || vtype == PROCESSVAR || vtype == PARAMETER {
            if self.find_sym(GLOBAL, id, "") < self.symtab.len() {
                return false;
            }
            if self.find_sym_any(id, context) < self.symtab.len() {
                return false;
            }
        } else if self.find_sym(vtype, id, context) < self.symtab.len() {
            return false;
        }
        self.symtab.push(SymTabEntry {
            vtype,
            id: id.to_string(),
            context: context.to_string(),
            c_type: c_type.to_string(),
            line,
            col,
            use_this: id.to_string(),
        });
        true
    }

    fn insert_proc(&mut self, proc_: &Node) -> bool {
        let (name, params, decls, body) = {
            let b = proc_.borrow();
            let p = b.procedure();
            (
                p.name.clone(),
                p.params.clone(),
                p.decls.clone(),
                p.body.clone(),
            )
        };
        if self.find_proc(&name) < self.procs.len() {
            return false;
        }
        let i_pc = first_label(&body);
        self.procs.push(ProcedureEntry {
            name,
            params,
            decls,
            i_pc,
            ast: proc_.clone(),
        });
        true
    }

    fn insert_process(&mut self, p: &Node) -> bool {
        let (name, is_eq, id, decls, body) = {
            let b = p.borrow();
            let x = b.process();
            (
                x.name.clone(),
                x.is_eq,
                x.id.clone(),
                x.decls.clone(),
                x.body.clone(),
            )
        };
        if self.find_process(&name) < self.processes.len() {
            return false;
        }
        let i_pc = first_label(&body);
        self.processes.push(ProcessEntry {
            name,
            is_eq,
            id,
            decls,
            i_pc,
            ast: p.clone(),
        });
        true
    }

    pub fn find_sym(&self, vtype: i32, id: &str, context: &str) -> usize {
        let mut i = 0;
        while i < self.symtab.len() {
            let se = &self.symtab[i];
            if se.id == id && se.context == context && se.vtype == vtype {
                return i;
            }
            i += 1;
        }
        i
    }

    pub fn find_sym_any(&self, id: &str, context: &str) -> usize {
        let mut i = 0;
        while i < self.symtab.len() {
            let se = &self.symtab[i];
            if se.id == id && se.context == context {
                return i;
            }
            i += 1;
        }
        i
    }

    pub fn find_proc(&self, id: &str) -> usize {
        let mut i = 0;
        while i < self.procs.len() {
            if self.procs[i].name == id {
                return i;
            }
            i += 1;
        }
        i
    }

    pub fn find_process(&self, id: &str) -> usize {
        let mut i = 0;
        while i < self.processes.len() {
            if self.processes[i].name == id {
                return i;
            }
            i += 1;
        }
        i
    }

    /// `UseThis(int type, String id, String context)`
    pub fn use_this(&self, vtype: i32, id: &str, context: &str) -> String {
        let i = self.find_sym(vtype, id, context);
        if i == self.symtab.len() {
            id.to_string()
        } else {
            self.symtab[i].use_this.clone()
        }
    }

    /// `UseThis` with a possibly-null id (Java's `null` never matches).
    pub fn use_this_opt(&self, vtype: i32, id: &Option<String>, context: &str) -> Option<String> {
        id.as_ref().map(|s| self.use_this(vtype, s, context))
    }

    pub fn use_this_var(&self, id: &str, context: &str) -> String {
        let i = self.find_sym_any(id, context);
        if i == self.symtab.len() {
            return id.to_string();
        }
        let se = &self.symtab[i];
        if se.vtype == GLOBAL
            || se.vtype == PROCESSVAR
            || se.vtype == PROCEDUREVAR
            || se.vtype == PARAMETER
        {
            return se.use_this.clone();
        }
        id.to_string()
    }

    fn ambiguous(&self, id: &str) -> bool {
        let mut found = false;
        for se in &self.symtab {
            if se.use_this == id {
                if !found {
                    found = true;
                } else {
                    return true;
                }
            }
        }
        false
    }

    pub fn disambiguate(&mut self) {
        for vtype in 0..=NUM_VTYPES {
            for i in 0..self.symtab.len() {
                if self.symtab[i].vtype == vtype {
                    let mut use_this =
                        format!("{}{}", TYPE_PREFIX[vtype as usize], self.symtab[i].id);
                    self.symtab[i].use_this = use_this.clone();
                    let mut suffix_length = 0usize;
                    while vtype > 0 && self.ambiguous(&use_this) {
                        suffix_length += 1;
                        let ctx: Vec<char> = self.symtab[i].context.chars().collect();
                        if suffix_length == 1 {
                            use_this.push('_');
                        } else if suffix_length > ctx.len() + 1 {
                            use_this.push_str(&vtype.to_string());
                        } else {
                            use_this.push(ctx[suffix_length - 2]);
                        }
                        self.symtab[i].use_this = use_this.clone();
                    }
                    let se = &self.symtab[i];
                    if se.id != se.use_this {
                        let ctx = if se.context.is_empty() {
                            String::new()
                        } else {
                            format!(" of {} {}", se.c_type, se.context)
                        };
                        self.disambiguate_report.push(format!(
                            "\\* {} {}{} at line {} col {} changed to {}",
                            VTYPE_NAME[se.vtype as usize], se.id, ctx, se.line, se.col, se.use_this
                        ));
                    }
                }
            }
        }
    }

    fn extract_sym(&mut self, ast: &Node) {
        let k = ast.borrow().k();
        match k {
            K::Uniprocess => {
                let u = ast.borrow().uniprocess().clone();
                if !u.prcds.borrow().is_empty() {
                    self.insert_sym(GLOBAL, "stack", "", "", 0, 0);
                }
                for d in u.decls.borrow().clone().iter() {
                    self.extract_var_decl(d, "");
                }
                for p in u.prcds.borrow().clone().iter() {
                    self.extract_procedure(p, "");
                }
                if let Some(l) = first_label(&u.body) {
                    self.i_pc = Some(l);
                }
                for ls in u.body.borrow().clone().iter() {
                    self.extract_labeled_stmt(ls, "", "");
                }
            }
            K::Multiprocess => {
                let m = ast.borrow().multiprocess().clone();
                if !m.prcds.borrow().is_empty() {
                    self.insert_sym(GLOBAL, "stack", "", "", 0, 0);
                }
                for d in m.decls.borrow().clone().iter() {
                    self.extract_var_decl(d, "");
                }
                for p in m.prcds.borrow().clone().iter() {
                    self.extract_procedure(p, "");
                }
                for p in m.procs.borrow().clone().iter() {
                    self.extract_process(p, "");
                }
            }
            _ => crate::debug::report_bug("Unexpected AST type."),
        }
    }

    fn extract_stmt(&mut self, ast: &Node, context: &str, c_type: &str) {
        let k = ast.borrow().k();
        match k {
            K::While => {
                let w = ast.borrow().while_().clone();
                for s in w.unlab_do.borrow().clone().iter() {
                    self.extract_stmt(s, context, c_type);
                }
                for s in w.lab_do.borrow().clone().iter() {
                    self.extract_labeled_stmt(s, context, c_type);
                }
            }
            K::If => {
                let x = ast.borrow().if_().clone();
                for s in x.then.borrow().clone().iter() {
                    self.extract_stmt(s, context, c_type);
                }
                for s in x.els.borrow().clone().iter() {
                    self.extract_stmt(s, context, c_type);
                }
            }
            K::With => {
                let x = ast.borrow().with().clone();
                for s in x.do_.borrow().clone().iter() {
                    self.extract_stmt(s, context, c_type);
                }
            }
            K::LabelIf => {
                let x = ast.borrow().label_if().clone();
                for s in x.unlab_then.borrow().clone().iter() {
                    self.extract_stmt(s, context, c_type);
                }
                for s in x.lab_then.borrow().clone().iter() {
                    self.extract_labeled_stmt(s, context, c_type);
                }
                for s in x.unlab_else.borrow().clone().iter() {
                    self.extract_stmt(s, context, c_type);
                }
                for s in x.lab_else.borrow().clone().iter() {
                    self.extract_labeled_stmt(s, context, c_type);
                }
            }
            K::Either => {
                let x = ast.borrow().either().clone();
                for o in x.ors.borrow().clone().iter() {
                    for s in o.borrow().clone().iter() {
                        self.extract_stmt(s, context, c_type);
                    }
                }
            }
            K::LabelEither => {
                let x = ast.borrow().label_either().clone();
                for c in x.clauses.borrow().clone().iter() {
                    let cl = c.borrow().clause().clone();
                    for s in cl.unlab_or.borrow().clone().iter() {
                        self.extract_stmt(s, context, c_type);
                    }
                    for s in cl.lab_or.borrow().clone().iter() {
                        self.extract_labeled_stmt(s, context, c_type);
                    }
                }
            }
            K::Assign
            | K::When
            | K::PrintS
            | K::Assert
            | K::Skip
            | K::Call
            | K::Return
            | K::CallReturn
            | K::CallGoto
            | K::Goto => {}
            _ => {
                let s = ast_string(ast);
                crate::debug::report_bug(&format!("Unexpected AST type {}", s));
            }
        }
    }

    fn extract_procedure(&mut self, ast: &Node, context: &str) {
        let (name, line, col, decls, params, body) = {
            let b = ast.borrow();
            let p = b.procedure();
            (
                p.name.clone(),
                b.line,
                b.col,
                p.decls.clone(),
                p.params.clone(),
                p.body.clone(),
            )
        };
        if !self.insert_proc(ast) {
            self.error_report.push_str(&format!(
                "\nProcedure {} redefined at line {}, column {}",
                name, line, col
            ));
        }
        self.insert_sym(PROCEDURE, &name, context, "procedure", line, col);
        for d in decls.borrow().clone().iter() {
            self.extract_pvar_decl(d, &name);
        }
        for d in params.borrow().clone().iter() {
            self.extract_param_decl(d, &name);
        }
        for s in body.borrow().clone().iter() {
            self.extract_labeled_stmt(s, &name, "procedure");
        }
    }

    fn extract_process(&mut self, ast: &Node, context: &str) {
        let (name, line, col, decls, body) = {
            let b = ast.borrow();
            let p = b.process();
            (
                p.name.clone(),
                b.line,
                b.col,
                p.decls.clone(),
                p.body.clone(),
            )
        };
        if !self.insert_process(ast) {
            self.error_report.push_str(&format!(
                "\nProcess {} redefined at line {}, column {}",
                name, line, col
            ));
        }
        self.insert_sym(PROCESS, &name, context, "process", line, col);
        for d in decls.borrow().clone().iter() {
            self.extract_var_decl(d, &name);
        }
        for s in body.borrow().clone().iter() {
            self.extract_labeled_stmt(s, &name, "process");
        }
    }

    fn extract_var_decl(&mut self, ast: &Node, context: &str) {
        let (var, line, col) = {
            let b = ast.borrow();
            (b.var_decl().var.clone(), b.line, b.col)
        };
        let vtype = if context.is_empty() {
            GLOBAL
        } else {
            PROCESSVAR
        };
        if !self.insert_sym(vtype, &var, context, "process", line, col) {
            self.error_report.push_str(&format!(
                "\n{} {} redefined at line {}, column {}",
                VTYPE_NAME[vtype as usize], var, line, col
            ));
        }
    }

    fn extract_pvar_decl(&mut self, ast: &Node, context: &str) {
        let (var, line, col) = {
            let b = ast.borrow();
            (b.pvar_decl().var.clone(), b.line, b.col)
        };
        if !self.insert_sym(PROCEDUREVAR, &var, context, "procedure", line, col) {
            self.error_report.push_str(&format!(
                "\nProcedure variable {} redefined at line {}, column {}",
                var, line, col
            ));
        }
    }

    fn extract_param_decl(&mut self, ast: &Node, context: &str) {
        let (var, line, col) = {
            let b = ast.borrow();
            (b.pvar_decl().var.clone(), b.line, b.col)
        };
        if !self.insert_sym(PARAMETER, &var, context, "procedure", line, col) {
            self.error_report.push_str(&format!(
                "\nParameter {} redefined at line {}, column {}",
                var, line, col
            ));
        }
    }

    fn extract_labeled_stmt(&mut self, ast: &Node, context: &str, c_type: &str) {
        let (label, line, col, stmts) = {
            let b = ast.borrow();
            let l = b.labeled_stmt();
            (l.label.clone(), b.line, b.col, l.stmts.clone())
        };
        if !self.insert_sym(LABEL, &label, context, c_type, line, col) {
            self.error_report.push_str(&format!(
                "\nLabel {} redefined at line {}, column {}",
                label, line, col
            ));
        }
        for s in stmts.borrow().clone().iter() {
            self.extract_stmt(s, context, c_type);
        }
    }

    /// `PcalSymTab.CheckForDefaultInitValue`
    pub fn check_for_default_init_value(&self) -> PResult<()> {
        let mut errors = String::new();
        for se in &self.symtab {
            if se.id == "defaultInitValue" {
                if errors.is_empty() {
                    errors = "Cannot use `defaultInitValue' as ".into();
                } else {
                    errors.push_str(" or ");
                }
                errors.push_str(VTYPE_NAME[se.vtype as usize]);
                errors.push_str(" name");
            }
        }
        if !errors.is_empty() {
            return Err(PcalError::new(errors));
        }
        Ok(())
    }
}

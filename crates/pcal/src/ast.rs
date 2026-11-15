//! Port of `pcal.AST` (including its `toString` methods, whose output is
//! checksummed into the `BEGIN TRANSLATION` line).
//!
//! AST nodes and the `Vector`s holding them are shared and mutated in place
//! by the Java translator (the translation phase modifies the parsed AST that
//! is later printed for the checksum), so both are `Rc<RefCell<..>>`.

use crate::expr::{new_expr, Expr, PCalLocation, Region, TLAExpr, TLAToken};
use crate::params::{g, version_to_number};
use std::cell::RefCell;
use std::rc::Rc;

pub type Node = Rc<RefCell<Ast>>;
pub type NodeVec = Rc<RefCell<Vec<Node>>>;
pub type StrVec = Rc<RefCell<Vec<String>>>;
pub type ExprVec = Rc<RefCell<Vec<Expr>>>;
pub type VecVec = Rc<RefCell<Vec<NodeVec>>>;

pub fn new_vec<T>() -> Rc<RefCell<Vec<T>>> {
    Rc::new(RefCell::new(Vec::new()))
}
pub fn vec_of<T>(v: Vec<T>) -> Rc<RefCell<Vec<T>>> {
    Rc::new(RefCell::new(v))
}

pub const UNFAIR_PROC: i32 = 0;
pub const WF_PROC: i32 = 1;
pub const SF_PROC: i32 = 2;
pub const FAIRNESS_STRING: [&str; 3] = ["unfair", "wf", "sf"];

/// `PcalParams.DefaultVarInit()`
pub fn default_var_init() -> Expr {
    let line = vec![TLAToken::new("defaultInitValue", 0, 0).tok()];
    let mut e = TLAExpr::from_lines(vec![line]);
    e.normalize();
    crate::expr::expr_of(e)
}

#[derive(Clone)]
pub struct Uniprocess {
    pub name: String,
    pub decls: NodeVec,
    pub defs: Expr,
    pub macros: NodeVec,
    pub prcds: NodeVec,
    pub body: NodeVec,
}
#[derive(Clone)]
pub struct Multiprocess {
    pub name: String,
    pub decls: NodeVec,
    pub defs: Expr,
    pub macros: NodeVec,
    pub prcds: NodeVec,
    pub procs: NodeVec,
}
#[derive(Clone)]
pub struct Procedure {
    pub name: String,
    pub minus_labels: StrVec,
    pub plus_labels: StrVec,
    pub procedures_called: StrVec,
    pub params: NodeVec,
    pub decls: NodeVec,
    pub body: NodeVec,
}
#[derive(Clone)]
pub struct Process {
    pub name: String,
    pub fairness: i32,
    pub minus_labels: StrVec,
    pub plus_labels: StrVec,
    pub procedures_called: StrVec,
    pub is_eq: bool,
    pub id: Expr,
    pub decls: NodeVec,
    pub body: NodeVec,
}
#[derive(Clone)]
pub struct VarDecl {
    pub var: String,
    pub is_eq: bool,
    pub val: Expr,
}
#[derive(Clone)]
pub struct PVarDecl {
    pub var: String,
    pub val: Expr,
}
#[derive(Clone)]
pub struct LabeledStmt {
    pub label: String,
    pub stmts: NodeVec,
}
#[derive(Clone)]
pub struct While {
    pub test: Expr,
    pub unlab_do: NodeVec,
    pub lab_do: NodeVec,
}
#[derive(Clone)]
pub struct Assign {
    pub ass: NodeVec,
}
#[derive(Clone)]
pub struct SingleAssign {
    pub lhs: Node,
    pub rhs: Expr,
}
#[derive(Clone)]
pub struct Lhs {
    pub var: String,
    pub sub: Expr,
}
#[derive(Clone)]
pub struct If {
    pub test: Expr,
    pub then: NodeVec,
    pub els: NodeVec,
}
#[derive(Clone)]
pub struct Either {
    pub ors: VecVec,
}
#[derive(Clone)]
pub struct With {
    pub var: String,
    pub is_eq: bool,
    pub exp: Expr,
    pub do_: NodeVec,
}
#[derive(Clone)]
pub struct ExpStmt {
    pub exp: Expr,
}
#[derive(Clone)]
pub struct LabelIf {
    pub test: Expr,
    pub unlab_then: NodeVec,
    pub lab_then: NodeVec,
    pub unlab_else: NodeVec,
    pub lab_else: NodeVec,
}
#[derive(Clone)]
pub struct LabelEither {
    pub clauses: NodeVec,
}
#[derive(Clone)]
pub struct Clause {
    pub unlab_or: NodeVec,
    pub lab_or: NodeVec,
}
#[derive(Clone)]
pub struct Call {
    pub return_to: String,
    pub to: String,
    pub args: ExprVec,
}
#[derive(Clone)]
pub struct Return {
    pub from: Option<String>,
}
#[derive(Clone)]
pub struct CallReturn {
    pub from: Option<String>,
    pub to: String,
    pub args: ExprVec,
}
#[derive(Clone)]
pub struct CallGoto {
    pub after: String,
    pub to: String,
    pub args: ExprVec,
}
#[derive(Clone)]
pub struct Goto {
    pub to: String,
}
#[derive(Clone)]
pub struct Macro {
    pub name: String,
    pub params: StrVec,
    pub body: NodeVec,
}
#[derive(Clone)]
pub struct MacroCall {
    pub name: String,
    pub args: ExprVec,
}

#[derive(Clone)]
pub enum Kind {
    Base,
    Uniprocess(Uniprocess),
    Multiprocess(Multiprocess),
    Procedure(Procedure),
    Process(Process),
    VarDecl(VarDecl),
    PVarDecl(PVarDecl),
    LabeledStmt(LabeledStmt),
    While(While),
    Assign(Assign),
    SingleAssign(SingleAssign),
    Lhs(Lhs),
    If(If),
    Either(Either),
    With(With),
    When(ExpStmt),
    PrintS(ExpStmt),
    Assert(ExpStmt),
    Skip,
    LabelIf(LabelIf),
    LabelEither(LabelEither),
    Clause(Clause),
    Call(Call),
    Return(Return),
    CallReturn(CallReturn),
    CallGoto(CallGoto),
    Goto(Goto),
    Macro(Macro),
    MacroCall(MacroCall),
}

/// Discriminant of `Kind` (Java: `getClass()`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum K {
    Base,
    Uniprocess,
    Multiprocess,
    Procedure,
    Process,
    VarDecl,
    PVarDecl,
    LabeledStmt,
    While,
    Assign,
    SingleAssign,
    Lhs,
    If,
    Either,
    With,
    When,
    PrintS,
    Assert,
    Skip,
    LabelIf,
    LabelEither,
    Clause,
    Call,
    Return,
    CallReturn,
    CallGoto,
    Goto,
    Macro,
    MacroCall,
}

pub struct Ast {
    pub col: i32,
    pub line: i32,
    pub macro_col: i32,
    pub macro_line: i32,
    pub macro_origin_begin: Option<PCalLocation>,
    pub macro_origin_end: Option<PCalLocation>,
    pub lbl: String,
    pub lbl_location: Option<PCalLocation>,
    pub origin: Option<Region>,
    pub kind: Kind,
}

macro_rules! accessors {
    ($($get:ident, $get_mut:ident, $var:ident, $ty:ty;)*) => {
        impl Ast {
            $(
            #[allow(dead_code)]
            pub fn $get(&self) -> &$ty {
                match &self.kind {
                    Kind::$var(x) => x,
                    _ => crate::debug::runtime_exception("ClassCastException"),
                }
            }
            #[allow(dead_code)]
            pub fn $get_mut(&mut self) -> &mut $ty {
                match &mut self.kind {
                    Kind::$var(x) => x,
                    _ => crate::debug::runtime_exception("ClassCastException"),
                }
            }
            )*
        }
    };
}

accessors! {
    uniprocess, uniprocess_mut, Uniprocess, Uniprocess;
    multiprocess, multiprocess_mut, Multiprocess, Multiprocess;
    procedure, procedure_mut, Procedure, Procedure;
    process, process_mut, Process, Process;
    var_decl, var_decl_mut, VarDecl, VarDecl;
    pvar_decl, pvar_decl_mut, PVarDecl, PVarDecl;
    labeled_stmt, labeled_stmt_mut, LabeledStmt, LabeledStmt;
    while_, while_mut, While, While;
    assign, assign_mut, Assign, Assign;
    single_assign, single_assign_mut, SingleAssign, SingleAssign;
    lhs, lhs_mut, Lhs, Lhs;
    if_, if_mut, If, If;
    either, either_mut, Either, Either;
    with, with_mut, With, With;
    when, when_mut, When, ExpStmt;
    prints, prints_mut, PrintS, ExpStmt;
    assert_, assert_mut, Assert, ExpStmt;
    label_if, label_if_mut, LabelIf, LabelIf;
    label_either, label_either_mut, LabelEither, LabelEither;
    clause, clause_mut, Clause, Clause;
    call, call_mut, Call, Call;
    ret, ret_mut, Return, Return;
    call_return, call_return_mut, CallReturn, CallReturn;
    call_goto, call_goto_mut, CallGoto, CallGoto;
    goto, goto_mut, Goto, Goto;
    macro_, macro_mut, Macro, Macro;
    macro_call, macro_call_mut, MacroCall, MacroCall;
}

impl Ast {
    pub fn new(kind: Kind) -> Self {
        Ast {
            col: 0,
            line: 0,
            macro_col: 0,
            macro_line: -1,
            macro_origin_begin: None,
            macro_origin_end: None,
            lbl: String::new(),
            lbl_location: None,
            origin: None,
            kind,
        }
    }

    pub fn k(&self) -> K {
        match &self.kind {
            Kind::Base => K::Base,
            Kind::Uniprocess(_) => K::Uniprocess,
            Kind::Multiprocess(_) => K::Multiprocess,
            Kind::Procedure(_) => K::Procedure,
            Kind::Process(_) => K::Process,
            Kind::VarDecl(_) => K::VarDecl,
            Kind::PVarDecl(_) => K::PVarDecl,
            Kind::LabeledStmt(_) => K::LabeledStmt,
            Kind::While(_) => K::While,
            Kind::Assign(_) => K::Assign,
            Kind::SingleAssign(_) => K::SingleAssign,
            Kind::Lhs(_) => K::Lhs,
            Kind::If(_) => K::If,
            Kind::Either(_) => K::Either,
            Kind::With(_) => K::With,
            Kind::When(_) => K::When,
            Kind::PrintS(_) => K::PrintS,
            Kind::Assert(_) => K::Assert,
            Kind::Skip => K::Skip,
            Kind::LabelIf(_) => K::LabelIf,
            Kind::LabelEither(_) => K::LabelEither,
            Kind::Clause(_) => K::Clause,
            Kind::Call(_) => K::Call,
            Kind::Return(_) => K::Return,
            Kind::CallReturn(_) => K::CallReturn,
            Kind::CallGoto(_) => K::CallGoto,
            Kind::Goto(_) => K::Goto,
            Kind::Macro(_) => K::Macro,
            Kind::MacroCall(_) => K::MacroCall,
        }
    }

    pub fn node(self) -> Node {
        Rc::new(RefCell::new(self))
    }

    /// `AST.location()`
    pub fn location(&self) -> String {
        if self.macro_line < 0 {
            format!("line {}, column {}", self.line, self.col)
        } else {
            format!(
                "line {}, column {} of macro called at line {}, column {}",
                self.line, self.col, self.macro_line, self.macro_col
            )
        }
    }

    /// `getOrigin()` for code that dereferences it (Java NPE when null).
    pub fn origin_nn(&self) -> Region {
        match self.origin {
            Some(r) => r,
            None => crate::debug::runtime_exception("NullPointerException"),
        }
    }
}

// ---- constructors with Java's default field values ----

pub fn mk(kind: Kind) -> Node {
    Ast::new(kind).node()
}

pub fn new_uniprocess() -> Uniprocess {
    Uniprocess {
        name: String::new(),
        decls: new_vec(),
        defs: new_expr(),
        macros: new_vec(),
        prcds: new_vec(),
        body: new_vec(),
    }
}
pub fn new_multiprocess() -> Multiprocess {
    Multiprocess {
        name: String::new(),
        decls: new_vec(),
        defs: new_expr(),
        macros: new_vec(),
        prcds: new_vec(),
        procs: new_vec(),
    }
}
pub fn new_procedure() -> Procedure {
    Procedure {
        name: String::new(),
        minus_labels: new_vec(),
        plus_labels: new_vec(),
        procedures_called: new_vec(),
        params: new_vec(),
        decls: new_vec(),
        body: new_vec(),
    }
}
pub fn new_process() -> Process {
    Process {
        name: String::new(),
        fairness: UNFAIR_PROC,
        minus_labels: new_vec(),
        plus_labels: new_vec(),
        procedures_called: new_vec(),
        is_eq: true,
        id: new_expr(),
        decls: new_vec(),
        body: new_vec(),
    }
}
pub fn new_var_decl() -> VarDecl {
    VarDecl {
        var: String::new(),
        is_eq: true,
        val: default_var_init(),
    }
}
pub fn new_pvar_decl() -> PVarDecl {
    PVarDecl {
        var: String::new(),
        val: default_var_init(),
    }
}
pub fn new_labeled_stmt() -> LabeledStmt {
    LabeledStmt {
        label: String::new(),
        stmts: new_vec(),
    }
}
pub fn new_lhs_node() -> Node {
    mk(Kind::Lhs(Lhs {
        var: String::new(),
        sub: new_expr(),
    }))
}
pub fn new_single_assign() -> SingleAssign {
    SingleAssign {
        lhs: new_lhs_node(),
        rhs: new_expr(),
    }
}

/// `PVarDecl.toVarDecl()`
pub fn pvar_to_var_decl(n: &Node) -> Node {
    let b = n.borrow();
    let pv = b.pvar_decl();
    let mut r = Ast::new(Kind::VarDecl(VarDecl {
        var: pv.var.clone(),
        is_eq: true,
        val: pv.val.clone(),
    }));
    r.origin = b.origin;
    r.node()
}

// ---------------------------------------------------------------------------
// toString
// ---------------------------------------------------------------------------

/// The static `indentDepth`/`curIndent` state of `AST.toString()`.
pub struct Fmt {
    depth: usize,
    cur: Vec<i32>,
    debug: bool,
    old_version: bool,
}

impl Fmt {
    pub fn new() -> Self {
        let (debug, ver) = g(|g| (g.debug, g.input_version_number));
        Fmt {
            depth: 0,
            cur: vec![0; 105],
            debug,
            old_version: ver < version_to_number("1.5"),
        }
    }
    fn indent(&mut self, s: &str) -> String {
        if self.depth + 1 >= self.cur.len() {
            crate::debug::runtime_exception("ArrayIndexOutOfBoundsException");
        }
        self.cur[self.depth + 1] = self.cur[self.depth] + crate::expr::jlen(s);
        self.depth += 1;
        s.to_string()
    }
    fn end_indent(&mut self) -> String {
        self.depth -= 1;
        String::new()
    }
    fn new_line(&self) -> String {
        let mut r = String::from("\n");
        for _ in 0..self.cur[self.depth] {
            r.push(' ');
        }
        r
    }
}

impl Default for Fmt {
    fn default() -> Self {
        Self::new()
    }
}

fn line_col(f: &Fmt, a: &Ast) -> String {
    if f.debug {
        format!("(*{}, {}*)", a.line, a.col)
    } else {
        String::new()
    }
}

fn bool_to_eq_or_in(is_eq: bool) -> &'static str {
    if is_eq {
        "\"=\""
    } else {
        "\"\\\\in\""
    }
}

fn expr_str(e: &Expr) -> String {
    e.borrow().to_java_string()
}

/// `AST.VectorToSeqString` for a vector of nodes.
pub fn nodes_to_seq(f: &mut Fmt, v: &NodeVec) -> String {
    let items: Vec<Node> = v.borrow().clone();
    let mut r = f.indent("<<");
    for (i, n) in items.iter().enumerate() {
        if i > 0 {
            r.push_str(", ");
            r.push_str(&f.new_line());
        }
        r.push_str(&to_string(f, n));
    }
    r.push_str(">>");
    r.push_str(&f.end_indent());
    r
}

/// `AST.VectorToSeqString` for a vector of strings or expressions.
fn strs_to_seq(f: &mut Fmt, items: &[String]) -> String {
    let mut r = f.indent("<<");
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            r.push_str(", ");
            r.push_str(&f.new_line());
        }
        r.push_str(s);
    }
    r.push_str(">>");
    r.push_str(&f.end_indent());
    r
}

fn exprs_to_seq(f: &mut Fmt, v: &ExprVec) -> String {
    let items: Vec<String> = v.borrow().iter().map(expr_str).collect();
    strs_to_seq(f, &items)
}

/// `AST.VectorToSeqQuotedString`
fn quoted_seq(f: &mut Fmt, v: &StrVec) -> String {
    let items = v.borrow().clone();
    let mut r = f.indent("<<");
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            r.push_str(", ");
        }
        r.push('"');
        r.push_str(s);
        r.push('"');
    }
    r.push_str(">>");
    r.push_str(&f.end_indent());
    r
}

/// `AST.VectorOfVectorsToSeqString`
fn vecvec_to_seq(f: &mut Fmt, v: &VecVec) -> String {
    let items = v.borrow().clone();
    let mut r = f.indent("<< ");
    for (i, nv) in items.iter().enumerate() {
        if i > 0 {
            r.push_str(", ");
            r.push_str(&f.new_line());
        }
        r.push_str(&nodes_to_seq(f, nv));
    }
    r.push_str(" >>");
    r.push_str(&f.end_indent());
    r
}

fn opt_str(s: &Option<String>) -> String {
    match s {
        Some(s) => s.clone(),
        None => "null".into(),
    }
}

/// `AST.toString()` (evaluated left to right like the Java concatenations).
pub fn to_string(f: &mut Fmt, n: &Node) -> String {
    let a = n.borrow();
    let lc = line_col(f, &a);
    let mut s = String::new();
    match &a.kind {
        Kind::Base => {
            // java.lang.Object.toString(); never printed in practice.
            s.push_str("pcal.AST");
        }
        Kind::Uniprocess(u) => {
            s += &f.indent(&lc);
            s += "[type     |-> \"uniprocess\", ";
            s += &f.new_line();
            s += &format!(" name  |-> \"{}\", ", u.name);
            s += &f.new_line();
            s += &f.indent(" decls  |-> ");
            s += &nodes_to_seq(f, &u.decls);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" defs   |-> ");
            s += &expr_str(&u.defs);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" prcds  |-> ");
            s += &nodes_to_seq(f, &u.prcds);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" body  |-> ");
            s += &nodes_to_seq(f, &u.body);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::Multiprocess(m) => {
            s += &f.indent(&lc);
            s += "[type    |-> \"multiprocess\", ";
            s += &f.new_line();
            s += &format!(" name  |-> \"{}\", ", m.name);
            s += &f.new_line();
            s += &f.indent(" decls |-> ");
            s += &nodes_to_seq(f, &m.decls);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" defs  |-> ");
            s += &expr_str(&m.defs);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" prcds |-> ");
            s += &nodes_to_seq(f, &m.prcds);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" procs |-> ");
            s += &nodes_to_seq(f, &m.procs);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::Procedure(p) => {
            if f.old_version {
                s += &f.indent(&lc);
                s += &format!("[name   |-> \"{}\", ", p.name);
                s += &f.new_line();
                s += &f.indent(" params |-> ");
                s += &nodes_to_seq(f, &p.params);
                s += ",";
                s += &f.end_indent();
                s += &f.new_line();
                s += &f.indent(" decls  |-> ");
                s += &nodes_to_seq(f, &p.decls);
                s += ",";
                s += &f.end_indent();
                s += &f.new_line();
                s += &f.indent(" body   |-> ");
                s += &nodes_to_seq(f, &p.body);
                s += "]";
                s += &f.end_indent();
                s += &f.end_indent();
            } else {
                s += &f.indent(&lc);
                s += &format!("[name   |-> \"{}\", ", p.name);
                s += &f.new_line();
                s += "minusLabels |-> ";
                s += &quoted_seq(f, &p.minus_labels);
                s += ", plusLabels |->";
                s += &quoted_seq(f, &p.plus_labels);
                s += ", proceduresCalled |->";
                s += &quoted_seq(f, &p.procedures_called);
                s += ",";
                s += &f.new_line();
                s += &f.indent(" params |-> ");
                s += &nodes_to_seq(f, &p.params);
                s += ",";
                s += &f.end_indent();
                s += &f.new_line();
                s += &f.indent(" decls  |-> ");
                s += &nodes_to_seq(f, &p.decls);
                s += ",";
                s += &f.end_indent();
                s += &f.new_line();
                s += &f.indent(" body   |-> ");
                s += &nodes_to_seq(f, &p.body);
                s += "]";
                s += &f.end_indent();
                s += &f.end_indent();
            }
        }
        Kind::Process(p) => {
            if f.old_version {
                s += &f.indent(&lc);
                s += &format!("[name   |-> \"{}\", ", p.name);
                s += &f.new_line();
                s += &format!(" eqOrIn |-> {},", bool_to_eq_or_in(p.is_eq));
                s += &f.new_line();
                s += &format!(" id     |-> {},", expr_str(&p.id));
                s += &f.new_line();
                s += &f.indent(" decls  |-> ");
                s += &nodes_to_seq(f, &p.decls);
                s += ",";
                s += &f.end_indent();
                s += &f.new_line();
                s += &f.indent(" body   |-> ");
                s += &nodes_to_seq(f, &p.body);
                s += "]";
                s += &f.end_indent();
                s += &f.end_indent();
            } else {
                s += &f.indent(&lc);
                s += &format!("[name   |-> \"{}\",", p.name);
                s += &f.new_line();
                s += &format!(
                    " fairness |-> \"{}\", minusLabels |-> ",
                    FAIRNESS_STRING[p.fairness as usize]
                );
                s += &quoted_seq(f, &p.minus_labels);
                s += ", plusLabels |->";
                s += &quoted_seq(f, &p.plus_labels);
                s += ", proceduresCalled |->";
                s += &quoted_seq(f, &p.procedures_called);
                s += ",";
                s += &f.new_line();
                s += &format!(" eqOrIn |-> {},", bool_to_eq_or_in(p.is_eq));
                s += &f.new_line();
                s += &format!(" id     |-> {},", expr_str(&p.id));
                s += &f.new_line();
                s += &f.indent(" decls  |-> ");
                s += &nodes_to_seq(f, &p.decls);
                s += ",";
                s += &f.end_indent();
                s += &f.new_line();
                s += &f.indent(" body   |-> ");
                s += &nodes_to_seq(f, &p.body);
                s += "]";
                s += &f.end_indent();
                s += &f.end_indent();
            }
        }
        Kind::VarDecl(v) => {
            s += &f.indent(&lc);
            s += &format!(
                "[var |-> \"{}\", eqOrIn |-> {}, val |-> {}]",
                v.var,
                bool_to_eq_or_in(v.is_eq),
                expr_str(&v.val)
            );
            s += &f.end_indent();
        }
        Kind::PVarDecl(v) => {
            s += &f.indent(&lc);
            s += &format!(
                "[var |-> \"{}\", eqOrIn |-> \"=\", val |-> {}]",
                v.var,
                expr_str(&v.val)
            );
            s += &f.end_indent();
        }
        Kind::LabeledStmt(l) => {
            s += &f.indent(&lc);
            s += &format!("[label |-> \"{}\",", l.label);
            s += &f.new_line();
            s += &f.indent(" stmts |-> ");
            s += &nodes_to_seq(f, &l.stmts);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::While(w) => {
            s += &f.indent(&lc);
            s += "[type    |-> \"while\", ";
            s += &f.new_line();
            s += &format!(" test    |-> {},", expr_str(&w.test));
            s += &f.new_line();
            s += &f.indent(" labDo   |-> ");
            s += &nodes_to_seq(f, &w.lab_do);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" unlabDo |-> ");
            s += &nodes_to_seq(f, &w.unlab_do);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::Assign(x) => {
            s += &f.indent(&lc);
            s += "[type |-> \"assignment\",";
            s += &f.new_line();
            s += &f.indent(" ass  |-> ");
            s += &nodes_to_seq(f, &x.ass);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::SingleAssign(x) => {
            s += &f.indent(&lc);
            s += "[lhs |-> ";
            s += &to_string(f, &x.lhs);
            s += ",";
            s += &f.new_line();
            s += &format!(" rhs |-> {}]", expr_str(&x.rhs));
            s += &f.end_indent();
        }
        Kind::Lhs(x) => {
            s += &lc;
            s += &format!("[var |-> \"{}\", sub |-> {}]", x.var, expr_str(&x.sub));
        }
        Kind::If(x) => {
            s += &f.indent(&lc);
            s += "[type    |-> \"if\", ";
            s += &f.new_line();
            s += &format!(" test    |-> {},", expr_str(&x.test));
            s += &f.new_line();
            s += &f.indent(" then |-> ");
            s += &nodes_to_seq(f, &x.then);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" else |-> ");
            s += &nodes_to_seq(f, &x.els);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::Either(x) => {
            s += &f.indent(&lc);
            s += "[type |-> \"either\", ";
            s += &f.new_line();
            s += &f.indent(" ors  |-> ");
            s += &vecvec_to_seq(f, &x.ors);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::With(x) => {
            s += &f.indent(&lc);
            s += "[type   |-> \"with\", ";
            s += &f.new_line();
            s += &format!(" var    |-> \"{}\",", x.var);
            s += &f.new_line();
            s += &format!(" eqOrIn |-> {},", bool_to_eq_or_in(x.is_eq));
            s += &f.new_line();
            s += &format!(" exp    |-> {},", expr_str(&x.exp));
            s += &f.new_line();
            s += &f.indent(" do     |-> ");
            s += &nodes_to_seq(f, &x.do_);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::When(x) | Kind::PrintS(x) | Kind::Assert(x) => {
            let ty = match &a.kind {
                Kind::When(_) => "when",
                Kind::PrintS(_) => "print",
                _ => "assert",
            };
            s += &f.indent(&lc);
            s += &format!("[type |-> \"{}\", ", ty);
            s += &f.new_line();
            s += &format!(" exp |-> {}]", expr_str(&x.exp));
            s += &f.end_indent();
        }
        Kind::Skip => {
            s += &lc;
            s += "[type |-> \"skip\"]";
        }
        Kind::LabelIf(x) => {
            s += &f.indent(&lc);
            s += "[type      |-> \"labelIf\",";
            s += &f.new_line();
            s += &format!(" test      |-> {},", expr_str(&x.test));
            s += &f.new_line();
            s += &f.indent(" unlabThen |-> ");
            s += &nodes_to_seq(f, &x.unlab_then);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" labThen   |-> ");
            s += &nodes_to_seq(f, &x.lab_then);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" unlabElse |-> ");
            s += &nodes_to_seq(f, &x.unlab_else);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" labElse   |-> ");
            s += &nodes_to_seq(f, &x.lab_else);
            s += "]";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.end_indent();
        }
        Kind::LabelEither(x) => {
            s += &f.indent(&lc);
            s += "[type    |-> \"labelEither\",";
            s += &f.new_line();
            s += &f.indent(" clauses |-> ");
            s += &nodes_to_seq(f, &x.clauses);
            s += "]";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.end_indent();
        }
        Kind::Clause(x) => {
            s += &f.indent(&lc);
            s += &f.indent("[unlabOr |-> ");
            s += &nodes_to_seq(f, &x.unlab_or);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" labOr   |-> ");
            s += &nodes_to_seq(f, &x.lab_or);
            s += "]";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.end_indent();
        }
        Kind::Call(x) => {
            s += &f.indent(&lc);
            s += "[type     |-> \"call\",";
            s += &f.new_line();
            s += &format!(" returnTo |-> \"{}\",", x.return_to);
            s += &f.new_line();
            s += &format!(" to       |-> \"{}\",", x.to);
            s += &f.new_line();
            s += &f.indent(" args     |-> ");
            s += &exprs_to_seq(f, &x.args);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::Return(x) => {
            s += &lc;
            s += &format!("[type |-> \"return\", from |-> \"{}\"]", opt_str(&x.from));
        }
        Kind::CallReturn(x) => {
            s += &f.indent(&lc);
            s += "[type     |-> \"callReturn\",";
            s += &f.new_line();
            s += &format!(" from     |-> \"{}\",", opt_str(&x.from));
            s += &f.new_line();
            s += &format!(" to       |-> \"{}\",", x.to);
            s += &f.new_line();
            s += &f.indent("args     |-> ");
            s += &exprs_to_seq(f, &x.args);
            s += "]";
            s += &f.new_line();
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::CallGoto(x) => {
            s += &f.indent(&lc);
            s += "[type     |-> \"callGoto\",";
            s += &f.new_line();
            s += &format!(" after    |-> \"{}\",", x.after);
            s += &f.new_line();
            s += &format!(" to       |-> \"{}\",", x.to);
            s += &f.new_line();
            s += &f.indent("args     |-> ");
            s += &exprs_to_seq(f, &x.args);
            s += "]";
            s += &f.new_line();
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::Goto(x) => {
            s += &lc;
            s += &format!("[type |-> \"goto\",  to |-> \"{}\"]", x.to);
        }
        Kind::Macro(x) => {
            s += &f.indent(&lc);
            s += &format!("[name   |-> \"{}\", ", x.name);
            s += &f.new_line();
            s += &f.indent(" params |-> ");
            let ps = x.params.borrow().clone();
            s += &strs_to_seq(f, &ps);
            s += ",";
            s += &f.end_indent();
            s += &f.new_line();
            s += &f.indent(" body   |-> ");
            s += &nodes_to_seq(f, &x.body);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
        Kind::MacroCall(x) => {
            s += &f.indent(&lc);
            s += "[type |-> \"macrocall\",";
            s += &f.new_line();
            s += &format!(" name |-> \"{}\",", x.name);
            s += &f.new_line();
            s += &f.indent(" args     |-> ");
            s += &exprs_to_seq(f, &x.args);
            s += "]";
            s += &f.end_indent();
            s += &f.end_indent();
        }
    }
    s
}

/// `ast.toString()` with fresh indentation state.
pub fn ast_string(n: &Node) -> String {
    let mut f = Fmt::new();
    to_string(&mut f, n)
}

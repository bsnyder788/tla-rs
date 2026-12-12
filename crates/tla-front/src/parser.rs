//! TLA+ parser: a port of SANY's JavaCC grammar `javacc/tla+.jj` together
//! with its helper classes `OperatorStack`, `Operators`, `Operator` and
//! `JunctionListContext` (all in `tla2sany/parser/`).
//!
//! The structure deliberately follows the Java productions one-to-one so that
//! the accepted language is the same:
//!
//! * Expressions are parsed as flat sequences of prefix/infix/postfix
//!   operators and operands that are pushed on an operator stack and reduced
//!   by precedence ranges (`OperatorStack.reduceStack`), including SANY's
//!   precedence-conflict errors (`a = b = c`, `a \/ b /\ c`, ...).
//! * The end of a definition body is found with SANY's `belchDEF` trick: a
//!   fictitious DEFBREAK token is inserted before the left-hand side of the
//!   next definition.
//! * Bulleted conjunction/disjunction lists use `JunctionListContext`: every
//!   token that may continue an expression must be strictly to the right of
//!   the innermost bullet, and `checkIndentation` rejects any token of an item
//!   at or left of its bullet.
//!
//! The output is the crate's [`crate::ast`] (not SANY's concrete syntax tree).

use crate::ast::*;
use crate::lexer::{StepTok, Tok, Token};
use std::rc::Rc;

#[derive(Debug, Clone)]
pub struct ParseError {
    pub msg: String,
    pub line: u32,
    pub col: u32,
}

type PResult<T> = Result<T, ParseError>;
/// A `!`-path component: name plus optional (argument, shape) list.
type BangComp = (String, Option<Vec<(Expr, Shape)>>);

// ------------------------------------------------------------- operators

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fix {
    Prefix,
    Infix,
    Postfix,
    /// `\X` (SANY's "nfix": infix that builds an n-ary N_Times node).
    Nfix,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Assoc {
    None,
    Left,
    Right,
}

/// A row of SANY's `Operators.CanonicalOperators` table.
#[derive(Clone, Copy, Debug)]
pub struct Oper {
    /// SANY's canonical identifier (e.g. `\land`).
    pub id: &'static str,
    pub low: u16,
    pub high: u16,
    pub assoc: Assoc,
    pub fix: Fix,
}

impl PartialEq for Oper {
    fn eq(&self, o: &Oper) -> bool {
        self.id == o.id
    }
}

impl Oper {
    fn is_prefix(&self) -> bool {
        self.fix == Fix::Prefix
    }
    fn is_infix(&self) -> bool {
        matches!(self.fix, Fix::Infix | Fix::Nfix)
    }
    fn is_postfix(&self) -> bool {
        self.fix == Fix::Postfix
    }
    fn assoc_left(&self) -> bool {
        self.assoc == Assoc::Left
    }
    fn assoc_right(&self) -> bool {
        self.assoc == Assoc::Right
    }
}

fn succ(l: &Oper, r: &Oper) -> bool {
    l.low > r.high
}
fn prec(l: &Oper, r: &Oper) -> bool {
    l.high < r.low
}

macro_rules! op {
    ($id:expr, $l:expr, $h:expr, $a:ident, $f:ident) => {
        Oper {
            id: $id,
            low: $l,
            high: $h,
            assoc: Assoc::$a,
            fix: Fix::$f,
        }
    };
}

/// `Operators.CanonicalOperators`, verbatim.
pub const SANY_OPERATORS: &[Oper] = &[
    op!("[", 160, 160, Left, Postfix),
    op!(".", 170, 170, Left, Infix),
    op!("'", 150, 150, None, Postfix),
    op!("^", 140, 140, None, Infix),
    op!("/", 130, 130, None, Infix),
    op!("*", 130, 130, Left, Infix),
    op!("-", 110, 110, Left, Infix),
    op!("-.", 120, 120, None, Prefix),
    op!("+", 100, 100, Left, Infix),
    op!("=", 50, 50, None, Infix),
    op!("\\lnot", 40, 40, Left, Prefix),
    op!("\\land", 30, 30, Left, Infix),
    op!("\\lor", 30, 30, Left, Infix),
    op!("~>", 20, 20, None, Infix),
    op!("=>", 10, 10, None, Infix),
    op!("[]", 40, 150, None, Prefix),
    op!("<>", 40, 150, None, Prefix),
    op!("ENABLED", 40, 150, None, Prefix),
    op!("UNCHANGED", 40, 150, None, Prefix),
    op!("SUBSET", 80, 80, None, Prefix),
    op!("UNION", 80, 80, None, Prefix),
    op!("DOMAIN", 90, 90, None, Prefix),
    op!("^+", 150, 150, None, Postfix),
    op!("^*", 150, 150, None, Postfix),
    op!("^#", 150, 150, None, Postfix),
    op!("\\cdot", 50, 140, Left, Infix),
    op!("\\equiv", 20, 20, None, Infix),
    op!("-+->", 20, 20, None, Infix),
    op!("/=", 50, 50, None, Infix),
    op!("\\subseteq", 50, 50, None, Infix),
    op!("\\in", 50, 50, None, Infix),
    op!("\\notin", 50, 50, None, Infix),
    op!("<", 50, 50, None, Infix),
    op!("\\leq", 50, 50, None, Infix),
    op!(">", 50, 50, None, Infix),
    op!("\\geq", 50, 50, None, Infix),
    op!("\\times", 100, 130, Left, Nfix),
    op!("\\", 80, 80, None, Infix),
    op!("\\intersect", 80, 80, Left, Infix),
    op!("\\union", 80, 80, Left, Infix),
    op!("...", 90, 90, None, Infix),
    op!("..", 90, 90, None, Infix),
    op!("|", 100, 110, Left, Infix),
    op!("||", 100, 110, Left, Infix),
    op!("&&", 130, 130, Left, Infix),
    op!("&", 130, 130, Left, Infix),
    op!("$$", 90, 130, Left, Infix),
    op!("$", 90, 130, Left, Infix),
    op!("??", 90, 130, Left, Infix),
    op!("%%", 100, 110, Left, Infix),
    op!("%", 100, 110, None, Infix),
    op!("##", 90, 130, Left, Infix),
    op!("++", 100, 100, Left, Infix),
    op!("--", 110, 110, Left, Infix),
    op!("**", 130, 130, Left, Infix),
    op!("//", 130, 130, None, Infix),
    op!("^^", 140, 140, None, Infix),
    op!("@@", 60, 60, Left, Infix),
    op!("!!", 90, 130, None, Infix),
    op!("|-", 50, 50, None, Infix),
    op!("|=", 50, 50, None, Infix),
    op!("-|", 50, 50, None, Infix),
    op!("=|", 50, 50, None, Infix),
    op!("<:", 70, 70, None, Infix),
    op!(":>", 70, 70, None, Infix),
    op!(":=", 50, 50, None, Infix),
    op!("::=", 50, 50, None, Infix),
    op!("\\oplus", 100, 100, Left, Infix),
    op!("\\ominus", 110, 110, Left, Infix),
    op!("\\odot", 130, 130, Left, Infix),
    op!("\\oslash", 130, 130, None, Infix),
    op!("\\otimes", 130, 130, Left, Infix),
    op!("\\uplus", 90, 130, Left, Infix),
    op!("\\sqcap", 90, 130, Left, Infix),
    op!("\\sqcup", 90, 130, Left, Infix),
    op!("\\div", 130, 130, None, Infix),
    op!("\\wr", 90, 140, None, Infix),
    op!("\\star", 130, 130, Left, Infix),
    op!("\\o", 130, 130, Left, Infix),
    op!("\\bigcirc", 130, 130, Left, Infix),
    op!("\\bullet", 130, 130, Left, Infix),
    op!("\\prec", 50, 50, None, Infix),
    op!("\\succ", 50, 50, None, Infix),
    op!("\\preceq", 50, 50, None, Infix),
    op!("\\succeq", 50, 50, None, Infix),
    op!("\\sim", 50, 50, None, Infix),
    op!("\\simeq", 50, 50, None, Infix),
    op!("\\ll", 50, 50, None, Infix),
    op!("\\gg", 50, 50, None, Infix),
    op!("\\asymp", 50, 50, None, Infix),
    op!("\\subset", 50, 50, None, Infix),
    op!("\\supset", 50, 50, None, Infix),
    op!("\\supseteq", 50, 50, None, Infix),
    op!("\\approx", 50, 50, None, Infix),
    op!("\\cong", 50, 50, None, Infix),
    op!("\\sqsubset", 50, 50, None, Infix),
    op!("\\sqsubseteq", 50, 50, None, Infix),
    op!("\\sqsupset", 50, 50, None, Infix),
    op!("\\sqsupseteq", 50, 50, None, Infix),
    op!("\\doteq", 50, 50, None, Infix),
    op!("\\propto", 50, 50, None, Infix),
];

const VOID_OP: Oper = op!("$$_void", 0, 0, None, Infix);

/// Map a canonical Rust-AST operator name to SANY's canonical identifier
/// (`Operators.resolveSynonym`). Names without a synonym map to themselves.
pub fn sany_canonical(name: &str) -> &str {
    match name {
        "/\\" => "\\land",
        "\\/" => "\\lor",
        "~" => "\\lnot",
        "<=>" => "\\equiv",
        "<=" => "\\leq",
        ">=" => "\\geq",
        "\\X" => "\\times",
        "(+)" => "\\oplus",
        "(-)" => "\\ominus",
        "(.)" => "\\odot",
        "(/)" => "\\oslash",
        "(\\X)" => "\\otimes",
        _ => name,
    }
}

/// Look up an operator by canonical Rust name (`Operators.getOperator`).
pub fn sany_operator(name: &str) -> Option<Oper> {
    let id = sany_canonical(name);
    SANY_OPERATORS.iter().find(|o| o.id == id).copied()
}

fn mixfix(o: &Oper) -> Option<Oper> {
    if o.is_prefix() {
        return Some(*o);
    }
    if o.id == "-" {
        return sany_operator("-.");
    }
    None
}

fn fcn_op() -> Oper {
    SANY_OPERATORS[0]
}

const PREFIX_SYMS: &[&str] = &["~", "[]", "<>"];
const PREFIX_KWS: &[&str] = &["ENABLED", "UNCHANGED", "SUBSET", "UNION", "DOMAIN"];
const POSTFIX_SYMS: &[&str] = &["'", "^+", "^*", "^#"];

fn is_infix_name(s: &str) -> bool {
    match sany_operator(s) {
        Some(o) => o.is_infix() && o.id != ".",
        None => false,
    }
}

// ------------------------------------------------------- token predicates

fn is_sym(t: &Token, s: &str) -> bool {
    matches!(&t.tok, Tok::Sym(x) if x == s)
}
fn is_kw(t: &Token, s: &str) -> bool {
    matches!(&t.tok, Tok::Kw(x) if *x == s)
}
fn is_ident(t: &Token) -> bool {
    matches!(&t.tok, Tok::Ident(_))
}
/// PrefixOpToken (does not include `-.`).
fn is_prefix_tok(t: &Token) -> bool {
    match &t.tok {
        Tok::Sym(s) => PREFIX_SYMS.contains(&s.as_str()),
        Tok::Kw(k) => PREFIX_KWS.contains(k),
        _ => false,
    }
}
/// NEPrefixOpToken (PrefixOpToken plus `-.`).
fn is_ne_prefix_tok(t: &Token) -> bool {
    is_prefix_tok(t) || is_sym(t, "-.")
}
fn is_infix_tok(t: &Token) -> bool {
    matches!(&t.tok, Tok::Sym(s) if is_infix_name(s))
}
fn is_postfix_tok(t: &Token) -> bool {
    matches!(&t.tok, Tok::Sym(s) if POSTFIX_SYMS.contains(&s.as_str()))
}
/// `isOp` in `belchDEF` (any operator token).
fn is_any_op_tok(t: &Token) -> bool {
    is_ne_prefix_tok(t) || is_infix_tok(t) || is_postfix_tok(t)
}
/// The junction-list bullet tokens `/\` (AND) and `\/` (OR); `\land`/`\lor`
/// are different tokens in SANY and cannot be bullets.
fn bullet_kind(t: &Token) -> Option<bool> {
    match &t.tok {
        Tok::Sym(s) if s == "/\\" && (t.image == "/\\" || t.image == "∧") => Some(true),
        Tok::Sym(s) if s == "\\/" && (t.image == "\\/" || t.image == "∨") => Some(false),
        _ => None,
    }
}
fn is_open_start(t: &Token) -> bool {
    matches!(&t.tok, Tok::Kw("CASE" | "CHOOSE" | "IF" | "LET"))
        || matches!(&t.tok, Tok::Sym(s) if s == "\\E" || s == "\\A" || s == "\\EE" || s == "\\AA")
}
/// `isFieldNameToken`: reserved words that may be used as field names,
/// module names, etc.
fn is_field_name_kw(t: &Token) -> bool {
    match &t.tok {
        Tok::Kw(k) => matches!(
            *k,
            "ACTION"
                | "ASSUME"
                | "[]ASSUME"
                | "ASSUMPTION"
                | "CASE"
                | "CHOOSE"
                | "CONSTANT"
                | "ELSE"
                | "EXCEPT"
                | "EXTENDS"
                | "IF"
                | "INSTANCE"
                | "LET"
                | "IN"
                | "LOCAL"
                | "MODULE"
                | "NEW"
                | "OTHER"
                | "PROPOSITION"
                | "SF_"
                | "STATE"
                | "THEN"
                | "BY"
                | "ONLY"
                | "DEFINE"
                | "DEF"
                | "THEOREM"
                | "USE"
                | "HIDE"
                | "HAVE"
                | "OBVIOUS"
                | "OMITTED"
                | "LAMBDA"
                | "TAKE"
                | "PROOF"
                | "PROVE"
                | "[]PROVE"
                | "QED"
                | "RECURSIVE"
                | "TEMPORAL"
                | "PICK"
                | "WITNESS"
                | "SUFFICES"
                | "VARIABLE"
                | "WF_"
                | "WITH"
                | "ENABLED"
                | "UNCHANGED"
                | "SUBSET"
                | "UNION"
                | "DOMAIN"
        ),
        Tok::Sym(s) => s == "_",
        _ => false,
    }
}

fn sp(t: &Token) -> Span {
    Span {
        line: t.line,
        col: t.col,
        end_line: t.end_line,
        end_col: t.end_col,
    }
}

fn mk(kind: ExprKind, span: Span) -> Expr {
    Rc::new(ExprNode { kind, span })
}

// ------------------------------------------------------- operator stack

/// What SANY syntax-tree node an expression corresponds to (only the
/// distinctions the grammar's checks need).
#[derive(Clone, Debug, PartialEq)]
pub enum Shape {
    /// N_GeneralId; `Some(name)` if it has no `!` prefix (a possible label).
    GenId(Option<String>),
    /// N_OpApplication; `Some(name)` if it is a syntactically valid label
    /// `lab(x, y)`.
    OpAppl(Option<String>),
    Infix(&'static str),
    Prefix,
    Postfix,
    Times,
    Paren,
    Tuple,
    SetEnum,
    SubsetOf,
    SetOfAll,
    SetOfFcns,
    Rcd,
    SetOfRcds,
    Except,
    FcnConst,
    ActionExpr,
    FcnAppl,
    Junction,
    Other,
}

#[derive(Clone, Debug)]
enum SNode {
    E(Expr, Shape),
    /// An operator token (canonical Rust name).
    Op(String, Span),
    /// Function-application brackets `[a, b]` (the postfix FcnOp).
    Fcn(Vec<Expr>, Span),
    Void,
}

#[derive(Clone, Debug)]
struct OsElem {
    node: SNode,
    op: Option<Oper>,
}

enum Bracket {
    Fcn(Vec<Expr>, Span),
    Operand(Expr, Shape),
}

thread_local! {
    /// Parenthesized expressions: node address -> span including the parens.
    static OUTER_SPANS: std::cell::RefCell<std::collections::HashMap<usize, Span>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
}

fn set_outer_span(e: &Expr, s: Span) {
    OUTER_SPANS.with(|m| {
        m.borrow_mut().insert(Rc::as_ptr(e) as usize, s);
    });
}

/// The extent of `e` as an operand (includes surrounding parentheses).
fn outer_span(e: &Expr) -> Span {
    OUTER_SPANS.with(|m| {
        m.borrow()
            .get(&(Rc::as_ptr(e) as usize))
            .copied()
            .unwrap_or(e.span)
    })
}

pub struct Parser {
    toks: Vec<Token>,
    pos: usize,
    file: Rc<str>,
    /// Name of the outermost module (used in locations, like SANY's `mn`).
    mn: String,
    /// JunctionListContext: (bullet column, is conjunction).
    jl: Vec<(u32, bool)>,
    /// Token ranges of junction lists nested directly in the current items.
    jl_nested: Vec<Vec<(usize, usize)>>,
    os: Vec<Vec<OsElem>>,
    last_op: Option<Oper>,
    proof_depth: i32,
    proof_levels: Vec<i32>,
    expecting: String,
    deferred: Vec<ParseError>,
    /// SANY's message stack (`bpa`/`epa`): productions being parsed.
    frames: Vec<(&'static str, u32, u32)>,
    /// LET-level RECURSIVE declarations of the module being parsed.
    let_recursive: Vec<LetRecursive>,
}

const MAX_PROOF_DEPTH: i32 = 100;

impl Parser {
    pub fn new(toks: Vec<Token>, file: &str) -> Self {
        Parser {
            toks,
            pos: 0,
            file: Rc::from(file),
            mn: String::new(),
            jl: vec![],
            jl_nested: vec![],
            os: vec![],
            last_op: None,
            proof_depth: -1,
            proof_levels: vec![-1; MAX_PROOF_DEPTH as usize],
            expecting: String::new(),
            deferred: vec![],
            frames: vec![],
            let_recursive: vec![],
        }
    }

    // ------------------------------------------------------------ tokens

    fn tok(&self, n: usize) -> &Token {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)]
    }

    fn advance(&mut self) -> Token {
        let t = self.tok(0).clone();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }

    fn prev_span(&self) -> Span {
        if self.pos == 0 {
            return Span::default();
        }
        sp(&self.toks[self.pos - 1])
    }

    fn span_from(&self, start: Span) -> Span {
        start.join(self.prev_span())
    }

    fn loc(&self, s: Span) -> String {
        format!(
            "line {}, col {} to line {}, col {} of module {}",
            s.line,
            s.col,
            s.end_line,
            s.end_col.saturating_sub(1),
            self.mn
        )
    }

    fn err_at<T>(&self, s: Span, msg: impl Into<String>) -> PResult<T> {
        Err(ParseError {
            msg: msg.into(),
            line: s.line,
            col: s.col,
        })
    }

    /// A JavaCC-style "Encountered ..." error at the current token.
    fn unexpected<T>(&self) -> PResult<T> {
        let t = self.tok(0);
        let img = if matches!(t.tok, Tok::Eof) {
            "<EOF>".to_string()
        } else {
            t.image.clone()
        };
        let prev = if self.pos > 0 {
            self.toks[self.pos - 1].image.clone()
        } else {
            String::new()
        };
        let mut msg = String::new();
        if !self.expecting.is_empty() {
            msg.push_str(&format!("Was expecting \"{}\"\n", self.expecting));
        }
        msg.push_str(&format!(
            "Encountered \"{}\" at line {}, column {} and token \"{}\" ",
            img, t.line, t.col, prev
        ));
        Err(ParseError {
            msg,
            line: t.line,
            col: t.col,
        })
    }

    fn expect_sym(&mut self, s: &str) -> PResult<Token> {
        if is_sym(self.tok(0), s) {
            Ok(self.advance())
        } else {
            self.unexpected()
        }
    }

    fn expect_kw(&mut self, s: &str) -> PResult<Token> {
        if is_kw(self.tok(0), s) {
            Ok(self.advance())
        } else {
            self.unexpected()
        }
    }

    fn identifier(&mut self) -> PResult<(String, Span)> {
        match &self.tok(0).tok {
            Tok::Ident(s) => {
                let s = s.clone();
                let t = self.advance();
                Ok((s, sp(&t)))
            }
            _ => self.unexpected(),
        }
    }

    /// Identifier, also accepting a reserved word for which SANY converts
    /// the token kind with `isFieldNameToken` (`t.kind = IDENTIFIER`).
    fn field_identifier(&mut self) -> PResult<(String, Span)> {
        if is_field_name_kw(self.tok(0)) {
            let t = self.advance();
            return Ok((t.image.clone(), sp(&t)));
        }
        self.identifier()
    }

    fn above(&self, col: u32) -> bool {
        match self.jl.last() {
            None => true,
            Some(&(c, _)) => c < col,
        }
    }

    fn bpa(&mut self) {
        self.expecting.clear();
    }

    fn enter(&mut self, name: &'static str) {
        let t = self.tok(0);
        let (l, c) = (t.line, t.col);
        self.frames.push((name, l, c));
        self.expecting.clear();
    }

    fn leave(&mut self) {
        self.frames.pop();
        self.expecting.clear();
    }

    /// SANY's "Residual stack trace" (innermost first, at most 5 frames).
    fn residual(&self) -> String {
        let mut s = String::new();
        for (n, l, c) in self.frames.iter().rev().take(5) {
            s.push_str(&format!("{} starting at line {}, column {}.\n", n, l, c));
        }
        s
    }

    // -------------------------------------------------------- belchDEF

    /// Port of `TLAplusParser.belchDEF`: find the next `==` and insert a
    /// DEFBREAK token before the left-hand side of that definition.
    fn belch_def(&mut self) {
        let n = self.toks.len();
        // `lo` is the index of the earliest token of the scanned chain (the
        // token consumed last); tokens before it are not visible.
        let lo: isize = self.pos as isize - 1;
        let kind_stop_next = |t: &Token| {
            matches!(t.tok, Tok::Eof | Tok::End)
                || is_kw(t, "THEOREM")
                || is_kw(t, "PROPOSITION")
                || is_kw(t, "ASSUMPTION")
        };
        let mut c = self.pos;
        loop {
            if c >= n {
                return;
            }
            let next = &self.toks[(c + 1).min(n - 1)];
            let cur = &self.toks[c];
            if c + 1 >= n
                || kind_stop_next(next)
                || is_kw(cur, "THEOREM")
                || is_kw(cur, "PROPOSITION")
            {
                return;
            }
            if is_sym(cur, "==") {
                break;
            }
            c += 1;
        }
        let prev = |i: isize| -> Option<isize> {
            if i > lo && i > 0 {
                Some(i - 1)
            } else {
                None
            }
        };
        let mut t: isize = c as isize - 1;
        if t < lo || t < 0 {
            return;
        }
        let tk = |i: isize| &self.toks[i as usize];
        if is_sym(tk(t), ")") || is_sym(tk(t), "]") {
            let mut depth = 1;
            let mut found_start = false;
            while let Some(p) = prev(t) {
                t = p;
                let open = is_sym(tk(t), "(") || is_sym(tk(t), "[");
                if open && depth == 1 {
                    found_start = true;
                    break;
                }
                if open && depth > 1 {
                    depth -= 1;
                }
                if is_sym(tk(t), ")") || is_sym(tk(t), "]") {
                    depth += 1;
                }
            }
            let _ = found_start;
            match prev(t) {
                None => return,
                Some(p) => {
                    if is_ident(tk(p)) {
                        t = p;
                    }
                }
            }
        } else if is_ident(tk(t)) {
            let identifier = t;
            if let Some(p) = prev(t) {
                let pt = tk(p);
                let pp_ident = prev(p).map(|pp| is_ident(tk(pp))).unwrap_or(false);
                if is_any_op_tok(pt) && !is_postfix_tok(pt) && (!is_infix_tok(pt) || pp_ident) {
                    t = p;
                    if prev(t).map(|q| is_sym(tk(q), "<-")).unwrap_or(false) {
                        t = identifier;
                    } else if is_infix_tok(tk(t)) {
                        match prev(t) {
                            Some(q) => t = q,
                            None => return,
                        }
                    }
                }
            }
        } else if is_any_op_tok(tk(t)) {
            match prev(t) {
                Some(p) => t = p,
                None => return,
            }
        }
        let ti = t as usize;
        if ti < self.pos {
            return;
        }
        if ti > 0 && matches!(self.toks[ti - 1].tok, Tok::DefBreak) {
            return;
        }
        let base = &self.toks[ti];
        let db = Token {
            tok: Tok::DefBreak,
            line: base.line,
            col: base.col,
            end_line: base.end_line,
            end_col: base.end_col,
            image: "Beginning of definition".into(),
        };
        self.toks.insert(ti, db);
    }

    // ---------------------------------------------------------- modules

    pub fn parse_compilation_unit(&mut self) -> PResult<Module> {
        self.belch_def();
        let m = self.module()?;
        if let Some(e) = self.deferred.first() {
            return Err(e.clone());
        }
        Ok(m)
    }

    fn module(&mut self) -> PResult<Module> {
        self.enter("Module definition");
        let r = self.module_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn module_inner(&mut self) -> PResult<Module> {
        self.bpa();
        self.expecting = "---- MODULE".into();
        let start = sp(self.tok(0));
        self.enter("Begin module");
        if !matches!(self.tok(0).tok, Tok::BeginModule) {
            self.expecting = "---- MODULE (beginning of module)".into();
            return self.unexpected();
        }
        self.advance();
        let outer_let_rec = std::mem::take(&mut self.let_recursive);
        self.expecting = "Identifier".into();
        let (name, _) = self.field_identifier()?;
        if self.mn.is_empty() {
            self.mn = name.clone();
        }
        self.expecting = "----".into();
        if !matches!(self.tok(0).tok, Tok::Sep) {
            return self.unexpected();
        }
        self.advance();
        self.leave();
        self.expecting = "EXTENDS clause or module body".into();
        let mut extends = Vec::new();
        if is_kw(self.tok(0), "EXTENDS") {
            self.advance();
            self.expecting = "Identifier".into();
            extends.push(self.field_identifier()?.0);
            self.expecting = "comma or module body".into();
            while is_sym(self.tok(0), ",") {
                self.advance();
                self.expecting = "Identifier".into();
                extends.push(self.field_identifier()?.0);
                self.expecting = "comma or module body".into();
            }
        }
        self.expecting = "Module body".into();
        let units = self.body()?;
        self.expecting = "==== or more Module body".into();
        if !matches!(self.tok(0).tok, Tok::End) {
            return self.unexpected();
        }
        self.advance();
        self.expecting.clear();
        let let_recursive = std::mem::replace(&mut self.let_recursive, outer_let_rec);
        Ok(Module {
            name,
            extends,
            units,
            span: self.span_from(start),
            file: self.file.clone(),
            let_recursive,
        })
    }

    fn body(&mut self) -> PResult<Vec<Unit>> {
        self.enter("Module body");
        let r = self.body_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn body_inner(&mut self) -> PResult<Vec<Unit>> {
        self.bpa();
        let mut units = Vec::new();
        loop {
            self.expecting = "LOCAL, INSTANCE, PROOF, ASSUMPTION, THEOREM, RECURSIVE, declaration, or definition".into();
            let t0 = self.tok(0).clone();
            let t1 = self.tok(1).clone();
            let u = match &t0.tok {
                Tok::Sep => {
                    self.advance();
                    Unit::Separator
                }
                Tok::Kw("VARIABLE") => self.variable_declaration()?,
                Tok::Kw("CONSTANT") => self.param_declaration()?,
                Tok::DefBreak => Unit::Def(Rc::new(self.operator_or_function_definition()?)),
                Tok::Kw("LOCAL") if matches!(t1.tok, Tok::DefBreak) => {
                    Unit::Def(Rc::new(self.operator_or_function_definition()?))
                }
                Tok::Kw("RECURSIVE") => Unit::Recursive(self.recursive()?),
                Tok::Kw("INSTANCE") => Unit::Instance(self.instance()?),
                Tok::Kw("LOCAL") if is_kw(&t1, "INSTANCE") => Unit::Instance(self.instance()?),
                Tok::Kw("ASSUME") | Tok::Kw("ASSUMPTION") => self.assumption()?,
                Tok::Kw("THEOREM") | Tok::Kw("PROPOSITION") => {
                    Unit::TheoremFull(Rc::new(self.theorem()?))
                }
                Tok::BeginModule => {
                    let m = self.module()?;
                    self.belch_def();
                    Unit::Module(Rc::new(m))
                }
                Tok::Kw("USE") if !is_kw(&t1, "ONLY") => {
                    Unit::UseOrHide(Rc::new(self.use_or_hide_or_by()?))
                }
                Tok::Kw("HIDE") => Unit::UseOrHide(Rc::new(self.use_or_hide_or_by()?)),
                _ => break,
            };
            units.push(u);
        }
        Ok(units)
    }

    fn variable_declaration(&mut self) -> PResult<Unit> {
        self.enter("variable declaration");
        let r = self.variable_declaration_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn variable_declaration_inner(&mut self) -> PResult<Unit> {
        self.bpa();
        self.advance();
        let mut vs = Vec::new();
        loop {
            self.expecting = "Identifier".into();
            let (n, s) = self.identifier()?;
            vs.push((n, s));
            self.expecting = "comma or module body".into();
            if is_sym(self.tok(0), ",") {
                self.advance();
            } else {
                break;
            }
        }
        Ok(Unit::Variables(vs))
    }

    fn param_declaration(&mut self) -> PResult<Unit> {
        self.enter("Parameter declaration");
        let r = self.param_declaration_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn param_declaration_inner(&mut self) -> PResult<Unit> {
        self.bpa();
        self.advance();
        let mut cs = Vec::new();
        loop {
            self.expecting = "Identifier, operator or _".into();
            cs.push(self.constant_declaration_item()?);
            self.expecting = ",".into();
            if is_sym(self.tok(0), ",") {
                self.advance();
            } else {
                break;
            }
        }
        Ok(Unit::Constants(cs))
    }

    fn recursive(&mut self) -> PResult<Vec<OpDecl>> {
        self.bpa();
        self.expect_kw("RECURSIVE")?;
        let mut cs = Vec::new();
        loop {
            self.expecting = "Identifier, operator or _".into();
            cs.push(self.constant_declaration_item()?);
            if is_sym(self.tok(0), ",") {
                self.advance();
            } else {
                break;
            }
        }
        Ok(cs)
    }

    /// The canonical name of an operator token.
    fn op_name(t: &Token) -> String {
        match &t.tok {
            Tok::Sym(s) => s.clone(),
            Tok::Kw(k) => k.to_string(),
            _ => t.image.clone(),
        }
    }

    /// ConstantDeclarationItems: `c`, `F(_, _)`, `-. _`, `_ + _`, `_ ^+`.
    fn constant_declaration_item(&mut self) -> PResult<OpDecl> {
        self.bpa();
        let t = self.tok(0).clone();
        if is_ident(&t) {
            let (name, s) = self.identifier()?;
            let mut arity = 0;
            if is_sym(self.tok(0), "(") && is_sym(self.tok(1), "_") {
                self.advance();
                loop {
                    self.expect_sym("_")?;
                    arity += 1;
                    if is_sym(self.tok(0), ",") {
                        self.advance();
                    } else {
                        break;
                    }
                }
                self.expect_sym(")")?;
            }
            return Ok(OpDecl {
                name,
                arity,
                span: self.span_from(s),
            });
        }
        self.some_fix_decl()
    }

    /// SomeFixDecl: `-. _`, `~ _`, `_ + _`, `_ ^+`.
    fn some_fix_decl(&mut self) -> PResult<OpDecl> {
        let t = self.tok(0).clone();
        let start = sp(&t);
        if is_ne_prefix_tok(&t) {
            self.advance();
            let name = Self::op_name(&t);
            self.expecting = "_".into();
            self.expect_sym("_")?;
            return Ok(OpDecl {
                name,
                arity: 1,
                span: self.span_from(start),
            });
        }
        if is_sym(&t, "_") {
            self.advance();
            self.expecting = "infix or postfix operator".into();
            let o = self.tok(0).clone();
            if is_infix_tok(&o) {
                self.advance();
                self.expecting = "_".into();
                self.expect_sym("_")?;
                return Ok(OpDecl {
                    name: Self::op_name(&o),
                    arity: 2,
                    span: self.span_from(start),
                });
            }
            if is_postfix_tok(&o) {
                self.advance();
                return Ok(OpDecl {
                    name: Self::op_name(&o),
                    arity: 1,
                    span: self.span_from(start),
                });
            }
            return self.unexpected();
        }
        self.unexpected()
    }

    /// IdentDecl: `x` or `F(_, _)`.
    fn ident_decl(&mut self) -> PResult<OpDecl> {
        let (name, s) = self.identifier()?;
        let mut arity = 0;
        if is_sym(self.tok(0), "(") {
            self.advance();
            loop {
                self.expecting = "_".into();
                self.expect_sym("_")?;
                arity += 1;
                self.expecting = "COMMA or )".into();
                if is_sym(self.tok(0), ",") {
                    self.advance();
                } else {
                    break;
                }
            }
            self.expect_sym(")")?;
        }
        Ok(OpDecl {
            name,
            arity,
            span: self.span_from(s),
        })
    }

    fn decl_to_param(d: OpDecl) -> Param {
        if d.arity == 0 {
            Param::Ident(d.name)
        } else {
            Param::Op(d.name, d.arity)
        }
    }

    pub fn operator_or_function_definition(&mut self) -> PResult<OpDef> {
        self.enter("Definition");
        let r = self.operator_or_function_definition_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn operator_or_function_definition_inner(&mut self) -> PResult<OpDef> {
        self.bpa();
        self.expecting = "LOCAL, Identifier or Operator Symbol".into();
        let start = sp(self.tok(0));
        let mut local = false;
        if is_kw(self.tok(0), "LOCAL") {
            self.advance();
            local = true;
        }
        if !matches!(self.tok(0).tok, Tok::DefBreak) {
            return self.unexpected();
        }
        self.advance();
        let start = if local { start } else { sp(self.tok(0)) };
        let t0 = self.tok(0).clone();
        let t1 = self.tok(1).clone();
        let def = if is_ident(&t0) && is_sym(&t1, "[") {
            // f[x \in S] == e
            let (name, _) = self.identifier()?;
            self.advance();
            self.expecting = "Identifier".into();
            let mut bounds = vec![self.quant_bound()?];
            self.expecting = "COMMA or ]".into();
            while is_sym(self.tok(0), ",") {
                self.advance();
                bounds.push(self.quant_bound()?);
            }
            self.expect_sym("]")?;
            self.expecting = "==".into();
            self.expect_sym("==")?;
            self.belch_def();
            self.expecting = "Expression".into();
            let (body, _) = self.expression()?;
            OpDef {
                name,
                local,
                kind: DefKind::Fun { bounds, body },
                span: self.span_from(start),
            }
        } else if is_ident(&t0) && is_postfix_tok(&t1) {
            let (a, _) = self.identifier()?;
            let o = self.advance();
            self.expecting = "==".into();
            self.expect_sym("==")?;
            self.belch_def();
            self.expecting = "Expression".into();
            let (body, _) = self.expression()?;
            OpDef {
                name: Self::op_name(&o),
                local,
                kind: DefKind::Op {
                    params: vec![Param::Ident(a)],
                    body,
                },
                span: self.span_from(start),
            }
        } else if is_ident(&t0) && is_infix_tok(&t1) {
            let (a, _) = self.identifier()?;
            let o = self.advance();
            let (b, _) = self.identifier()?;
            self.expecting = "==".into();
            self.expect_sym("==")?;
            self.belch_def();
            self.expecting = "Expression".into();
            let (body, _) = self.expression()?;
            OpDef {
                name: Self::op_name(&o),
                local,
                kind: DefKind::Op {
                    params: vec![Param::Ident(a), Param::Ident(b)],
                    body,
                },
                span: self.span_from(start),
            }
        } else if is_ident(&t0) && (is_sym(&t1, "(") || is_sym(&t1, "==")) {
            let (name, _) = self.identifier()?;
            let mut params = vec![];
            self.expecting = "( or ==".into();
            if is_sym(self.tok(0), "(") {
                self.advance();
                loop {
                    self.expecting = "Identifier Declaration, prefix op, _ or )".into();
                    let d = if is_ident(self.tok(0)) {
                        self.ident_decl()?
                    } else {
                        self.some_fix_decl()?
                    };
                    params.push(Self::decl_to_param(d));
                    self.expecting = "COMMA or )".into();
                    if is_sym(self.tok(0), ",") {
                        self.advance();
                    } else {
                        break;
                    }
                }
                self.expect_sym(")")?;
            }
            self.expecting = "==".into();
            self.expect_sym("==")?;
            self.belch_def();
            self.expecting = "Expression or Instance".into();
            if is_kw(self.tok(0), "INSTANCE") {
                let inst = self.instantiation(false)?;
                OpDef {
                    name,
                    local,
                    kind: DefKind::Inst { params, inst },
                    span: self.span_from(start),
                }
            } else {
                let (body, _) = self.expression()?;
                OpDef {
                    name,
                    local,
                    kind: DefKind::Op { params, body },
                    span: self.span_from(start),
                }
            }
        } else {
            // PrefixLHS: NEPrefixOpToken Identifier
            if !is_ne_prefix_tok(&t0) {
                return self.unexpected();
            }
            let o = self.advance();
            self.expecting = "Identifier".into();
            let (a, _) = self.identifier()?;
            self.expecting = "==".into();
            self.expect_sym("==")?;
            self.belch_def();
            self.expecting = "Expression".into();
            let (body, _) = self.expression()?;
            OpDef {
                name: Self::op_name(&o),
                local,
                kind: DefKind::Op {
                    params: vec![Param::Ident(a)],
                    body,
                },
                span: self.span_from(start),
            }
        };
        Ok(def)
    }

    fn instance(&mut self) -> PResult<Instance> {
        self.bpa();
        let local = if is_kw(self.tok(0), "LOCAL") {
            self.advance();
            true
        } else {
            false
        };
        self.instantiation(local)
    }

    fn instantiation(&mut self, local: bool) -> PResult<Instance> {
        self.enter("NonLocalInstance");
        let r = self.instantiation_inner(local);
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn instantiation_inner(&mut self, local: bool) -> PResult<Instance> {
        self.bpa();
        let t = self.expect_kw("INSTANCE")?;
        self.expecting = "Module identifier".into();
        let (module, _) = self.field_identifier()?;
        self.expecting = "WITH or another definition.".into();
        let mut subst = Vec::new();
        if is_kw(self.tok(0), "WITH") {
            self.advance();
            self.expecting.clear();
            subst.push(self.substitution()?);
            // LOOKAHEAD(3): `, X <-`
            while is_sym(self.tok(0), ",") && is_sym(self.tok(2), "<-") {
                self.advance();
                subst.push(self.substitution()?);
            }
        }
        Ok(Instance {
            module,
            subst,
            local,
            span: sp(&t).join(self.prev_span()),
        })
    }

    fn substitution(&mut self) -> PResult<(String, Expr)> {
        self.enter("Substitution");
        let r = self.substitution_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn substitution_inner(&mut self) -> PResult<(String, Expr)> {
        self.bpa();
        let t = self.tok(0).clone();
        let name = if is_ident(&t) {
            self.identifier()?.0
        } else if is_ne_prefix_tok(&t) || is_infix_tok(&t) || is_postfix_tok(&t) {
            self.advance();
            Self::op_name(&t)
        } else {
            return self.unexpected();
        };
        self.expecting = "<-".into();
        self.expect_sym("<-")?;
        self.expecting = "Expression or Op. Symbol".into();
        let (e, _) = self.op_or_expr()?;
        Ok((name, e))
    }

    fn assumption(&mut self) -> PResult<Unit> {
        self.enter("Assumption");
        let r = self.assumption_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn assumption_inner(&mut self) -> PResult<Unit> {
        self.bpa();
        // AssumeNode.isAxiom: the keyword as written is AXIOM.
        let axiom = self.tok(0).image == "AXIOM";
        self.advance();
        let mut name = None;
        // LOOKAHEAD(2) [DEFBREAK] Identifier ==
        let named = match &self.tok(0).tok {
            Tok::DefBreak => is_ident(self.tok(1)),
            Tok::Ident(_) => is_sym(self.tok(1), "=="),
            _ => false,
        };
        if named {
            if matches!(self.tok(0).tok, Tok::DefBreak) {
                self.advance();
            }
            name = Some(self.identifier()?.0);
            self.expecting = "==".into();
            self.expect_sym("==")?;
        }
        self.belch_def();
        self.expecting = "Expression".into();
        let (e, _) = self.expression()?;
        Ok(Unit::Assume(name, e, axiom))
    }

    // ----------------------------------------------------------- proofs

    fn theorem(&mut self) -> PResult<Theorem> {
        self.enter("Theorem");
        let r = self.theorem_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn theorem_inner(&mut self) -> PResult<Theorem> {
        self.bpa();
        let kw = self.advance();
        let start = sp(&kw);
        let mut name = None;
        if is_ident(self.tok(0)) && is_sym(self.tok(1), "==") {
            name = Some(self.identifier()?.0);
            self.advance();
        }
        self.belch_def();
        let stmt = if is_kw(self.tok(0), "ASSUME") || is_kw(self.tok(0), "[]ASSUME") {
            Statement::AssumeProve(Rc::new(self.assume_prove()?))
        } else {
            Statement::Expr(self.expression()?.0)
        };
        let proof = if self.begins_proof(0) {
            Some(self.proof()?)
        } else {
            None
        };
        Ok(Theorem {
            keyword: kw.image.clone(),
            name,
            stmt,
            proof,
            span: self.span_from(start),
        })
    }

    fn is_assume_tok(t: &Token) -> bool {
        is_kw(t, "ASSUME") || is_kw(t, "[]ASSUME")
    }

    fn assume_prove(&mut self) -> PResult<AssumeProve> {
        self.enter("Assume-Prove");
        let r = self.assume_prove_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn assume_prove_inner(&mut self) -> PResult<AssumeProve> {
        self.bpa();
        let start = sp(self.tok(0));
        if is_ident(self.tok(0)) {
            let (lab, _) = self.identifier()?;
            self.expect_sym("::")?;
            let mut ap = self.assume_prove()?;
            if ap.label.is_none() {
                ap.label = Some(lab);
            }
            ap.span = self.span_from(start);
            return Ok(ap);
        }
        let boxed = is_kw(self.tok(0), "[]ASSUME");
        if !Self::is_assume_tok(self.tok(0)) {
            return self.unexpected();
        }
        self.advance();
        let mut assumptions = vec![];
        loop {
            self.expecting = "Expression, Declaration, or AssumeProve".into();
            let a = if Self::is_assume_tok(self.tok(0))
                || (is_sym(self.tok(1), "::") && Self::is_assume_tok(self.tok(2)))
            {
                Assumption::AssumeProve(Rc::new(self.assume_prove()?))
            } else if matches!(
                self.tok(0).tok,
                Tok::Kw("NEW" | "CONSTANT" | "VARIABLE" | "STATE" | "ACTION" | "TEMPORAL")
            ) {
                Assumption::New(self.new_symb()?)
            } else {
                Assumption::Expr(self.expression()?.0)
            };
            assumptions.push(a);
            self.expecting = "PROVE or `,'".into();
            if is_sym(self.tok(0), ",") {
                self.advance();
            } else {
                break;
            }
        }
        if !(is_kw(self.tok(0), "PROVE") || is_kw(self.tok(0), "[]PROVE")) {
            return self.unexpected();
        }
        self.advance();
        self.expecting = "Expression".into();
        let (prove, _) = self.expression()?;
        Ok(AssumeProve {
            label: None,
            boxed,
            assumptions,
            prove,
            span: self.span_from(start),
        })
    }

    fn new_symb(&mut self) -> PResult<NewSymb> {
        self.bpa();
        self.expecting = "NEW, CONSTANT, VARIABLE, STATE, ACTION, or TEMPORAL".into();
        let start = sp(self.tok(0));
        let new = is_kw(self.tok(0), "NEW");
        let k = if new {
            self.tok(1).clone()
        } else {
            self.tok(0).clone()
        };
        if is_kw(&k, "VARIABLE") {
            if new {
                self.advance();
            }
            self.advance();
            self.expecting = "Identifier".into();
            let (n, s) = self.identifier()?;
            return Ok(NewSymb {
                new,
                kind: NewKind::Variable,
                decl: OpDecl {
                    name: n,
                    arity: 0,
                    span: s,
                },
                set: None,
                span: self.span_from(start),
            });
        }
        if matches!(k.tok, Tok::Kw("STATE" | "ACTION" | "TEMPORAL")) {
            if new {
                self.advance();
            }
            self.advance();
            let kind = match k.tok {
                Tok::Kw("STATE") => NewKind::State,
                Tok::Kw("ACTION") => NewKind::Action,
                _ => NewKind::Temporal,
            };
            self.expecting = "Declaration".into();
            let decl = if is_ident(self.tok(0)) {
                self.ident_decl()?
            } else {
                self.some_fix_decl()?
            };
            return Ok(NewSymb {
                new,
                kind,
                decl,
                set: None,
                span: self.span_from(start),
            });
        }
        // NEW [CONSTANT] | CONSTANT
        if new {
            self.advance();
            if is_kw(self.tok(0), "CONSTANT") {
                self.advance();
            }
        } else {
            self.expect_kw("CONSTANT")?;
        }
        self.expecting = "Constant declaration".into();
        let mut set = None;
        let decl = if is_ident(self.tok(0)) {
            let d = self.ident_decl()?;
            if is_sym(self.tok(0), "\\in") {
                if d.arity > 0 {
                    return self.err_at(
                        d.span,
                        format!(
                            "declared symbol with arguments before \\in at {}",
                            self.loc(d.span)
                        ),
                    );
                }
                self.advance();
                self.expecting = "Expression".into();
                set = Some(self.expression()?.0);
            }
            d
        } else {
            self.some_fix_decl()?
        };
        Ok(NewSymb {
            new,
            kind: NewKind::Constant,
            decl,
            set,
            span: self.span_from(start),
        })
    }

    fn level_of_step(img: &str) -> i32 {
        let b = img.as_bytes();
        if b.len() > 1 && b[1] == b'*' {
            return -1;
        }
        if b.len() > 1 && b[1] == b'+' {
            return -2;
        }
        let end = img.find('>').unwrap_or(img.len());
        img[1..end]
            .parse::<i64>()
            .map(|v| v.min(i32::MAX as i64) as i32)
            .unwrap_or(i32::MAX)
    }

    fn proof_level(&self) -> i32 {
        if self.proof_depth < 0 {
            return self.proof_depth;
        }
        self.proof_levels[self.proof_depth as usize]
    }

    fn corrected_step_num(&self, img: &str) -> String {
        let b = img.as_bytes();
        if b.len() > 1 && (b[1] == b'*' || b[1] == b'+') {
            let mut level = self.proof_level();
            if level < 0 && self.proof_depth > 0 {
                level = self.proof_levels[(self.proof_depth - 1) as usize];
            }
            format!("<{}{}", level, &img[2..])
        } else {
            let gt = img.find('>').unwrap_or(0);
            format!("<{}{}", Self::level_of_step(img), &img[gt..])
        }
    }

    fn push_proof_level(&mut self) -> PResult<()> {
        self.proof_depth += 1;
        if self.proof_depth >= MAX_PROOF_DEPTH {
            return self.err_at(
                self.prev_span(),
                format!("Proofs nested more than {}deep.", MAX_PROOF_DEPTH),
            );
        }
        self.proof_levels[self.proof_depth as usize] = -1;
        Ok(())
    }

    fn pop_proof_level(&mut self) -> PResult<()> {
        if self.proof_depth < 0 {
            return self.err_at(self.prev_span(), "Parser bug: an extra QED step found.");
        }
        self.proof_depth -= 1;
        Ok(())
    }

    fn begins_proof(&self, n: usize) -> bool {
        let t = self.tok(n);
        let im = t.image.as_bytes();
        if im.len() < 2 {
            return false;
        }
        if im[1] == b'*' {
            return self.proof_depth < 0;
        }
        if im[1] == b'+' {
            return true;
        }
        match &t.tok {
            Tok::Step(
                StepTok::Numbered | StepTok::Bare | StepTok::Unnumbered | StepTok::Dot,
                img,
            ) => {
                if self.proof_depth < 0 {
                    return true;
                }
                let lvl = Self::level_of_step(img);
                let cur = self.proof_levels[self.proof_depth as usize];
                cur >= 0 && lvl > cur
            }
            Tok::Kw("BY" | "PROOF" | "OBVIOUS" | "OMITTED") => true,
            _ => false,
        }
    }

    fn correct_level(&mut self, img: &str) -> bool {
        let tok_level = Self::level_of_step(img);
        let last_level = if self.proof_depth > 0 {
            self.proof_levels[(self.proof_depth - 1) as usize]
        } else {
            -1
        };
        let d = self.proof_depth as usize;
        match tok_level {
            -1 => {
                if self.proof_levels[d] < 0 {
                    self.proof_levels[d] = last_level + 1;
                }
                true
            }
            -2 => {
                if self.proof_levels[d] < 0 {
                    self.proof_levels[d] = last_level + 1;
                    true
                } else {
                    false
                }
            }
            _ => {
                if self.proof_levels[d] < 0 {
                    self.proof_levels[d] = tok_level;
                    tok_level > last_level
                } else {
                    self.proof_levels[d] == tok_level
                }
            }
        }
    }

    pub fn proof(&mut self) -> PResult<Proof> {
        self.enter("Proof");
        let r = self.proof_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn proof_inner(&mut self) -> PResult<Proof> {
        self.push_proof_level()?;
        self.bpa();
        let start = sp(self.tok(0));
        let kind = if is_kw(self.tok(0), "BY") || is_kw(self.tok(1), "BY") {
            ProofKind::By(Rc::new(self.use_or_hide_or_by()?))
        } else if (is_kw(self.tok(0), "PROOF")
            && matches!(self.tok(1).tok, Tok::Kw("OBVIOUS" | "OMITTED")))
            || matches!(self.tok(0).tok, Tok::Kw("OBVIOUS" | "OMITTED"))
        {
            if is_kw(self.tok(0), "PROOF") {
                self.advance();
            }
            let t = self.advance();
            if is_kw(&t, "OBVIOUS") {
                ProofKind::Obvious
            } else {
                ProofKind::Omitted
            }
        } else {
            if is_kw(self.tok(0), "PROOF") && matches!(self.tok(1).tok, Tok::Step(..)) {
                self.advance();
            }
            let mut steps = vec![];
            while !is_kw(self.tok(1), "QED") {
                steps.push(self.step()?);
                self.expecting = "a proof step".into();
            }
            steps.push(self.qed_step()?);
            ProofKind::Steps {
                level: self.proof_level(),
                steps,
            }
        };
        self.pop_proof_level()?;
        Ok(Proof {
            kind,
            span: self.span_from(start),
        })
    }

    fn step_start(&mut self, what: &str) -> PResult<(String, Span)> {
        self.expecting = "Step number".into();
        let t = self.tok(0).clone();
        let (kind, img) = match &t.tok {
            Tok::Step(k, img) => (*k, img.clone()),
            _ => return self.unexpected(),
        };
        self.advance();
        let s = sp(&t);
        if !self.correct_level(&img) {
            return self.err_at(
                s,
                format!("{}: {} number has bad level.", self.loc(s), what),
            );
        }
        let name = if matches!(kind, StepTok::Implicit | StepTok::Numbered | StepTok::Dot) {
            self.corrected_step_num(&img)
        } else {
            img
        };
        Ok((name, s))
    }

    fn qed_step(&mut self) -> PResult<ProofStep> {
        self.enter("QED step");
        let r = self.qed_step_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn qed_step_inner(&mut self) -> PResult<ProofStep> {
        self.bpa();
        let (name, start) = self.step_start("QED step's")?;
        self.expecting = "QED".into();
        self.expect_kw("QED")?;
        let proof = if self.begins_proof(0) {
            Some(self.proof()?)
        } else {
            None
        };
        Ok(ProofStep {
            name,
            kind: StepKind::Qed,
            proof,
            span: self.span_from(start),
        })
    }

    fn step(&mut self) -> PResult<ProofStep> {
        self.enter("Step");
        let r = self.step_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn step_inner(&mut self) -> PResult<ProofStep> {
        self.bpa();
        let (name, start) = self.step_start("step's")?;
        self.expecting = "proof step".into();
        let mut may_have_proof = false;
        let t0 = self.tok(0).clone();
        let kind = if is_kw(&t0, "USE") || is_kw(&t0, "HIDE") {
            StepKind::UseOrHide(Rc::new(self.use_or_hide_or_by()?))
        } else if is_kw(&t0, "INSTANCE") {
            StepKind::Instance(self.instantiation(false)?)
        } else if matches!(t0.tok, Tok::DefBreak) || is_kw(&t0, "DEFINE") {
            if is_kw(&t0, "DEFINE") {
                self.advance();
            }
            let mut defs = vec![];
            loop {
                let ok = matches!(self.tok(0).tok, Tok::DefBreak)
                    || (is_kw(self.tok(0), "LOCAL") && matches!(self.tok(1).tok, Tok::DefBreak));
                if !ok {
                    if defs.is_empty() {
                        return self.unexpected();
                    }
                    break;
                }
                defs.push(Rc::new(self.operator_or_function_definition()?));
            }
            StepKind::Define(defs)
        } else if is_kw(&t0, "HAVE") {
            self.advance();
            self.expecting = "expression".into();
            StepKind::Have(self.expression()?.0)
        } else if is_kw(&t0, "TAKE") {
            self.advance();
            self.expecting = "identifier".into();
            let bounded = is_sym(self.tok(0), "<<") || self.ident_list_then(|t| is_sym(t, "\\in"));
            let mut bs = vec![];
            if bounded {
                bs.push(self.quant_bound()?);
                while is_sym(self.tok(0), ",") {
                    self.advance();
                    bs.push(self.quant_bound()?);
                }
            } else {
                loop {
                    let (n, _) = self.identifier()?;
                    bs.push(Bound {
                        pat: BoundPat::Names(vec![n]),
                        set: None,
                    });
                    if is_sym(self.tok(0), ",") {
                        self.advance();
                    } else {
                        break;
                    }
                }
            }
            StepKind::Take(bs)
        } else if is_kw(&t0, "WITNESS") {
            self.advance();
            self.expecting = "expression".into();
            let mut es = vec![self.expression()?.0];
            while is_sym(self.tok(0), ",") {
                self.advance();
                es.push(self.expression()?.0);
            }
            StepKind::Witness(es)
        } else if is_kw(&t0, "PICK") {
            self.advance();
            may_have_proof = true;
            self.expecting = "identifier".into();
            let mut bs = vec![];
            if self.ident_list_then(|t| is_sym(t, ":")) {
                loop {
                    let (n, _) = self.identifier()?;
                    bs.push(Bound {
                        pat: BoundPat::Names(vec![n]),
                        set: None,
                    });
                    if is_sym(self.tok(0), ",") {
                        self.advance();
                    } else {
                        break;
                    }
                }
            } else {
                bs.push(self.quant_bound()?);
                while is_sym(self.tok(0), ",") {
                    self.advance();
                    bs.push(self.quant_bound()?);
                }
            }
            self.expecting = "comma or colon".into();
            self.expect_sym(":")?;
            self.expecting = "expression".into();
            let (e, _) = self.expression()?;
            StepKind::Pick(bs, e)
        } else if is_kw(&t0, "CASE") {
            self.advance();
            may_have_proof = true;
            self.expecting = "expression".into();
            StepKind::Case(self.expression()?.0)
        } else {
            may_have_proof = true;
            let suffices = if is_kw(&t0, "SUFFICES") {
                self.advance();
                true
            } else {
                false
            };
            let stmt = if Self::is_assume_tok(self.tok(0)) {
                Statement::AssumeProve(Rc::new(self.assume_prove()?))
            } else {
                Statement::Expr(self.expression()?.0)
            };
            StepKind::Assert { suffices, stmt }
        };
        let mut proof = None;
        if self.begins_proof(0) {
            if !may_have_proof {
                let s = self.prev_span();
                return self.err_at(
                    s,
                    format!("{}: proof of step that does not take a proof.", self.loc(s)),
                );
            }
            proof = Some(self.proof()?);
        }
        Ok(ProofStep {
            name,
            kind,
            proof,
            span: self.span_from(start),
        })
    }

    /// LOOKAHEAD `<IDENTIFIER> (<COMMA> <IDENTIFIER>)* X`.
    fn ident_list_then(&self, f: impl Fn(&Token) -> bool) -> bool {
        let mut i = 0;
        if !is_ident(self.tok(i)) {
            return false;
        }
        i += 1;
        while is_sym(self.tok(i), ",") {
            if !is_ident(self.tok(i + 1)) {
                return false;
            }
            i += 2;
        }
        f(self.tok(i))
    }

    fn use_or_hide_or_by(&mut self) -> PResult<UseOrHide> {
        self.enter("UseOrHideOrBy");
        let r = self.use_or_hide_or_by_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn use_or_hide_or_by_inner(&mut self) -> PResult<UseOrHide> {
        self.bpa();
        let start = sp(self.tok(0));
        let mut only = false;
        let kind = if is_kw(self.tok(0), "PROOF") || is_kw(self.tok(0), "BY") {
            if is_kw(self.tok(0), "PROOF") {
                self.advance();
            }
            self.expect_kw("BY")?;
            if is_kw(self.tok(0), "ONLY") {
                self.advance();
                only = true;
            }
            UseKind::By
        } else if is_kw(self.tok(0), "USE") {
            self.advance();
            if is_kw(self.tok(0), "ONLY") {
                self.advance();
                only = true;
            }
            UseKind::Use
        } else {
            self.expect_kw("HIDE")?;
            UseKind::Hide
        };
        self.expecting = "an expression, `MODULE' or `DEF'".into();
        let mut facts = vec![];
        if is_kw(self.tok(0), "MODULE") || self.can_start_expression(self.tok(0)) {
            facts.push(self.fact()?);
            while is_sym(self.tok(0), ",") {
                self.advance();
                self.expecting = "MODULE or expression".into();
                facts.push(self.fact()?);
            }
        }
        let mut defs = vec![];
        if is_kw(self.tok(0), "DEF") {
            self.advance();
            self.expecting = "MODULE or expression".into();
            defs.push(self.fact()?);
            while is_sym(self.tok(0), ",") {
                self.advance();
                self.expecting = "MODULE or expression".into();
                defs.push(self.fact()?);
            }
        }
        Ok(UseOrHide {
            kind,
            only,
            facts,
            defs,
            span: self.span_from(start),
        })
    }

    fn fact(&mut self) -> PResult<Fact> {
        if is_kw(self.tok(0), "MODULE") {
            self.advance();
            self.expecting = "identifier".into();
            return Ok(Fact::Module(self.identifier()?.0));
        }
        Ok(Fact::Expr(self.expression()?.0))
    }

    /// First set of `Expression()`.
    fn can_start_expression(&self, t: &Token) -> bool {
        match &t.tok {
            Tok::Ident(_) | Tok::Number(_) | Tok::Str(_) => true,
            Tok::Step(StepTok::Numbered | StepTok::Implicit, _) => true,
            Tok::Kw(k) => {
                PREFIX_KWS.contains(k)
                    || matches!(*k, "CASE" | "CHOOSE" | "IF" | "LET" | "WF_" | "SF_")
            }
            Tok::Sym(s) => {
                PREFIX_SYMS.contains(&s.as_str())
                    || is_infix_name(s)
                    || POSTFIX_SYMS.contains(&s.as_str())
                    || matches!(
                        s.as_str(),
                        "-." | "(" | "{" | "[" | "<<" | "\\E" | "\\A" | "\\EE" | "\\AA"
                    )
            }
            _ => false,
        }
    }

    // ------------------------------------------------------ expressions

    fn stack(&mut self) -> &mut Vec<OsElem> {
        self.os.last_mut().expect("operator stack")
    }

    fn push(&mut self, node: SNode, op: Option<Oper>) {
        self.stack().push(OsElem { node, op });
    }

    fn push_op_and_reduce(&mut self, node: SNode, op: Oper) -> PResult<()> {
        self.last_op = Some(op);
        self.push(node, Some(op));
        if self.stack().len() != 1 {
            self.reduce_stack()?;
        }
        Ok(())
    }

    fn node_span(n: &SNode) -> Span {
        match n {
            SNode::E(e, _) => e.span,
            SNode::Op(_, s) | SNode::Fcn(_, s) => *s,
            SNode::Void => Span::default(),
        }
    }

    pub fn expression(&mut self) -> PResult<(Expr, Shape)> {
        self.enter("Expression");
        let r = self.expression_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn expression_inner(&mut self) -> PResult<(Expr, Shape)> {
        self.bpa();
        self.os.push(vec![]);
        let r = self.expression_body();
        self.os.pop();
        r
    }

    fn expression_body(&mut self) -> PResult<(Expr, Shape)> {
        self.prefix_ops()?;
        let t = self.tok(0).clone();
        if is_open_start(&t) && self.above(t.col) {
            let (e, s) = self.open_expression()?;
            self.push(SNode::E(e, s), None);
        } else if self.above(t.col) {
            self.extendable_expr()?;
        } else {
            return self.unexpected();
        }
        self.final_reduce()
    }

    /// `( PrefixOp | "-" )*` with isAboveCurrent.
    fn prefix_ops(&mut self) -> PResult<()> {
        loop {
            let t = self.tok(0).clone();
            if (is_prefix_tok(&t) || is_sym(&t, "-")) && self.above(t.col) {
                self.advance();
                let name = Self::op_name(&t);
                let op = if is_sym(&t, "-") {
                    sany_operator("-").unwrap()
                } else {
                    sany_operator(&name).unwrap()
                };
                self.push_op_and_reduce(SNode::Op(name, sp(&t)), op)?;
            } else {
                return Ok(());
            }
        }
    }

    fn final_reduce(&mut self) -> PResult<(Expr, Shape)> {
        self.push(SNode::Void, Some(VOID_OP));
        self.reduce_stack()?;
        let st = self.os.last().unwrap();
        if st.len() == 2 {
            if let SNode::E(e, s) = &st[0].node {
                return Ok((e.clone(), s.clone()));
            }
        }
        let mut msg = String::from("Couldn't properly parse expression");
        let mut first = Span::default();
        for (i, el) in st.iter().enumerate() {
            if i + 1 >= st.len() && i > 0 {
                break;
            }
            let s = Self::node_span(&el.node);
            if i == 0 {
                first = s;
            }
            msg.push_str(&format!("-- incomplete expression at {}.\n", self.loc(s)));
        }
        self.err_at(first, msg)
    }

    fn reduce_stack(&mut self) -> PResult<()> {
        loop {
            let st = self.os.last().unwrap();
            let n = st.len() - 1;
            let tm0 = &st[n];
            let o_r = match tm0.op {
                Some(o) => o,
                None => break,
            };
            let loc0 = Self::node_span(&tm0.node);
            if o_r.is_postfix() {
                if n == 0 {
                    return self.err_at(
                        loc0,
                        format!(
                            "\n  Encountered postfix op {} in block {} on empty stack",
                            o_r.id,
                            self.loc(loc0)
                        ),
                    );
                }
                let tm1 = &st[n - 1];
                if let Some(o_l) = tm1.op {
                    if o_l.is_infix() || o_l.is_prefix() {
                        return self.err_at(
                            loc0,
                            format!(
                                "\n  Encountered postfix op {} in block {} following prefix or infix op {}.",
                                o_r.id,
                                self.loc(loc0),
                                o_l.id
                            ),
                        );
                    }
                    self.reduce_postfix(n - 1);
                } else if n > 1 {
                    let tm2 = &st[n - 2];
                    if let Some(o_l) = tm2.op {
                        if succ(&o_l, &o_r) {
                            if o_l.is_infix() {
                                self.reduce_infix(o_l);
                            } else {
                                self.reduce_prefix();
                            }
                        } else if !prec(&o_l, &o_r) {
                            return self.err_at(
                                loc0,
                                format!(
                                    "Precedence conflict between ops {} in block {} and {}.",
                                    o_l.id,
                                    self.loc(loc0),
                                    o_r.id
                                ),
                            );
                        } else {
                            break;
                        }
                    } else {
                        let (l2, l1) = (Self::node_span(&tm2.node), Self::node_span(&tm1.node));
                        return self.err_at(
                            l1,
                            format!(
                                "Expression at location {} and expression at location {} follow each other without any intervening operator.",
                                self.loc(l2),
                                self.loc(l1)
                            ),
                        );
                    }
                } else {
                    break;
                }
            } else if o_r.is_prefix() {
                if n == 0 {
                    break;
                }
                let tm1 = &st[n - 1];
                match tm1.op {
                    Some(o_l) => {
                        if o_l.is_postfix() {
                            return self.err_at(
                                loc0,
                                format!(
                                    "\n  Encountered prefix op {} in block {} following postfix op {}.",
                                    o_r.id,
                                    self.loc(loc0),
                                    o_l.id
                                ),
                            );
                        }
                        break;
                    }
                    None => {
                        return self.err_at(
                            loc0,
                            format!(
                                "\n  Encountered prefix op {} in block {} following an expression.",
                                o_r.id,
                                self.loc(loc0)
                            ),
                        );
                    }
                }
            } else {
                // infix
                if n == 0 {
                    if mixfix(&o_r).is_none() {
                        return self.err_at(
                            loc0,
                            format!(
                                "\n  Encountered infix op {} in block {} on empty stack.",
                                o_r.id,
                                self.loc(loc0)
                            ),
                        );
                    }
                    break;
                }
                let tm1 = &st[n - 1];
                let loc1 = Self::node_span(&tm1.node);
                if let Some(o_l) = tm1.op {
                    if o_l.is_infix() || o_l.is_prefix() {
                        match mixfix(&o_r) {
                            None => {
                                if o_r == VOID_OP {
                                    return self.err_at(
                                        loc1,
                                        format!(
                                            "\n  Missing expression in block {} following prefix or infix op {}.",
                                            self.loc(loc1),
                                            o_l.id
                                        ),
                                    );
                                }
                                return self.err_at(
                                    loc0,
                                    format!(
                                        "\n  Encountered infix op {} in block {} following prefix or infix op {}.",
                                        o_r.id,
                                        self.loc(loc1),
                                        o_l.id
                                    ),
                                );
                            }
                            Some(mix_r) => {
                                if succ(&o_l, &mix_r) || (o_l == mix_r && o_l.assoc_left()) {
                                    return self.err_at(
                                        loc1,
                                        format!(
                                            "\n  Precedence conflict between ops {} in block {} and {}.",
                                            o_l.id,
                                            self.loc(loc1),
                                            mix_r.id
                                        ),
                                    );
                                }
                            }
                        }
                    } else {
                        self.reduce_postfix(n - 1);
                    }
                } else if n > 1 {
                    let tm2 = &st[n - 2];
                    let loc2 = Self::node_span(&tm2.node);
                    if let Some(o_l0) = tm2.op {
                        let mut o_l = o_l0;
                        if let Some(mix_l) = mixfix(&o_l) {
                            if n == 2 || st[n - 3].op.is_some() {
                                o_l = mix_l;
                            }
                        }
                        if succ(&o_l, &o_r) || (o_l == o_r && o_l.assoc_left()) {
                            if o_l.is_infix() {
                                self.reduce_infix(o_l);
                            } else if o_l.is_prefix() {
                                self.reduce_prefix();
                            } else if loc2.line < loc1.line && o_r.id == "=" {
                                return self.err_at(
                                    loc2,
                                    format!(
                                        "\n  *** Hint *** You may have mistyped ==\n  Illegal combination of operators {} in block {} and {}.",
                                        o_l.id,
                                        self.loc(loc2),
                                        o_r.id
                                    ),
                                );
                            } else if o_r == VOID_OP {
                                return self.err_at(
                                    loc2,
                                    format!(
                                        "\n Error following expression at  {}, missing operator or separator.",
                                        self.loc(loc2)
                                    ),
                                );
                            } else {
                                return self.err_at(
                                    loc2,
                                    format!(
                                        "\n  Illegal combination of operators {} in block {} and {}.",
                                        o_l.id,
                                        self.loc(loc2),
                                        o_r.id
                                    ),
                                );
                            }
                        } else if !(prec(&o_l, &o_r) || (o_l == o_r && o_l.assoc_right())) {
                            return self.err_at(
                                loc2,
                                format!(
                                    "\n  Precedence conflict between ops {} in block {} and {}.",
                                    o_l.id,
                                    self.loc(loc2),
                                    o_r.id
                                ),
                            );
                        } else {
                            break;
                        }
                    } else {
                        return self.err_at(
                            loc1,
                            format!(
                                "Expression at location {} and expression at location {} follow each other without any intervening operator.",
                                self.loc(loc2),
                                self.loc(loc1)
                            ),
                        );
                    }
                } else {
                    break;
                }
            }
            if n == self.os.last().unwrap().len() - 1 {
                break;
            }
        }
        Ok(())
    }

    fn take_expr(n: SNode) -> (Expr, Shape) {
        match n {
            SNode::E(e, s) => (e, s),
            // Cannot happen for well-formed stacks; produce a placeholder.
            other => (
                mk(ExprKind::Bool(false), Self::node_span(&other)),
                Shape::Other,
            ),
        }
    }

    fn reduce_infix(&mut self, op: Oper) {
        let st = self.os.last_mut().unwrap();
        let n = st.len() - 1;
        if n < 3 {
            return;
        }
        let right = st.remove(n - 1).node;
        let op_node = st.remove(n - 2).node;
        let left = std::mem::replace(&mut st[n - 3].node, SNode::Void);
        let (l, ls) = Self::take_expr(left);
        let (r, _) = Self::take_expr(right);
        let name = match &op_node {
            SNode::Op(nm, _) => nm.clone(),
            _ => String::new(),
        };
        let span = outer_span(&l).join(outer_span(&r));
        let (e, shape) = if op.fix == Fix::Nfix {
            if ls == Shape::Times {
                if let ExprKind::Times(v) = &l.kind {
                    let mut v = v.clone();
                    v.push(r);
                    (mk(ExprKind::Times(v), span), Shape::Times)
                } else {
                    (mk(ExprKind::Times(vec![l, r]), span), Shape::Times)
                }
            } else {
                (mk(ExprKind::Times(vec![l, r]), span), Shape::Times)
            }
        } else {
            let e = build_infix(&name, l, &ls, r, span);
            (e, Shape::Infix(op.id))
        };
        st[n - 3] = OsElem {
            node: SNode::E(e, shape),
            op: None,
        };
    }

    fn reduce_prefix(&mut self) {
        let st = self.os.last_mut().unwrap();
        let n = st.len() - 1;
        if n < 2 {
            return;
        }
        let operand = st.remove(n - 1).node;
        let op_node = std::mem::replace(&mut st[n - 2].node, SNode::Void);
        let (a, _) = Self::take_expr(operand);
        let (name, osp) = match &op_node {
            SNode::Op(nm, s) => (nm.clone(), *s),
            _ => (String::new(), a.span),
        };
        let span = osp.join(outer_span(&a));
        let e = build_prefix(&name, a, span);
        st[n - 2] = OsElem {
            node: SNode::E(e, Shape::Prefix),
            op: None,
        };
    }

    /// Reduce the postfix operator at index `i` with the operand at `i - 1`.
    fn reduce_postfix(&mut self, i: usize) {
        let st = self.os.last_mut().unwrap();
        if i < 1 {
            return;
        }
        let op_el = st.remove(i);
        let operand = std::mem::replace(&mut st[i - 1].node, SNode::Void);
        let (a, _) = Self::take_expr(operand);
        let (e, shape) = match op_el.node {
            SNode::Fcn(args, s) => (
                mk(ExprKind::FunApp(a.clone(), args), outer_span(&a).join(s)),
                Shape::FcnAppl,
            ),
            SNode::Op(nm, s) => {
                let span = outer_span(&a).join(s);
                let e = if nm == "'" {
                    mk(ExprKind::Prime(a), span)
                } else {
                    mk(
                        ExprKind::Op {
                            name: nm,
                            args: vec![a],
                        },
                        span,
                    )
                };
                (e, Shape::Postfix)
            }
            _ => (a, Shape::Other),
        };
        st[i - 1] = OsElem {
            node: SNode::E(e, shape),
            op: None,
        };
    }

    fn reduce_record(&mut self, dot: Span, field: String, fspan: Span) -> PResult<()> {
        let len = self.stack().len();
        if len == 0 {
            return self.err_at(
                dot,
                format!("\n    ``.'' has no left hand side at {}.", self.loc(dot)),
            );
        }
        let mut index = len - 1;
        let el = self.stack()[index].clone();
        if let Some(o) = el.op {
            let below_is_expr = index >= 1 && self.stack()[index - 1].op.is_none();
            if o.is_postfix() && below_is_expr {
                self.reduce_postfix(index);
                index -= 1;
            } else {
                let s = Self::node_span(&el.node);
                return self.err_at(s, format!("\n    ``.'' follows operator {}.", self.loc(s)));
            }
        }
        let node = std::mem::replace(&mut self.stack()[index].node, SNode::Void);
        let (l, _) = Self::take_expr(node);
        let span = outer_span(&l).join(fspan);
        let e = mk(ExprKind::Field(l, field), span);
        self.stack()[index] = OsElem {
            node: SNode::E(e, Shape::Other),
            op: None,
        };
        Ok(())
    }

    fn pre_in_empty_top(&self) -> bool {
        match self.os.last() {
            None => true,
            Some(st) => match st.last() {
                None => true,
                Some(el) => match el.op {
                    Some(o) => o.is_prefix() || o.is_infix(),
                    None => false,
                },
            },
        }
    }

    /// ExtendableExpr. The Java production calls itself after an infix
    /// operator (a tail call); here that recursion is a loop.
    fn extendable_expr(&mut self) -> PResult<()> {
        loop {
            if !self.extendable_expr_step()? {
                return Ok(());
            }
        }
    }

    /// One ExtendableExpr; returns true if it ended with an infix operator
    /// whose right operand is another ExtendableExpr.
    fn extendable_expr_step(&mut self) -> PResult<bool> {
        self.enter("ExtendableExpr");
        let r = self.extendable_expr_step_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn extendable_expr_step_inner(&mut self) -> PResult<bool> {
        self.bpa();
        let t = self.tok(0).clone();
        if bullet_kind(&t).is_some() && self.pre_in_empty_top() {
            let e = self.junctions()?;
            self.push(SNode::E(e, Shape::Junction), None);
        } else if is_sym(&t, "(")
            || is_sym(&t, "{")
            || is_sym(&t, "[")
            || is_sym(&t, "<<")
            || is_kw(&t, "WF_")
            || is_kw(&t, "SF_")
        {
            let (e, s) = self.parentheses_expression()?;
            self.push(SNode::E(e, s), None);
        } else {
            let (e, s) = self.primitive_exp()?;
            self.push(SNode::E(e, s), None);
        }
        loop {
            let t = self.tok(0).clone();
            if is_postfix_tok(&t) && self.above(t.col) {
                self.advance();
                let name = Self::op_name(&t);
                let op = sany_operator(&name).unwrap();
                self.push_op_and_reduce(SNode::Op(name, sp(&t)), op)?;
            } else if is_sym(&t, ".") && self.above(t.col) {
                self.advance();
                let n = self.tok(0).clone();
                if !self.above(n.col) {
                    return self.unexpected();
                }
                let (f, fs) = self.field_identifier()?;
                self.reduce_record(sp(&t), f, fs)?;
            } else if is_sym(&t, "[") && self.above(t.col) {
                self.expecting = "function argument".into();
                match self.sbracket_cases()? {
                    Bracket::Fcn(args, s) => {
                        self.push_op_and_reduce(SNode::Fcn(args, s), fcn_op())?;
                    }
                    Bracket::Operand(e, s) => self.push(SNode::E(e, s), None),
                }
            } else {
                break;
            }
        }
        let t = self.tok(0).clone();
        if is_infix_tok(&t) && self.above(t.col) {
            self.advance();
            let name = Self::op_name(&t);
            let op = sany_operator(&name).unwrap();
            self.push_op_and_reduce(SNode::Op(name, sp(&t)), op)?;
            self.prefix_ops()?;
            let t = self.tok(0).clone();
            if is_open_start(&t) && self.above(t.col) {
                let (e, s) = self.open_expression()?;
                self.push(SNode::E(e, s), None);
            } else if self.above(t.col) {
                return Ok(true);
            } else {
                return self.unexpected();
            }
        } else if is_sym(&t, "::") && self.above(t.col) {
            self.advance();
            let top = self.stack().last().cloned();
            let (lab_name, lab_span) = match &top {
                Some(OsElem {
                    node: SNode::E(e, Shape::GenId(Some(n))),
                    op: None,
                }) => (n.clone(), e.span),
                Some(OsElem {
                    node: SNode::E(e, Shape::OpAppl(Some(n))),
                    op: None,
                }) => {
                    // Label parameters are kept in the name: `lab(x,y)`.
                    let ps: Vec<String> = match &e.kind {
                        ExprKind::OpApp { args, .. } => args
                            .iter()
                            .map(|a| match &a.kind {
                                ExprKind::OpApp { name, .. } => name.clone(),
                                ExprKind::Bool(b) => {
                                    if *b {
                                        "TRUE".into()
                                    } else {
                                        "FALSE".into()
                                    }
                                }
                                _ => String::new(),
                            })
                            .collect(),
                        _ => vec![],
                    };
                    let n = if ps.is_empty() {
                        n.clone()
                    } else {
                        format!("{}({})", n, ps.join(","))
                    };
                    (n, e.span)
                }
                _ => {
                    let s = sp(&t);
                    return self.err_at(
                        s,
                        format!("`::' at {} does not follow a label.", self.loc(s)),
                    );
                }
            };
            self.stack().pop();
            let (e2, s2) = self.expression()?;
            // labelDoesNotChangeParse
            if matches!(s2, Shape::Infix(_) | Shape::Postfix | Shape::Times) {
                if let Some(top) = self.stack().last() {
                    if let (Some(stack_op), Some(label_op)) = (top.op, self.last_op) {
                        if !prec(&stack_op, &label_op) {
                            return self.err_at(
                                lab_span,
                                format!(
                                    "Removing label at {} would change expression parsing.",
                                    self.loc(lab_span)
                                ),
                            );
                        }
                    }
                }
            }
            let span = lab_span.join(outer_span(&e2));
            self.push(
                SNode::E(mk(ExprKind::Label(lab_name, e2), span), Shape::Other),
                None,
            );
        }
        Ok(false)
    }

    fn number(&mut self) -> PResult<(Expr, Shape)> {
        let t = self.advance();
        let v = match &t.tok {
            Tok::Number(v) => v.clone(),
            _ => unreachable!(),
        };
        if is_sym(self.tok(0), ".") && matches!(self.tok(1).tok, Tok::Number(_)) {
            self.advance();
            let f = self.advance();
            return Ok((
                mk(
                    ExprKind::Decimal(t.image.clone(), f.image.clone()),
                    sp(&t).join(sp(&f)),
                ),
                Shape::Other,
            ));
        }
        Ok((mk(ExprKind::Num(v), sp(&t)), Shape::Other))
    }

    /// `( LOOKAHEAD(2) OpArgs )?`
    fn has_op_args(&self) -> bool {
        is_sym(self.tok(0), "(") && !is_sym(self.tok(1), ")")
    }

    fn op_args(&mut self) -> PResult<Vec<(Expr, Shape)>> {
        self.enter("Optional Arguments");
        let r = self.op_args_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn op_args_inner(&mut self) -> PResult<Vec<(Expr, Shape)>> {
        self.bpa();
        self.expect_sym("(")?;
        let mut args = vec![self.op_or_expr()?];
        while is_sym(self.tok(0), ",") {
            self.advance();
            args.push(self.op_or_expr()?);
        }
        self.expect_sym(")")?;
        Ok(args)
    }

    fn op_or_expr(&mut self) -> PResult<(Expr, Shape)> {
        let t1 = self.tok(0).clone();
        let t2 = self.tok(1).clone();
        let follow = is_sym(&t2, ",")
            || is_sym(&t2, ")")
            || matches!(
                t2.tok,
                Tok::DefBreak | Tok::End | Tok::Sep | Tok::BeginModule
            )
            || matches!(
                t2.tok,
                Tok::Kw(
                    "LOCAL"
                        | "INSTANCE"
                        | "THEOREM"
                        | "ASSUME"
                        | "ASSUMPTION"
                        | "CONSTANT"
                        | "VARIABLE"
                        | "RECURSIVE"
                )
            );
        if (is_ne_prefix_tok(&t1) || is_infix_tok(&t1) || is_postfix_tok(&t1))
            && follow
            && self.above(t1.col)
        {
            self.advance();
            let name = Self::op_name(&t1);
            if t1.image == "\\X" || t1.image == "\\times" {
                let s = sp(&t1);
                return self.err_at(
                    s,
                    format!("{}: \\X may not be used as an infix operator.", self.loc(s)),
                );
            }
            return Ok((
                mk(
                    ExprKind::OpApp {
                        path: vec![],
                        name,
                        args: vec![],
                    },
                    sp(&t1),
                ),
                Shape::Other,
            ));
        }
        if is_kw(&t1, "LAMBDA") && self.above(t1.col) {
            return self.lambda();
        }
        self.expression()
    }

    fn lambda(&mut self) -> PResult<(Expr, Shape)> {
        self.enter("Lambda");
        let r = self.lambda_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn lambda_inner(&mut self) -> PResult<(Expr, Shape)> {
        self.bpa();
        let t = self.advance();
        self.expecting = "Identifier".into();
        let mut ids = vec![self.identifier()?.0];
        self.expecting = "`,' or `:'".into();
        while is_sym(self.tok(0), ",") {
            self.advance();
            ids.push(self.identifier()?.0);
        }
        self.expect_sym(":")?;
        self.expecting = "Expression".into();
        let (body, _) = self.expression()?;
        Ok((
            mk(
                ExprKind::Lambda(ids, body.clone()),
                sp(&t).join(outer_span(&body)),
            ),
            Shape::Other,
        ))
    }

    fn primitive_exp(&mut self) -> PResult<(Expr, Shape)> {
        self.enter("Primitive expression");
        let r = self.primitive_exp_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn primitive_exp_inner(&mut self) -> PResult<(Expr, Shape)> {
        self.bpa();
        let t = self.tok(0).clone();
        let start = sp(&t);
        match &t.tok {
            Tok::Str(s) => {
                self.advance();
                return Ok((mk(ExprKind::Str(s.clone()), start), Shape::Other));
            }
            Tok::Number(_) => return self.number(),
            _ => {}
        }
        // tn0
        let name0 = match &t.tok {
            Tok::Ident(s) => {
                self.advance();
                s.clone()
            }
            Tok::Step(k @ (StepTok::Numbered | StepTok::Implicit), img) => {
                self.advance();
                if self.proof_level() < 0 && self.proof_depth <= 0 {
                    return self.err_at(
                        start,
                        format!("{}: Step number used outside proof.", self.loc(start)),
                    );
                }
                if img.as_bytes().get(1) == Some(&b'+') {
                    return self.err_at(
                        start,
                        format!(
                            "{}: <+> step number used in an expression.",
                            self.loc(start)
                        ),
                    );
                }
                if *k == StepTok::Implicit {
                    self.corrected_step_num(img)
                } else {
                    img.clone()
                }
            }
            _ if is_infix_tok(&t) || is_postfix_tok(&t) || is_sym(&t, "-.") => {
                self.advance();
                let o = sany_operator(&Self::op_name(&t));
                if let Some(o) = o {
                    self.last_op = Some(o);
                }
                Self::op_name(&t)
            }
            _ => return self.unexpected(),
        };
        let args0 = if self.has_op_args() {
            Some(self.op_args()?)
        } else {
            None
        };
        let mut comps: Vec<BangComp> = vec![(name0, args0)];
        while is_sym(self.tok(0), "!") {
            comps.push(self.bang_ext()?);
        }
        let span = self.span_from(start);
        let no_prefix = comps.len() == 1;
        let (last_name, last_args) = comps.pop().unwrap();
        let shape = match &last_args {
            None => Shape::GenId(if no_prefix {
                Some(last_name.clone())
            } else {
                None
            }),
            Some(a) => {
                // isLabel() does not check the prefix of an OpApplication.
                let ok = a.iter().all(|(_, s)| matches!(s, Shape::GenId(Some(_))));
                Shape::OpAppl(if ok { Some(last_name.clone()) } else { None })
            }
        };
        let strip = |v: Option<Vec<(Expr, Shape)>>| {
            v.map(|v| v.into_iter().map(|(e, _)| e).collect::<Vec<_>>())
                .unwrap_or_default()
        };
        let path: Vec<(String, Vec<Expr>)> =
            comps.into_iter().map(|(n, a)| (n, strip(a))).collect();
        let args = strip(last_args);
        let e = if path.is_empty() && args.is_empty() {
            match last_name.as_str() {
                "TRUE" => mk(ExprKind::Bool(true), span),
                "FALSE" => mk(ExprKind::Bool(false), span),
                "@" => mk(ExprKind::At, span),
                _ => mk(
                    ExprKind::OpApp {
                        path,
                        name: last_name,
                        args,
                    },
                    span,
                ),
            }
        } else if path.is_empty() && !is_ident(&t) && !matches!(t.tok, Tok::Step(..)) {
            // `+(a, b)`: prefix application of an operator symbol.
            build_op_app(&last_name, args, span)
        } else {
            mk(
                ExprKind::OpApp {
                    path,
                    name: last_name,
                    args,
                },
                span,
            )
        };
        Ok((e, shape))
    }

    fn bang_ext(&mut self) -> PResult<BangComp> {
        self.bpa();
        self.expect_sym("!")?;
        let t = self.tok(0).clone();
        if is_ident(&t) && t.image != "@" {
            self.advance();
            let args = if self.has_op_args() {
                Some(self.op_args()?)
            } else {
                None
            };
            return Ok((t.image.clone(), args));
        }
        if is_ne_prefix_tok(&t) || is_infix_tok(&t) || is_postfix_tok(&t) {
            self.advance();
            let args = if self.has_op_args() {
                Some(self.op_args()?)
            } else {
                None
            };
            return Ok((Self::op_name(&t), args));
        }
        if is_sym(&t, "(") {
            let args = self.op_args()?;
            return Ok(("()".into(), Some(args)));
        }
        // StructOp
        self.expecting = "`<<' , `>>' , `:' , `@' , or number".into();
        if is_sym(&t, "<<")
            || is_sym(&t, ">>")
            || is_sym(&t, ":")
            || (is_ident(&t) && t.image == "@")
        {
            self.advance();
            return Ok((Self::op_name(&t), None));
        }
        if let Tok::Number(v) = &t.tok {
            let v = v.clone();
            let (e, _) = self.number()?;
            if matches!(e.kind, ExprKind::Decimal(..)) {
                return self.err_at(
                    e.span,
                    format!("Illegal structural term at {}", self.loc(e.span)),
                );
            }
            return Ok((v, None));
        }
        self.unexpected()
    }

    fn parentheses_expression(&mut self) -> PResult<(Expr, Shape)> {
        let t = self.tok(0).clone();
        if is_sym(&t, "(") {
            self.advance();
            let (e, _) = self.expression()?;
            self.expect_sym(")")?;
            // Like SANY's semantic tree, a parenthesized expression keeps the
            // location of the inner expression; as an operand of an enclosing
            // expression its extent includes the parentheses.
            set_outer_span(&e, sp(&t).join(self.prev_span()));
            return Ok((e, Shape::Paren));
        }
        if is_sym(&t, "{") {
            return self.brace_cases();
        }
        if is_sym(&t, "[") {
            return match self.sbracket_cases()? {
                Bracket::Operand(e, s) => Ok((e, s)),
                Bracket::Fcn(_, s) => self.err_at(
                    s,
                    format!(
                        "Function application brackets without a function at {}",
                        self.loc(s)
                    ),
                ),
            };
        }
        if is_sym(&t, "<<") {
            return self.tuple_or_action();
        }
        self.fairness_expr()
    }

    /// `IdentifierTuple`: `<< [x (, y)*] >>`.
    fn identifier_tuple(&mut self) -> PResult<Vec<String>> {
        self.bpa();
        self.expect_sym("<<")?;
        let mut ids = vec![];
        if is_ident(self.tok(0)) {
            ids.push(self.identifier()?.0);
            while is_sym(self.tok(0), ",") {
                self.advance();
                ids.push(self.identifier()?.0);
            }
        }
        self.expect_sym(">>")?;
        Ok(ids)
    }

    fn quant_bound(&mut self) -> PResult<Bound> {
        self.enter("Quant Bound");
        let r = self.quant_bound_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn quant_bound_inner(&mut self) -> PResult<Bound> {
        self.bpa();
        let pat = if is_sym(self.tok(0), "<<") {
            BoundPat::Tuple(self.identifier_tuple()?)
        } else {
            let mut ids = vec![self.identifier()?.0];
            while is_sym(self.tok(0), ",") {
                self.advance();
                ids.push(self.identifier()?.0);
                self.expecting = ", or \\in".into();
            }
            BoundPat::Names(ids)
        };
        self.expect_sym("\\in")?;
        let (set, _) = self.expression()?;
        Ok(Bound {
            pat,
            set: Some(set),
        })
    }

    fn quant_bounds(&mut self) -> PResult<Vec<Bound>> {
        let mut bs = vec![self.quant_bound()?];
        while is_sym(self.tok(0), ",") {
            self.advance();
            bs.push(self.quant_bound()?);
        }
        Ok(bs)
    }

    /// `matchFcnConst()`: `<< ... >> \in` or `x (, y)* \in`.
    fn match_fcn_const(&self) -> bool {
        let t = self.tok(0);
        if is_sym(t, "<<") {
            let mut count = 1;
            let mut i = 0;
            while count != 0 {
                i += 1;
                let t = self.tok(i);
                if is_sym(t, "<<") {
                    count += 1;
                }
                if is_sym(t, ">>") {
                    count -= 1;
                }
                if matches!(t.tok, Tok::Eof) {
                    return false;
                }
            }
            return is_sym(self.tok(i + 1), "\\in");
        }
        if is_ident(t) {
            return self.ident_list_then(|t| is_sym(t, "\\in"));
        }
        false
    }

    /// Syntactic LOOKAHEAD `( IdentifierTuple() | <IDENTIFIER> ) X`.
    fn tuple_or_ident_then(&self, f: impl Fn(&Token) -> bool) -> bool {
        let mut i = 0;
        if is_ident(self.tok(0)) {
            return f(self.tok(1));
        }
        if !is_sym(self.tok(0), "<<") {
            return false;
        }
        i += 1;
        if is_ident(self.tok(i)) {
            i += 1;
            while is_sym(self.tok(i), ",") && is_ident(self.tok(i + 1)) {
                i += 2;
            }
        }
        if !is_sym(self.tok(i), ">>") {
            return false;
        }
        f(self.tok(i + 1))
    }

    fn pat_expr(pat: &BoundPat, span: Span) -> Expr {
        match pat {
            BoundPat::Names(v) => mk(
                ExprKind::OpApp {
                    path: vec![],
                    name: v[0].clone(),
                    args: vec![],
                },
                span,
            ),
            BoundPat::Tuple(v) => mk(
                ExprKind::Tuple(
                    v.iter()
                        .map(|n| {
                            mk(
                                ExprKind::OpApp {
                                    path: vec![],
                                    name: n.clone(),
                                    args: vec![],
                                },
                                span,
                            )
                        })
                        .collect(),
                ),
                span,
            ),
        }
    }

    fn brace_cases(&mut self) -> PResult<(Expr, Shape)> {
        self.enter("Some { } form");
        let r = self.brace_cases_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn brace_cases_inner(&mut self) -> PResult<(Expr, Shape)> {
        self.bpa();
        let start = sp(&self.expect_sym("{")?);
        let mut items: Vec<Expr> = vec![];
        let mut result: Option<(ExprKind, Shape)> = None;
        if self.match_fcn_const() {
            let ps = sp(self.tok(0));
            let pat = if is_sym(self.tok(0), "<<") {
                BoundPat::Tuple(self.identifier_tuple()?)
            } else {
                BoundPat::Names(vec![self.identifier()?.0])
            };
            let pspan = self.span_from(ps);
            self.expecting = "\\in".into();
            let in_tok = self.expect_sym("\\in")?;
            let (set, _) = self.expression()?;
            self.expecting = "':', ',' or '}'".into();
            if is_sym(self.tok(0), ":") {
                self.advance();
                let (p, _) = self.expression()?;
                result = Some((
                    ExprKind::SetFilter(
                        Bound {
                            pat,
                            set: Some(set),
                        },
                        p,
                    ),
                    Shape::SubsetOf,
                ));
            } else {
                if let BoundPat::Tuple(_) = pat {
                    // SANY builds a GeneralId out of the identifier tuple,
                    // which semantic analysis cannot handle.
                    return self.err_at(
                        pspan,
                        format!(
                            "Illegal use of tuple {} in set enumeration",
                            self.loc(pspan)
                        ),
                    );
                }
                let lhs = Self::pat_expr(&pat, pspan);
                let span = pspan.join(outer_span(&set));
                let _ = in_tok;
                items.push(mk(
                    ExprKind::Op {
                        name: "\\in".into(),
                        args: vec![lhs, set],
                    },
                    span,
                ));
                while is_sym(self.tok(0), ",") {
                    self.advance();
                    items.push(self.expression()?.0);
                }
            }
        } else if self.tuple_or_ident_then(|t| is_sym(t, ",")) {
            items.push(self.expression()?.0);
            while is_sym(self.tok(0), ",") {
                self.advance();
                items.push(self.expression()?.0);
            }
        } else if self.tuple_or_ident_then(|t| is_sym(t, ":")) {
            let (e, _) = self.expression()?;
            self.expect_sym(":")?;
            let bs = self.quant_bounds()?;
            result = Some((ExprKind::SetMap(e, bs), Shape::SetOfAll));
        } else if self.can_start_expression(self.tok(0)) {
            let (e, s) = self.expression()?;
            if is_sym(self.tok(0), ":") {
                let colon = self.advance();
                if s == Shape::Infix("\\in") {
                    return self.err_at(
                        sp(&colon),
                        format!(
                            "Form {{a \\in b : c \\in d }}, at line {}, is not allowed",
                            colon.line
                        ),
                    );
                }
                let bs = self.quant_bounds()?;
                result = Some((ExprKind::SetMap(e, bs), Shape::SetOfAll));
            } else {
                items.push(e);
                while is_sym(self.tok(0), ",") {
                    self.advance();
                    items.push(self.expression()?.0);
                }
            }
        }
        self.expect_sym("}")?;
        let span = self.span_from(start);
        Ok(match result {
            Some((k, s)) => (mk(k, span), s),
            None => (mk(ExprKind::SetEnum(items), span), Shape::SetEnum),
        })
    }

    fn sbracket_cases(&mut self) -> PResult<Bracket> {
        self.enter("Some [] Form");
        let r = self.sbracket_cases_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn sbracket_cases_inner(&mut self) -> PResult<Bracket> {
        self.bpa();
        let start = sp(&self.expect_sym("[")?);
        if self.match_fcn_const() {
            let bs = self.quant_bounds()?;
            self.expect_sym("|->")?;
            let (body, _) = self.expression()?;
            self.expect_sym("]")?;
            return Ok(Bracket::Operand(
                mk(ExprKind::FunDef(bs, body), self.span_from(start)),
                Shape::FcnConst,
            ));
        }
        let t0 = self.tok(0).clone();
        let t1 = self.tok(1).clone();
        if is_sym(&t1, "|->") && (is_ident(&t0) || is_field_name_kw(&t0)) {
            let mut fields = vec![];
            let (f, _) = self.field_identifier()?;
            self.expect_sym("|->")?;
            fields.push((f, self.expression()?.0));
            while is_sym(self.tok(0), ",") {
                self.advance();
                let (f, _) = self.identifier()?;
                self.expect_sym("|->")?;
                fields.push((f, self.expression()?.0));
            }
            self.expect_sym("]")?;
            return Ok(Bracket::Operand(
                mk(ExprKind::Record(fields), self.span_from(start)),
                Shape::Rcd,
            ));
        }
        if is_ident(&t0) && is_sym(&t1, ":") {
            let mut fields = vec![];
            loop {
                let (f, _) = self.identifier()?;
                self.expect_sym(":")?;
                fields.push((f, self.expression()?.0));
                if is_sym(self.tok(0), ",") {
                    self.advance();
                } else {
                    break;
                }
            }
            self.expect_sym("]")?;
            return Ok(Bracket::Operand(
                mk(ExprKind::RecordSet(fields), self.span_from(start)),
                Shape::SetOfRcds,
            ));
        }
        let (e, _) = self.expression()?;
        let t = self.tok(0).clone();
        if is_sym(&t, ",") || is_sym(&t, "]") {
            let mut args = vec![e];
            while is_sym(self.tok(0), ",") {
                self.advance();
                args.push(self.expression()?.0);
            }
            self.expect_sym("]")?;
            self.last_op = Some(fcn_op());
            return Ok(Bracket::Fcn(args, self.span_from(start)));
        }
        if is_sym(&t, "->") {
            self.advance();
            let (r, _) = self.expression()?;
            self.expect_sym("]")?;
            return Ok(Bracket::Operand(
                mk(ExprKind::FunSet(e, r), self.span_from(start)),
                Shape::SetOfFcns,
            ));
        }
        if is_kw(&t, "EXCEPT") {
            self.advance();
            let mut upds = vec![self.except_spec()?];
            while is_sym(self.tok(0), ",") {
                self.advance();
                upds.push(self.except_spec()?);
            }
            self.expect_sym("]")?;
            return Ok(Bracket::Operand(
                mk(ExprKind::Except(e, upds), self.span_from(start)),
                Shape::Except,
            ));
        }
        if is_sym(&t, "]_") {
            self.advance();
            let (sub, _, _) = self.reduced_expression()?;
            let span = start.join(outer_span(&sub));
            return Ok(Bracket::Operand(
                mk(ExprKind::BoxAction(e, sub), span),
                Shape::ActionExpr,
            ));
        }
        self.unexpected()
    }

    fn except_spec(&mut self) -> PResult<(Vec<ExceptPathElem>, Expr)> {
        self.bpa();
        self.expect_sym("!")?;
        let mut path = vec![];
        loop {
            if is_sym(self.tok(0), ".") {
                self.advance();
                let (f, fs) = self.field_identifier()?;
                if f == "@" {
                    self.deferred.push(ParseError {
                        msg: "@ used in !.@".into(),
                        line: fs.line,
                        col: fs.col,
                    });
                }
                path.push(ExceptPathElem::Field(f));
            } else if is_sym(self.tok(0), "[") {
                self.advance();
                let mut idx = vec![self.expression()?.0];
                while is_sym(self.tok(0), ",") {
                    self.advance();
                    idx.push(self.expression()?.0);
                }
                self.expect_sym("]")?;
                path.push(ExceptPathElem::Index(idx));
            } else {
                if path.is_empty() {
                    return self.unexpected();
                }
                break;
            }
            self.expecting = "= or ,".into();
        }
        self.expect_sym("=")?;
        let (v, _) = self.expression()?;
        Ok((path, v))
    }

    fn tuple_or_action(&mut self) -> PResult<(Expr, Shape)> {
        self.enter("Some << -- >> or >>_ Form");
        let r = self.tuple_or_action_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn tuple_or_action_inner(&mut self) -> PResult<(Expr, Shape)> {
        self.bpa();
        let start = sp(&self.expect_sym("<<")?);
        let mut items = vec![];
        if self.can_start_expression(self.tok(0)) {
            items.push(self.expression()?.0);
            while is_sym(self.tok(0), ",") {
                self.advance();
                items.push(self.expression()?.0);
            }
        }
        if is_sym(self.tok(0), ">>") {
            self.advance();
            return Ok((
                mk(ExprKind::Tuple(items), self.span_from(start)),
                Shape::Tuple,
            ));
        }
        if is_sym(self.tok(0), ">>_") {
            self.advance();
            let (sub, _, _) = self.reduced_expression()?;
            let a = if items.len() == 1 {
                items.pop().unwrap()
            } else {
                mk(ExprKind::Tuple(items), start)
            };
            return Ok((
                mk(
                    ExprKind::AngleAction(a, sub.clone()),
                    start.join(outer_span(&sub)),
                ),
                Shape::ActionExpr,
            ));
        }
        self.unexpected()
    }

    /// NoOpExtension: `Id [(args)] [! NoOpExtension]`. Returns the general
    /// identifier (without the last component's arguments) and those
    /// arguments (SANY's `FairnessHook`).
    fn no_op_extension(&mut self) -> PResult<(Expr, Option<Vec<Expr>>)> {
        let start = sp(self.tok(0));
        let mut comps: Vec<(String, Vec<Expr>)> = vec![];
        let mut hook;
        loop {
            let (n, _) = self.identifier()?;
            hook = if self.has_op_args() {
                Some(
                    self.op_args()?
                        .into_iter()
                        .map(|(e, _)| e)
                        .collect::<Vec<_>>(),
                )
            } else {
                None
            };
            if is_sym(self.tok(0), "!") {
                self.advance();
                comps.push((n, hook.take().unwrap_or_default()));
            } else {
                comps.push((n, vec![]));
                break;
            }
        }
        let (name, _) = comps.pop().unwrap();
        let span = self.span_from(start);
        Ok((
            mk(
                ExprKind::OpApp {
                    path: comps,
                    name,
                    args: vec![],
                },
                span,
            ),
            hook,
        ))
    }

    /// ReducedExpression (subscripts of `[A]_v`, `<<A>>_v`, `WF_v`). Returns
    /// the expression with the hook re-attached, its shape and the hook.
    fn reduced_expression(&mut self) -> PResult<(Expr, Shape, Option<Vec<Expr>>)> {
        self.bpa();
        let t = self.tok(0).clone();
        if is_ident(&t) {
            let (e, hook) = self.no_op_extension()?;
            let full = match (&e.kind, &hook) {
                (ExprKind::OpApp { path, name, .. }, Some(h)) => mk(
                    ExprKind::OpApp {
                        path: path.clone(),
                        name: name.clone(),
                        args: h.clone(),
                    },
                    self.span_from(sp(&t)),
                ),
                _ => e.clone(),
            };
            return Ok((full, Shape::GenId(None), hook));
        }
        if is_sym(&t, "(") {
            self.advance();
            let (e, _) = self.expression()?;
            self.expect_sym(")")?;
            set_outer_span(&e, sp(&t).join(self.prev_span()));
            return Ok((e, Shape::Paren, None));
        }
        if is_sym(&t, "{") {
            let (e, s) = self.brace_cases()?;
            return Ok((e, s, None));
        }
        if is_sym(&t, "[") {
            return match self.sbracket_cases()? {
                Bracket::Operand(e, s) => Ok((e, s, None)),
                Bracket::Fcn(_, s) => {
                    self.err_at(s, format!("Illegal subscript at {}", self.loc(s)))
                }
            };
        }
        if is_sym(&t, "<<") {
            let (e, s) = self.tuple_or_action()?;
            return Ok((e, s, None));
        }
        self.unexpected()
    }

    fn fairness_expr(&mut self) -> PResult<(Expr, Shape)> {
        self.enter("Fairness Expression");
        let r = self.fairness_expr_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn fairness_expr_inner(&mut self) -> PResult<(Expr, Shape)> {
        self.bpa();
        let t = self.advance();
        let start = sp(&t);
        let wf = is_kw(&t, "WF_");
        let t0 = self.tok(0).clone();
        let (sub, shape, hook) = if is_ident(&t0) {
            let (e, hook) = self.no_op_extension()?;
            (e, Shape::GenId(None), hook)
        } else {
            self.reduced_expression()?
        };
        let (sub, action) = if is_sym(self.tok(0), "(") && !is_sym(self.tok(1), ")") {
            self.advance();
            let (a, _) = self.expression()?;
            self.expect_sym(")")?;
            let sub = match (&shape, hook) {
                (Shape::GenId(_), Some(h)) => match &sub.kind {
                    ExprKind::OpApp { path, name, .. } => mk(
                        ExprKind::OpApp {
                            path: path.clone(),
                            name: name.clone(),
                            args: h,
                        },
                        sub.span,
                    ),
                    _ => sub,
                },
                (
                    Shape::Tuple
                    | Shape::Paren
                    | Shape::SetEnum
                    | Shape::SubsetOf
                    | Shape::SetOfAll
                    | Shape::SetOfFcns
                    | Shape::Rcd
                    | Shape::SetOfRcds
                    | Shape::Except
                    | Shape::FcnConst
                    | Shape::ActionExpr,
                    _,
                ) => sub,
                _ => {
                    return self.err_at(
                        start,
                        format!(
                            "Error in fairness expression at {}: {}: could not link arguments\n",
                            t.line, t.col
                        ),
                    )
                }
            };
            (sub, a)
        } else {
            match hook {
                None => {
                    return self.err_at(
                        start,
                        format!(
                            "Ill-structured fairness expression at line {}, column {}",
                            t.line, t.col
                        ),
                    )
                }
                Some(mut h) => {
                    if h.len() != 1 {
                        return self.err_at(
                            start,
                            format!("Error in fairness expression at {}: {}\n", t.line, t.col),
                        );
                    }
                    let a = h.pop().unwrap();
                    // SANY's subscript is the GenID alone (without the
                    // hooked argument list): end it at the token before
                    // the `(` that opens the argument.
                    let mut sub = sub;
                    let i = self
                        .toks
                        .partition_point(|t| (t.line, t.col) < (a.span.line, a.span.col));
                    if i >= 2 && is_sym(&self.toks[i - 1], "(") {
                        let last = &self.toks[i - 2];
                        let mut sp2 = sub.span;
                        sp2.end_line = last.end_line;
                        sp2.end_col = last.end_col;
                        sub = mk(sub.kind.clone(), sp2);
                    }
                    (sub, a)
                }
            }
        };
        let span = self.span_from(start);
        Ok((
            if wf {
                mk(ExprKind::WF(sub, action), span)
            } else {
                mk(ExprKind::SF(sub, action), span)
            },
            Shape::Other,
        ))
    }

    fn open_expression(&mut self) -> PResult<(Expr, Shape)> {
        let t = self.tok(0).clone();
        let start = sp(&t);
        match &t.tok {
            Tok::Sym(q) if q == "\\A" || q == "\\E" => {
                self.bpa();
                self.advance();
                let bs = if self.ident_list_then(|t| is_sym(t, ":")) {
                    let mut ids = vec![self.identifier()?.0];
                    while is_sym(self.tok(0), ",") {
                        self.advance();
                        ids.push(self.identifier()?.0);
                    }
                    ids.into_iter()
                        .map(|n| Bound {
                            pat: BoundPat::Names(vec![n]),
                            set: None,
                        })
                        .collect()
                } else {
                    self.quant_bounds()?
                };
                self.expect_sym(":")?;
                let (body, _) = self.expression()?;
                let s = start.join(outer_span(&body));
                Ok((
                    if q == "\\A" {
                        mk(ExprKind::Forall(bs, body), s)
                    } else {
                        mk(ExprKind::Exists(bs, body), s)
                    },
                    Shape::Other,
                ))
            }
            Tok::Sym(q) if q == "\\AA" || q == "\\EE" => {
                self.bpa();
                self.advance();
                let mut ids = vec![self.identifier()?.0];
                while is_sym(self.tok(0), ",") {
                    self.advance();
                    ids.push(self.identifier()?.0);
                }
                self.expect_sym(":")?;
                let (body, _) = self.expression()?;
                let s = start.join(outer_span(&body));
                Ok((
                    if q == "\\AA" {
                        mk(ExprKind::TemporalForall(ids, body), s)
                    } else {
                        mk(ExprKind::TemporalExists(ids, body), s)
                    },
                    Shape::Other,
                ))
            }
            Tok::Kw("IF") => {
                self.bpa();
                self.advance();
                let (c, _) = self.expression()?;
                self.expect_kw("THEN")?;
                let (a, _) = self.expression()?;
                self.expect_kw("ELSE")?;
                let (b, _) = self.expression()?;
                Ok((
                    mk(ExprKind::If(c, a, b.clone()), start.join(outer_span(&b))),
                    Shape::Other,
                ))
            }
            Tok::Kw("CASE") => {
                self.bpa();
                self.advance();
                let mut arms = vec![];
                let mut other = None;
                let (c, _) = self.expression()?;
                self.expect_sym("->")?;
                let (v, _) = self.expression()?;
                arms.push((c, v));
                loop {
                    let t = self.tok(0);
                    let case_sep = is_sym(t, "[]") && self.above(t.col);
                    if !case_sep {
                        break;
                    }
                    if is_kw(self.tok(1), "OTHER") {
                        self.advance();
                        self.advance();
                        self.expect_sym("->")?;
                        other = Some(self.expression()?.0);
                        break;
                    }
                    self.advance();
                    let (c, _) = self.expression()?;
                    self.expect_sym("->")?;
                    let (v, _) = self.expression()?;
                    arms.push((c, v));
                }
                Ok((
                    mk(ExprKind::Case(arms, other), self.span_from(start)),
                    Shape::Other,
                ))
            }
            Tok::Kw("LET") => {
                self.bpa();
                self.advance();
                let mut defs = vec![];
                let mut any = false;
                loop {
                    let t0 = self.tok(0).clone();
                    if matches!(t0.tok, Tok::DefBreak) || is_kw(&t0, "LOCAL") {
                        defs.push(Rc::new(self.operator_or_function_definition()?));
                    } else if is_kw(&t0, "RECURSIVE") {
                        // Kept in a side table of the module (see `LetRecursive`).
                        let decls = self.recursive()?;
                        self.let_recursive.push(LetRecursive {
                            line: start.line,
                            col: start.col,
                            before: defs.len(),
                            decls,
                        });
                    } else {
                        if !any {
                            return self.unexpected();
                        }
                        break;
                    }
                    any = true;
                }
                self.expect_kw("IN")?;
                let (body, _) = self.expression()?;
                Ok((
                    mk(
                        ExprKind::Let(defs, body.clone()),
                        start.join(outer_span(&body)),
                    ),
                    Shape::Other,
                ))
            }
            Tok::Kw("CHOOSE") => {
                self.bpa();
                self.advance();
                let pat = if is_sym(self.tok(0), "<<") {
                    BoundPat::Tuple(self.identifier_tuple()?)
                } else {
                    BoundPat::Names(vec![self.identifier()?.0])
                };
                let set = if is_sym(self.tok(0), "\\in") {
                    self.advance();
                    self.expecting = "Expression".into();
                    Some(self.expression()?.0)
                } else {
                    None
                };
                self.expect_sym(":")?;
                let (body, _) = self.expression()?;
                Ok((
                    mk(
                        ExprKind::Choose(Bound { pat, set }, body.clone()),
                        start.join(outer_span(&body)),
                    ),
                    Shape::Other,
                ))
            }
            _ => self.unexpected(),
        }
    }

    fn junctions(&mut self) -> PResult<Expr> {
        self.enter("AND-OR Junction");
        let r = self.junctions_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn junctions_inner(&mut self) -> PResult<Expr> {
        self.bpa();
        let t = self.tok(0).clone();
        let conj = bullet_kind(&t).unwrap();
        let col = t.col;
        self.jl.push((col, conj));
        let range_start = self.pos;
        let start = sp(&t);
        let mut items = vec![];
        let r = (|| -> PResult<()> {
            loop {
                items.push(self.junc_item()?);
                let t = self.tok(0);
                if bullet_kind(t) == Some(conj) && t.col == col {
                    continue;
                }
                break;
            }
            Ok(())
        })();
        self.jl.pop();
        r?;
        if let Some(parent) = self.jl_nested.last_mut() {
            parent.push((range_start, self.pos));
        }
        let span = self.span_from(start);
        Ok(if conj {
            mk(ExprKind::And(items), span)
        } else {
            mk(ExprKind::Or(items), span)
        })
    }

    fn junc_item(&mut self) -> PResult<Expr> {
        self.enter("Junction Item");
        let r = self.junc_item_inner();
        if r.is_ok() {
            self.leave();
        }
        r
    }

    fn junc_item_inner(&mut self) -> PResult<Expr> {
        self.bpa();
        let bullet = self.advance();
        let bcol = bullet.col;
        let first = self.pos;
        self.jl_nested.push(vec![]);
        let r = self.expression();
        let nested = self.jl_nested.pop().unwrap_or_default();
        let (e, _) = r?;
        // checkIndentation
        let item_span = sp(&bullet).join(self.prev_span());
        for i in first..self.pos {
            if nested.iter().any(|&(a, b)| i >= a && i < b) {
                continue;
            }
            let t = &self.toks[i];
            if matches!(t.tok, Tok::DefBreak) {
                continue;
            }
            if t.col <= bcol {
                let s = sp(t);
                return self.err_at(
                    s,
                    format!(
                        "Item at {} is not properly indented inside conjunction or  disjunction list item at {}",
                        self.loc(s),
                        self.loc(item_span)
                    ),
                );
            }
        }
        Ok(e)
    }
}

/// Build the AST node for an infix application.
fn build_infix(name: &str, l: Expr, _lshape: &Shape, r: Expr, span: Span) -> Expr {
    match name {
        // SANY builds left-nested binary \land / \lor applications for
        // infix chains; only bulleted lists are n-ary ($ConjList/$DisjList).
        "/\\" => mk(ExprKind::And(vec![l, r]), span),
        "\\/" => mk(ExprKind::Or(vec![l, r]), span),
        "=>" => mk(ExprKind::Implies(l, r), span),
        "<=>" => mk(ExprKind::Equiv(l, r), span),
        "~>" => mk(ExprKind::LeadsTo(l, r), span),
        "-+->" => mk(ExprKind::WhilePlus(l, r), span),
        "\\cdot" => mk(ExprKind::Cdot(l, r), span),
        _ => mk(
            ExprKind::Op {
                name: name.to_string(),
                args: vec![l, r],
            },
            span,
        ),
    }
}

fn build_prefix(name: &str, a: Expr, span: Span) -> Expr {
    match name {
        "~" => mk(ExprKind::Not(a), span),
        "[]" => mk(ExprKind::Always(a), span),
        "<>" => mk(ExprKind::Eventually(a), span),
        "ENABLED" => mk(ExprKind::Enabled(a), span),
        "UNCHANGED" => mk(ExprKind::Unchanged(a), span),
        "-" | "-." => mk(
            ExprKind::Op {
                name: "-.".into(),
                args: vec![a],
            },
            span,
        ),
        _ => mk(
            ExprKind::Op {
                name: name.to_string(),
                args: vec![a],
            },
            span,
        ),
    }
}

/// `+(a, b)`, `-.(a)`, `'(a)`: an operator symbol applied in prefix form.
fn build_op_app(name: &str, mut args: Vec<Expr>, span: Span) -> Expr {
    let binary = matches!(
        name,
        "/\\" | "\\/" | "=>" | "<=>" | "~>" | "-+->" | "\\cdot"
    );
    if args.len() == 2 && binary {
        let r = args.pop().unwrap();
        let l = args.pop().unwrap();
        return build_infix(name, l, &Shape::Other, r, span);
    }
    if args.len() == 2 && name == "\\X" {
        return mk(ExprKind::Times(args), span);
    }
    if args.len() == 1 && matches!(name, "-." | "'") {
        let a = args.pop().unwrap();
        return if name == "'" {
            mk(ExprKind::Prime(a), span)
        } else {
            build_prefix(name, a, span)
        };
    }
    mk(
        ExprKind::Op {
            name: name.to_string(),
            args,
        },
        span,
    )
}

pub fn parse_module(src: &str, file: &str) -> Result<Module, ParseError> {
    parse_module_impl(src, file, false)
}

/// [`parse_module`], interning the strings SANY's parser interns in its
/// order (a module file SANY parses; see [`crate::st::intern_tokens`]).
pub fn parse_module_interning(src: &str, file: &str) -> Result<Module, ParseError> {
    parse_module_impl(src, file, true)
}

fn parse_module_impl(src: &str, file: &str, intern: bool) -> Result<Module, ParseError> {
    LAST_SANY_REPORT.with(|c| *c.borrow_mut() = None);
    let toks = crate::lexer::tokenize(src).map_err(|e| ParseError {
        msg: e.msg,
        line: e.line,
        col: e.col,
    })?;
    // `new TLAplusParser(...)`: its fields intern "[" (with the Operators
    // table) and "@".
    let copy = if intern {
        crate::intern::intern_all(crate::intern_java::PARSER_INIT);
        Some(toks.clone())
    } else {
        None
    };
    OUTER_SPANS.with(|m| m.borrow_mut().clear());
    let mut p = Parser::new(toks, file);
    let r = p.parse_compilation_unit();
    if let (Ok(_), Some(toks)) = (&r, copy) {
        intern_parsed(toks);
    }
    OUTER_SPANS.with(|m| m.borrow_mut().clear());
    if let Err(e) = &r {
        // SANY's msgStackToString.
        let mut rep = String::from("***Parse Error***\n");
        if !p.expecting.is_empty() && !e.msg.starts_with("Was expecting") {
            rep.push_str(&format!("Was expecting \"{}\"\n", p.expecting));
        }
        rep.push_str(&e.msg);
        rep.push_str("\n\nResidual stack trace follows:\n");
        rep.push_str(&p.residual());
        LAST_SANY_REPORT.with(|c| *c.borrow_mut() = Some(rep));
    } else {
        LAST_SANY_REPORT.with(|c| *c.borrow_mut() = None);
    }
    r
}

/// Intern the strings SANY interns while parsing a module (in its order:
/// `st::intern_tokens`), or, should that parser not follow the module, the
/// identifier, number and string images in source order.
fn intern_parsed(toks: Vec<Token>) {
    if let Err(e) = crate::st::intern_tokens(toks.clone()) {
        debug_assert!(false, "st::intern_tokens: {e}");
        for t in &toks {
            if matches!(t.tok, Tok::Ident(_) | Tok::Number(_) | Tok::Str(_)) {
                crate::intern::intern(&t.image);
            }
        }
    }
}

thread_local! {
    /// SANY's "***Parse Error***" report of the last failed `parse_module`.
    static LAST_SANY_REPORT: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Take the SANY-format report of the last parse error (see `parse_module`).
pub fn take_sany_report() -> Option<String> {
    LAST_SANY_REPORT.with(|c| c.borrow_mut().take())
}

fn fragment_parser(src: &str) -> Result<Parser, ParseError> {
    let toks = crate::lexer::Lexer::new(src)
        .tokenize_fragment()
        .map_err(|e| ParseError {
            msg: e.msg,
            line: e.line,
            col: e.col,
        })?;
    let mut p = Parser::new(toks, "<fragment>");
    p.belch_def();
    Ok(p)
}

/// Parse a proof (SANY's `Proof()` production) from a text fragment.
pub fn parse_proof_fragment(src: &str) -> Result<Proof, ParseError> {
    fragment_parser(src)?.proof()
}

/// Parse one definition (`OperatorOrFunctionDefinition()`) from a fragment.
pub fn parse_definition_fragment(src: &str) -> Result<OpDef, ParseError> {
    fragment_parser(src)?.operator_or_function_definition()
}

/// Parse an `Expression()` from a fragment (no module wrapper, so columns of
/// bulleted lists are as written).
pub fn parse_expression_fragment(src: &str) -> Result<Expr, ParseError> {
    Ok(fragment_parser(src)?.expression()?.0)
}

/// The token stream of a module after SANY's `belchDEF` has inserted its
/// DEFBREAK tokens, simulating the parser consuming every token (port of the
/// harness in `BelchDefTests`).
pub fn belch_def_trace(src: &str) -> Result<Vec<Token>, ParseError> {
    let toks = crate::lexer::tokenize(src).map_err(|e| ParseError {
        msg: e.msg,
        line: e.line,
        col: e.col,
    })?;
    let mut p = Parser::new(toks, "<trace>");
    p.belch_def();
    while !matches!(p.tok(0).tok, Tok::Eof) {
        let t = p.advance();
        if is_sym(&t, "==") {
            p.belch_def();
        }
    }
    Ok(p.toks)
}

pub fn parse_expr(src: &str) -> Result<Expr, ParseError> {
    let wrapped = format!("---- MODULE __Expr ----\n__e == {}\n====", src);
    let m = parse_module(&wrapped, "<expr>")?;
    for u in m.units {
        if let Unit::Def(d) = u {
            if let DefKind::Op { body, .. } = &d.kind {
                return Ok(body.clone());
            }
        }
    }
    Err(ParseError {
        msg: "no expression".into(),
        line: 0,
        col: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn m(src: &str) -> Module {
        parse_module(src, "t").unwrap_or_else(|e| panic!("{:?}", e))
    }

    #[test]
    fn junctions() {
        let md = m("---- MODULE M ----\nVARIABLE x, y\nInit == /\\ x = 0\n        /\\ \\/ y = 1\n           \\/ y = 2\nNext == x' = x + 1 /\\ y' = y\n====");
        assert_eq!(md.units.len(), 3);
        if let Unit::Def(d) = &md.units[1] {
            if let DefKind::Op { body, .. } = &d.kind {
                match &body.kind {
                    ExprKind::And(v) => {
                        assert_eq!(v.len(), 2);
                        assert!(matches!(v[1].kind, ExprKind::Or(ref o) if o.len() == 2));
                    }
                    k => panic!("{:?}", k),
                }
            }
        }
    }

    #[test]
    fn precedence() {
        let e = parse_expr("1 + 2 * 3 = 7 /\\ ~ TRUE => FALSE").unwrap();
        assert!(matches!(e.kind, ExprKind::Implies(..)));
        assert!(parse_expr("a = b = c").is_err());
        assert!(parse_expr("a /\\ b \\/ c").is_err());
    }

    #[test]
    fn brackets() {
        for s in [
            "[x \\in S |-> x + 1]",
            "[S -> T]",
            "[a |-> 1, b |-> 2]",
            "[a : S, b : T]",
            "[f EXCEPT ![1].a = @ + 1, !.b = 2]",
            "[][Next]_vars",
            "<<1, 2>>",
            "<<A>>_<<x, y>>",
            "WF_vars(Next)",
            "{x \\in S : x > 1}",
            "{x + 1 : x \\in S}",
            "{<<a, b>> \\in S \\X T : a = b}",
            "CHOOSE x \\in S : TRUE",
            "\\A x, y \\in S, z \\in T : x = y",
            "\\E x : x",
            "LET f[n \\in Nat] == n IN f[2]",
            "M!Op(1)",
            "CASE x = 1 -> 2 [] OTHER -> 3",
            "IF a THEN b ELSE c",
            "S \\X T \\X U",
            "x' = x /\\ UNCHANGED <<y>>",
            "f[1, 2]",
            "r.a.b",
            "Op!1",
            "Op!<<",
            "Op(Foo, 9)!lab(1,2,3)!:!++(9, 4)",
            "+(4, 6)",
            "F!-.(4)",
            "1.5",
        ] {
            parse_expr(s).unwrap_or_else(|e| panic!("{}: {:?}", s, e));
        }
    }
}

//! SANY's concrete syntax tree (`tla2sany.parser.SyntaxTreeNode`) and a
//! parser that builds it: a port of the tree-building actions of
//! `javacc/tla+.jj` together with `OperatorStack` and `JunctionListContext`.
//!
//! tla-front's parser (`tla_front::parser`) produces an abstract syntax
//! tree; the formatter needs SANY's concrete tree instead (node kinds, the
//! `zero`/`one` heir arrays, token images, pre-comments and locations), and
//! TLC needs the order in which SANY creates its nodes: every token image is
//! interned when its node is created, and these tokens order strings and are
//! the fingerprints of model values ([`intern_tokens`]). This parser is only
//! run on modules tla-front has already accepted, so it does not report
//! syntax errors the way SANY does: it mirrors the lookahead decisions of
//! tla-front's parser (itself a port of the grammar) and fails with an
//! internal error if the input does not match. Keeping it separate leaves
//! tla-front's (performance-critical) parser untouched.

use crate::lexer::{StepTok, Tok, Token};
use crate::parser::{sany_operator, Assoc, Fix, Oper};
use crate::st_kinds::*;
use std::rc::Rc;

pub type NodeId = u32;

/// A `SyntaxTreeNode`.
#[derive(Clone, Debug)]
pub struct Node {
    pub kind: i32,
    pub image: Rc<str>,
    /// beginLine, beginColumn, endLine, endColumn (inclusive end column).
    pub loc: [i32; 4],
    pub zero: Option<Vec<NodeId>>,
    pub one: Option<Vec<NodeId>>,
    /// `getPreComments()`: the comments before the token (token nodes only).
    pub comments: Vec<String>,
}

/// The nodes of one parse tree.
#[derive(Clone, Debug, Default)]
pub struct Tree {
    pub nodes: Vec<Node>,
    pub root: NodeId,
}

impl Tree {
    pub fn node(&self, id: NodeId) -> &Node {
        &self.nodes[id as usize]
    }
    pub fn kind(&self, id: NodeId) -> i32 {
        self.node(id).kind
    }
    /// `getImage()`.
    pub fn image(&self, id: NodeId) -> &str {
        &self.node(id).image
    }
    /// `zero()` (`None` is Java's `null`).
    pub fn zero(&self, id: NodeId) -> Option<&[NodeId]> {
        self.node(id).zero.as_deref()
    }
    /// `one()`.
    pub fn one(&self, id: NodeId) -> Option<&[NodeId]> {
        self.node(id).one.as_deref()
    }
    pub fn comments(&self, id: NodeId) -> &[String] {
        &self.node(id).comments
    }
    pub fn begin_line(&self, id: NodeId) -> i32 {
        self.node(id).loc[0]
    }
    pub fn end_line(&self, id: NodeId) -> i32 {
        self.node(id).loc[2]
    }
    /// `heirs()`: zero followed by one.
    pub fn heirs(&self, id: NodeId) -> Vec<NodeId> {
        let n = self.node(id);
        let mut v = Vec::new();
        if let Some(z) = &n.zero {
            v.extend_from_slice(z);
        }
        if let Some(o) = &n.one {
            v.extend_from_slice(o);
        }
        v
    }
    /// `getHumanReadableImage()`.
    pub fn hri(&self, id: NodeId) -> String {
        let mut s = String::new();
        self.hri_into(id, &mut s);
        s
    }
    fn hri_into(&self, id: NodeId, s: &mut String) {
        let n = self.node(id);
        match &n.zero {
            Some(z) if !z.is_empty() => {
                for &c in z {
                    self.hri_into(c, s);
                }
                if let Some(o) = &n.one {
                    for &c in o {
                        self.hri_into(c, s);
                    }
                }
            }
            _ => {
                let img: &str = &n.image;
                if img.starts_with("N_")
                    || img.starts_with("Not a node")
                    || img.starts_with("Token")
                {
                    return;
                }
                s.push_str(img);
            }
        }
    }

    /// A textual dump of the tree (the format of the Java `DumpST` helper
    /// used by `scripts/compare_format.py --tree`).
    pub fn dump(&self) -> String {
        let mut s = String::new();
        self.dump_into(self.root, 0, &mut s);
        s
    }
    fn dump_into(&self, id: NodeId, d: usize, s: &mut String) {
        fn esc(x: &str) -> String {
            let mut b = String::new();
            for c in x.chars() {
                match c {
                    '\n' => b.push_str("\\n"),
                    '\r' => b.push_str("\\r"),
                    '\t' => b.push_str("\\t"),
                    '\\' => b.push_str("\\\\"),
                    '|' => b.push_str("\\|"),
                    c => b.push(c),
                }
            }
            b
        }
        let n = self.node(id);
        s.push_str(&" ".repeat(d));
        s.push_str(&format!(
            "{}|{}|{},{},{},{}|{}|{}",
            n.kind,
            esc(&n.image),
            n.loc[0],
            n.loc[1],
            n.loc[2],
            n.loc[3],
            n.zero
                .as_ref()
                .map_or("N".to_string(), |z| z.len().to_string()),
            n.one
                .as_ref()
                .map_or("N".to_string(), |z| z.len().to_string()),
        ));
        for c in &n.comments {
            s.push_str("|C:");
            s.push_str(&esc(c));
        }
        s.push('\n');
        if let Some(z) = &n.zero {
            for &c in z {
                self.dump_into(c, d + 1, s);
            }
        }
        if let Some(o) = &n.one {
            for &c in o {
                s.push_str(&" ".repeat(d + 1));
                s.push_str("ONE\n");
                self.dump_into(c, d + 1, s);
            }
        }
    }
}

// ------------------------------------------------------------ tokens

/// A token with its JavaCC kind and the comments (special tokens) before it.
#[derive(Clone, Debug)]
struct CTok {
    t: Token,
    kind: i32,
    comments: Vec<String>,
}

fn java_kind(t: &Token, first_module: &mut bool) -> i32 {
    match &t.tok {
        Tok::Ident(_) => IDENTIFIER,
        Tok::Number(_) => NUMBER_LITERAL,
        Tok::Str(_) => STRING_LITERAL,
        Tok::Kw(_) | Tok::Sym(_) => token_kind(&t.image).unwrap_or(IDENTIFIER),
        Tok::Step(k, _) => match k {
            StepTok::Numbered => PROOF_STEP_LEXEME,
            StepTok::Implicit => PROOF_IMPLICIT_STEP_LEXEME,
            StepTok::Dot => PROOF_STEP_DOT_LEXEME,
            StepTok::Bare => BARE_LEVEL_LEXEME,
            StepTok::Unnumbered => UNNUMBERED_STEP_LEXEME,
        },
        Tok::BeginModule => {
            if *first_module {
                *first_module = false;
                BM1
            } else {
                BM0
            }
        }
        Tok::Sep => SEPARATOR,
        Tok::End => END_MODULE,
        Tok::DefBreak => DEFBREAK,
        Tok::BandBor => {
            if t.image.ends_with("/\\") {
                BAND
            } else {
                BOR
            }
        }
        Tok::Eof => EOF,
    }
}

// ------------------------------------------------- operator helpers

const PREFIX_SYMS: &[&str] = &["~", "[]", "<>"];
const PREFIX_KWS: &[&str] = &["ENABLED", "UNCHANGED", "SUBSET", "UNION", "DOMAIN"];
const POSTFIX_SYMS: &[&str] = &["'", "^+", "^*", "^#"];

fn is_prefix(o: &Oper) -> bool {
    o.fix == Fix::Prefix
}
fn is_infix(o: &Oper) -> bool {
    matches!(o.fix, Fix::Infix | Fix::Nfix)
}
fn is_postfix(o: &Oper) -> bool {
    o.fix == Fix::Postfix
}
fn succ(l: &Oper, r: &Oper) -> bool {
    l.low > r.high
}
fn prec(l: &Oper, r: &Oper) -> bool {
    l.high < r.low
}
fn mixfix(o: &Oper) -> Option<Oper> {
    if is_prefix(o) {
        return Some(*o);
    }
    if o.id == "-" {
        return sany_operator("-.");
    }
    None
}
const VOID_OP: Oper = Oper {
    id: "$$_void",
    low: 0,
    high: 0,
    assoc: Assoc::None,
    fix: Fix::Infix,
};
fn fcn_op() -> Oper {
    sany_operator("[").expect("FcnOp")
}
fn is_infix_name(s: &str) -> bool {
    match sany_operator(s) {
        Some(o) => is_infix(&o) && o.id != ".",
        None => false,
    }
}
fn is_sym(t: &Token, s: &str) -> bool {
    matches!(&t.tok, Tok::Sym(x) if x == s)
}
fn is_kw(t: &Token, s: &str) -> bool {
    matches!(&t.tok, Tok::Kw(x) if *x == s)
}
fn is_ident(t: &Token) -> bool {
    matches!(&t.tok, Tok::Ident(_))
}
fn is_prefix_tok(t: &Token) -> bool {
    match &t.tok {
        Tok::Sym(s) => PREFIX_SYMS.contains(&s.as_str()),
        Tok::Kw(k) => PREFIX_KWS.contains(k),
        _ => false,
    }
}
fn is_ne_prefix_tok(t: &Token) -> bool {
    is_prefix_tok(t) || is_sym(t, "-.")
}
fn is_infix_tok(t: &Token) -> bool {
    matches!(&t.tok, Tok::Sym(s) if is_infix_name(s))
}
fn is_postfix_tok(t: &Token) -> bool {
    matches!(&t.tok, Tok::Sym(s) if POSTFIX_SYMS.contains(&s.as_str()))
}
fn is_any_op_tok(t: &Token) -> bool {
    is_ne_prefix_tok(t) || is_infix_tok(t) || is_postfix_tok(t)
}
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
fn op_name(t: &Token) -> String {
    match &t.tok {
        Tok::Sym(s) => s.clone(),
        Tok::Kw(k) => k.to_string(),
        _ => t.image.clone(),
    }
}
/// `Operators.getOperator(t.image)` for an operator token.
fn token_op(t: &Token) -> Option<Oper> {
    sany_operator(&op_name(t))
}

/// `reduceString`: the string literal with its escapes replaced.
fn reduce_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut it = s.chars();
    while let Some(c) = it.next() {
        if c == '\\' {
            match it.next() {
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('f') => out.push('\u{c}'),
                Some('t') => out.push('\t'),
                Some('"') => out.push('"'),
                _ => {}
            }
        } else {
            out.push(c);
        }
    }
    out
}

// ------------------------------------------------------------ parser

type R<T> = Result<T, String>;

#[derive(Clone)]
struct OsEl {
    node: Option<NodeId>,
    op: Option<Oper>,
}

const MAX_PROOF_DEPTH: i32 = 100;

struct P {
    toks: Vec<CTok>,
    pos: usize,
    tree: Tree,
    os: Vec<Vec<OsEl>>,
    jl: Vec<(u32, bool)>,
    last_op: Option<Oper>,
    proof_depth: i32,
    proof_levels: Vec<i32>,
    fairness_hook: Option<NodeId>,
    /// Intern the strings SANY interns while parsing (see [`intern_tokens`]).
    intern: bool,
    /// `SyntaxTreeConstants` has been initialized (the first non-terminal).
    st_constants: bool,
}

/// Parse the root module of `src` into SANY's syntax tree.
pub fn parse(src: &str) -> R<Tree> {
    let (toks, comments) = crate::lexer::tokenize_with_comments(src).map_err(|e| e.msg.clone())?;
    parse_tokens(toks, comments, false)
}

/// Intern the strings SANY's parser interns (`UniqueString.uniqueStringOf`)
/// while it parses the module whose tokens are `toks`, in SANY's order: the
/// image of every token it makes a syntax tree node of (`SyntaxTreeNode`'s
/// constructors), the string literals with their escapes replaced
/// (`reduceString`), the corrected proof step numbers, the mixfix names
/// `Operators.getMixfix` looks up during operator-precedence reductions
/// (`"=."`, `"\\in."`, ...), and the class initializers it triggers
/// (`SyntaxTreeConstants` at the first non-terminal node, `$$_void` at the
/// first `finalReduce`). The caller interns `TLAplusParser`'s own fields
/// ([`crate::intern_java::PARSER_INIT`]) first. Only called for modules
/// tla-front's parser accepted; an `Err` means this parser does not follow
/// the input (an internal error: the caller falls back to source order).
pub fn intern_tokens(toks: Vec<Token>) -> R<()> {
    let n = toks.len();
    parse_tokens(toks, vec![vec![]; n], true).map(|_| ())
}

fn parse_tokens(toks: Vec<Token>, comments: Vec<Vec<String>>, intern: bool) -> R<Tree> {
    let mut first = true;
    let mut ct = Vec::with_capacity(toks.len());
    let mut cit = comments.into_iter();
    for t in toks {
        let c = if matches!(t.tok, Tok::Eof) {
            vec![]
        } else {
            cit.next().unwrap_or_default()
        };
        let kind = java_kind(&t, &mut first);
        ct.push(CTok {
            t,
            kind,
            comments: c,
        });
    }
    let mut p = P {
        toks: ct,
        pos: 0,
        tree: Tree::default(),
        os: vec![],
        jl: vec![],
        last_op: None,
        proof_depth: -1,
        proof_levels: vec![-1; MAX_PROOF_DEPTH as usize],
        fairness_hook: None,
        intern,
        st_constants: false,
    };
    p.belch_def();
    let root = p.module()?;
    p.tree.root = root;
    Ok(p.tree)
}

impl P {
    // ------------------------------------------------------------ tokens

    fn tok(&self, n: usize) -> &Token {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].t
    }

    fn advance(&mut self) -> usize {
        let i = self.pos.min(self.toks.len() - 1);
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        i
    }

    fn err<T>(&self, what: &str) -> R<T> {
        let t = self.tok(0);
        Err(format!(
            "internal formatter parse error: expected {} at line {}, column {} (found \"{}\")",
            what, t.line, t.col, t.image
        ))
    }

    fn above(&self, col: u32) -> bool {
        match self.jl.last() {
            None => true,
            Some(&(c, _)) => c < col,
        }
    }

    // ------------------------------------------------------------ nodes

    fn add(&mut self, n: Node) -> NodeId {
        self.tree.nodes.push(n);
        (self.tree.nodes.len() - 1) as NodeId
    }

    /// `UniqueString.uniqueStringOf(s)` (when interning).
    #[inline]
    fn put(&self, s: &str) {
        if self.intern {
            crate::intern::intern(s);
        }
    }

    /// `Operators.getMixfix(o)`, which interns `o`'s name with a `.`
    /// appended unless `o` is a prefix operator.
    fn mixfix(&self, o: &Oper) -> Option<Oper> {
        if self.intern && !is_prefix(o) {
            crate::intern::intern(&format!("{}.", o.id));
        }
        mixfix(o)
    }

    /// `new SyntaxTreeNode(mn, kind, t)`.
    fn tok_node_kind(&mut self, kind: i32, i: usize) -> NodeId {
        self.put(&self.toks[i].t.image);
        let ct = &self.toks[i];
        let t = &ct.t;
        let n = Node {
            kind,
            image: Rc::from(t.image.as_str()),
            loc: [
                t.line as i32,
                t.col as i32,
                t.end_line as i32,
                t.end_col as i32 - 1,
            ],
            zero: Some(vec![]),
            one: Some(vec![]),
            comments: ct.comments.clone(),
        };
        self.add(n)
    }

    /// `new SyntaxTreeNode(mn, t)`.
    fn tok_node(&mut self, i: usize) -> NodeId {
        let k = self.toks[i].kind;
        self.tok_node_kind(k, i)
    }

    /// Consume the current token and make a token node of it.
    fn tn(&mut self) -> NodeId {
        let i = self.advance();
        self.tok_node(i)
    }

    fn expect_sym(&mut self, s: &str) -> R<NodeId> {
        if !is_sym(self.tok(0), s) {
            return self.err(s);
        }
        Ok(self.tn())
    }

    fn expect_kw(&mut self, s: &str) -> R<NodeId> {
        if !is_kw(self.tok(0), s) {
            return self.err(s);
        }
        Ok(self.tn())
    }

    /// `Identifier()`.
    fn identifier(&mut self) -> R<NodeId> {
        if !is_ident(self.tok(0)) {
            return self.err("identifier");
        }
        Ok(self.tn())
    }

    /// `isFieldNameToken(t)` -> `t.kind = IDENTIFIER`, then `Identifier()`.
    fn field_identifier(&mut self) -> R<NodeId> {
        if is_field_name_kw(self.tok(0)) {
            let i = self.advance();
            return Ok(self.tok_node_kind(IDENTIFIER, i));
        }
        self.identifier()
    }

    /// A node built from heirs (`SyntaxTreeNode(mn, kind, a[], b[])`),
    /// computing the location with `updateLocation`.
    fn mk(&mut self, kind: i32, zero: Option<Vec<NodeId>>, one: Option<Vec<NodeId>>) -> NodeId {
        if self.intern && !self.st_constants {
            // The first constructor reading `SyntaxNodeImage` initializes
            // SyntaxTreeConstants.
            self.st_constants = true;
            crate::intern::intern_all(crate::intern_java::ST_CONSTANTS);
        }
        let mut loc = [i32::MAX, i32::MAX, i32::MIN, i32::MIN];
        for list in [&zero, &one].into_iter().flatten() {
            for &c in list {
                let cl = self.tree.nodes[c as usize].loc;
                if cl[0] < loc[0] || (cl[0] == loc[0] && cl[1] < loc[1]) {
                    loc[0] = cl[0];
                    loc[1] = cl[1];
                }
                if cl[2] > loc[2] || (cl[2] == loc[2] && cl[3] > loc[3]) {
                    loc[2] = cl[2];
                    loc[3] = cl[3];
                }
            }
        }
        self.add(Node {
            kind,
            image: Rc::from(node_image(kind)),
            loc,
            zero,
            one,
            comments: vec![],
        })
    }

    fn mkz(&mut self, kind: i32, zero: Vec<NodeId>) -> NodeId {
        self.mk(kind, Some(zero), None)
    }

    /// `getLastHeirs()`: `null` when there are none.
    fn heirs(v: Vec<NodeId>) -> Option<Vec<NodeId>> {
        if v.is_empty() {
            None
        } else {
            Some(v)
        }
    }

    // -------------------------------------------------------- belchDEF

    fn belch_def(&mut self) {
        let n = self.toks.len();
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
            let next = &self.toks[(c + 1).min(n - 1)].t;
            let cur = &self.toks[c].t;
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
        let tk = |i: isize| &self.toks[i as usize].t;
        if is_sym(tk(t), ")") || is_sym(tk(t), "]") {
            let mut depth = 1;
            while let Some(p) = prev(t) {
                t = p;
                let open = is_sym(tk(t), "(") || is_sym(tk(t), "[");
                if open && depth == 1 {
                    break;
                }
                if open && depth > 1 {
                    depth -= 1;
                }
                if is_sym(tk(t), ")") || is_sym(tk(t), "]") {
                    depth += 1;
                }
            }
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
        if ti > 0 && matches!(self.toks[ti - 1].t.tok, Tok::DefBreak) {
            return;
        }
        let base = &self.toks[ti].t;
        let db = Token {
            tok: Tok::DefBreak,
            line: base.line,
            col: base.col,
            end_line: base.end_line,
            end_col: base.end_col,
            image: "Beginning of definition".into(),
        };
        self.toks.insert(
            ti,
            CTok {
                t: db,
                kind: DEFBREAK,
                comments: vec![],
            },
        );
    }

    // ---------------------------------------------------------- modules

    fn module(&mut self) -> R<NodeId> {
        // BeginModule
        if !matches!(self.tok(0).tok, Tok::BeginModule) {
            return self.err("---- MODULE");
        }
        let bm = self.tn();
        let name = self.field_identifier()?;
        if !matches!(self.tok(0).tok, Tok::Sep) {
            return self.err("----");
        }
        let sep = self.tn();
        let begin = self.mkz(N_BeginModule, vec![bm, name, sep]);
        // Extends
        let mut ext = vec![];
        if is_kw(self.tok(0), "EXTENDS") {
            ext.push(self.tn());
            ext.push(self.field_identifier()?);
            while is_sym(self.tok(0), ",") {
                ext.push(self.tn());
                ext.push(self.field_identifier()?);
            }
        }
        let extends = self.mk(N_Extends, Self::heirs(ext), None);
        let body = self.body()?;
        if !matches!(self.tok(0).tok, Tok::End) {
            return self.err("====");
        }
        let e = self.tn();
        let end = self.mkz(N_EndModule, vec![e]);
        Ok(self.mkz(N_Module, vec![begin, extends, body, end]))
    }

    fn body(&mut self) -> R<NodeId> {
        let mut v = vec![];
        loop {
            let t0 = self.tok(0).clone();
            let t1 = self.tok(1).clone();
            let tn = match &t0.tok {
                Tok::Sep => self.tn(),
                Tok::Kw("VARIABLE") => self.variable_declaration()?,
                Tok::Kw("CONSTANT") => self.param_declaration()?,
                Tok::DefBreak => self.operator_or_function_definition()?,
                Tok::Kw("LOCAL") if matches!(t1.tok, Tok::DefBreak) => {
                    self.operator_or_function_definition()?
                }
                Tok::Kw("RECURSIVE") => self.recursive()?,
                Tok::Kw("INSTANCE") => self.instance()?,
                Tok::Kw("LOCAL") if is_kw(&t1, "INSTANCE") => self.instance()?,
                Tok::Kw("ASSUME") | Tok::Kw("ASSUMPTION") => self.assumption()?,
                Tok::Kw("THEOREM") | Tok::Kw("PROPOSITION") => self.theorem()?,
                Tok::BeginModule => {
                    let m = self.module()?;
                    self.belch_def();
                    m
                }
                Tok::Kw("USE") if !is_kw(&t1, "ONLY") => self.use_or_hide_or_by()?,
                Tok::Kw("HIDE") => self.use_or_hide_or_by()?,
                _ => break,
            };
            v.push(tn);
        }
        Ok(self.mk(N_Body, Self::heirs(v), None))
    }

    fn variable_declaration(&mut self) -> R<NodeId> {
        let kw = self.tn();
        let mut v = vec![self.identifier()?];
        while is_sym(self.tok(0), ",") {
            v.push(self.tn());
            v.push(self.identifier()?);
        }
        Ok(self.mk(N_VariableDeclaration, Some(vec![kw]), Self::heirs(v)))
    }

    fn param_declaration(&mut self) -> R<NodeId> {
        let c = self.tn();
        let cons = self.mkz(N_ConsDecl, vec![c]);
        let mut v = vec![cons, self.constant_declaration_items()?];
        while is_sym(self.tok(0), ",") {
            v.push(self.tn());
            v.push(self.constant_declaration_items()?);
        }
        Ok(self.mk(N_ParamDeclaration, Self::heirs(v), None))
    }

    fn recursive(&mut self) -> R<NodeId> {
        let mut v = vec![self.expect_kw("RECURSIVE")?];
        v.push(self.constant_declaration_items()?);
        while is_sym(self.tok(0), ",") {
            v.push(self.tn());
            v.push(self.constant_declaration_items()?);
        }
        Ok(self.mk(N_Recursive, Self::heirs(v), None))
    }

    fn constant_declaration_items(&mut self) -> R<NodeId> {
        let t = self.tok(0).clone();
        let mut v = vec![];
        let kind;
        if is_ident(&t) {
            v.push(self.tn());
            kind = N_IdentDecl;
            if is_sym(self.tok(0), "(") && is_sym(self.tok(1), "_") {
                v.push(self.tn());
                v.push(self.expect_sym("_")?);
                while is_sym(self.tok(0), ",") {
                    v.push(self.tn());
                    v.push(self.expect_sym("_")?);
                }
                v.push(self.expect_sym(")")?);
            }
        } else if is_ne_prefix_tok(&t) {
            let i = self.advance();
            self.last_op = token_op(&t);
            v.push(self.tok_node_kind(N_NonExpPrefixOp, i));
            kind = N_PrefixDecl;
            v.push(self.expect_sym("_")?);
        } else if is_sym(&t, "_") {
            let us = self.advance();
            let o = self.tok(0).clone();
            if is_infix_tok(&o) {
                let op = self.infix_op();
                kind = N_InfixDecl;
                v.push(self.tok_node(us));
                v.push(op);
                v.push(self.expect_sym("_")?);
            } else if is_postfix_tok(&o) {
                let op = self.postfix_op();
                kind = N_PostfixDecl;
                v.push(self.tok_node(us));
                v.push(op);
            } else {
                return self.err("infix or postfix operator");
            }
        } else {
            return self.err("Identifier, _ or prefix op");
        }
        Ok(self.mk(kind, Self::heirs(v), None))
    }

    /// `PrefixOp()`, `NonExpPrefixOp()`, `InfixOp()`, `PostfixOp()`.
    fn prefix_op(&mut self) -> NodeId {
        let t = self.tok(0).clone();
        self.last_op = token_op(&t);
        let i = self.advance();
        self.tok_node_kind(N_PrefixOp, i)
    }
    fn non_exp_prefix_op(&mut self) -> NodeId {
        let t = self.tok(0).clone();
        self.last_op = token_op(&t);
        let i = self.advance();
        self.tok_node_kind(N_NonExpPrefixOp, i)
    }
    fn infix_op(&mut self) -> NodeId {
        let t = self.tok(0).clone();
        self.last_op = token_op(&t);
        let i = self.advance();
        self.tok_node_kind(N_InfixOp, i)
    }
    fn postfix_op(&mut self) -> NodeId {
        let t = self.tok(0).clone();
        self.last_op = token_op(&t);
        let i = self.advance();
        self.tok_node_kind(N_PostfixOp, i)
    }

    fn operator_or_function_definition(&mut self) -> R<NodeId> {
        let mut zn = None;
        if is_kw(self.tok(0), "LOCAL") {
            zn = Some(vec![self.tn()]);
        }
        if !matches!(self.tok(0).tok, Tok::DefBreak) {
            return self.err("definition");
        }
        self.advance();
        let t0 = self.tok(0).clone();
        let t1 = self.tok(1).clone();
        let mut v = vec![];
        let kind;
        if is_ident(&t0) && is_sym(&t1, "[") {
            v.push(self.tn());
            kind = N_FunctionDefinition;
            v.push(self.tn());
            v.push(self.quant_bound()?);
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                v.push(self.quant_bound()?);
            }
            v.push(self.expect_sym("]")?);
            v.push(self.def_tok()?);
            v.push(self.expression()?);
        } else if is_ident(&t0) && is_postfix_tok(&t1) {
            let a = self.tn();
            let i = self.advance();
            let o = self.tok_node(i);
            v.push(self.mkz(N_PostfixLHS, vec![a, o]));
            v.push(self.def_tok()?);
            kind = N_OperatorDefinition;
            v.push(self.expression()?);
        } else if is_ident(&t0) && is_infix_tok(&t1) {
            let a = self.tn();
            let i = self.advance();
            let o = self.tok_node(i);
            let b = self.identifier()?;
            v.push(self.mkz(N_InfixLHS, vec![a, o, b]));
            v.push(self.def_tok()?);
            kind = N_OperatorDefinition;
            v.push(self.expression()?);
        } else if is_ident(&t0) && (is_sym(&t1, "(") || is_sym(&t1, "==")) {
            v.push(self.ident_lhs()?);
            v.push(self.def_tok()?);
            if is_kw(self.tok(0), "INSTANCE") {
                v.push(self.instantiation()?);
                kind = N_ModuleDefinition;
            } else {
                v.push(self.expression()?);
                kind = N_OperatorDefinition;
            }
        } else {
            if !is_ne_prefix_tok(&t0) {
                return self.err("definition LHS");
            }
            let i = self.advance();
            let o = self.tok_node(i);
            let a = self.identifier()?;
            v.push(self.mkz(N_PrefixLHS, vec![o, a]));
            v.push(self.def_tok()?);
            kind = N_OperatorDefinition;
            v.push(self.expression()?);
        }
        Ok(self.mk(kind, zn, Self::heirs(v)))
    }

    /// `t = <DEF> { belchDEF(); addHeir(...) }`: consume `==`, then look
    /// for the next definition.
    fn def_tok(&mut self) -> R<NodeId> {
        if !is_sym(self.tok(0), "==") {
            return self.err("==");
        }
        let d = self.tn();
        self.belch_def();
        Ok(d)
    }

    fn ident_lhs(&mut self) -> R<NodeId> {
        let mut v = vec![self.identifier()?];
        if is_sym(self.tok(0), "(") {
            v.push(self.tn());
            v.push(self.ident_or_some_fix_decl()?);
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                v.push(self.ident_or_some_fix_decl()?);
            }
            v.push(self.expect_sym(")")?);
        }
        Ok(self.mk(N_IdentLHS, Self::heirs(v), None))
    }

    fn ident_or_some_fix_decl(&mut self) -> R<NodeId> {
        if is_ident(self.tok(0)) {
            self.ident_decl()
        } else {
            self.some_fix_decl()
        }
    }

    fn ident_decl(&mut self) -> R<NodeId> {
        let mut v = vec![self.identifier()?];
        if is_sym(self.tok(0), "(") {
            v.push(self.tn());
            v.push(self.expect_sym("_")?);
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                v.push(self.expect_sym("_")?);
            }
            v.push(self.expect_sym(")")?);
        }
        Ok(self.mk(N_IdentDecl, Self::heirs(v), None))
    }

    fn some_fix_decl(&mut self) -> R<NodeId> {
        let t = self.tok(0).clone();
        if is_ne_prefix_tok(&t) {
            let op = self.non_exp_prefix_op();
            let us = self.expect_sym("_")?;
            return Ok(self.mkz(N_PrefixDecl, vec![op, us]));
        }
        if is_sym(&t, "_") {
            let us = self.advance();
            let o = self.tok(0).clone();
            if is_infix_tok(&o) {
                let op = self.infix_op();
                let a = self.tok_node(us);
                let b = self.expect_sym("_")?;
                return Ok(self.mkz(N_InfixDecl, vec![a, op, b]));
            }
            if is_postfix_tok(&o) {
                let op = self.postfix_op();
                let a = self.tok_node(us);
                return Ok(self.mkz(N_PostfixDecl, vec![a, op]));
            }
        }
        self.err("operator declaration")
    }

    fn instance(&mut self) -> R<NodeId> {
        let mut zn = None;
        if is_kw(self.tok(0), "LOCAL") {
            zn = Some(vec![self.tn()]);
        }
        let i = self.instantiation()?;
        Ok(self.mk(N_Instance, zn, Some(vec![i])))
    }

    fn instantiation(&mut self) -> R<NodeId> {
        let mut v = vec![self.expect_kw("INSTANCE")?];
        v.push(self.field_identifier()?);
        if is_kw(self.tok(0), "WITH") {
            v.push(self.tn());
            v.push(self.substitution()?);
            while is_sym(self.tok(0), ",") && is_sym(self.tok(2), "<-") {
                v.push(self.tn());
                v.push(self.substitution()?);
            }
        }
        Ok(self.mk(N_NonLocalInstance, Self::heirs(v), None))
    }

    fn substitution(&mut self) -> R<NodeId> {
        let t = self.tok(0).clone();
        let a = if is_ident(&t) {
            self.tn()
        } else if is_ne_prefix_tok(&t) {
            self.non_exp_prefix_op()
        } else if is_infix_tok(&t) {
            self.infix_op()
        } else if is_postfix_tok(&t) {
            self.postfix_op()
        } else {
            return self.err("substitution");
        };
        let arrow = self.expect_sym("<-")?;
        let e = self.op_or_expr()?;
        Ok(self.mkz(N_Substitution, vec![a, arrow, e]))
    }

    fn assumption(&mut self) -> R<NodeId> {
        let mut v = vec![self.tn()];
        let named = match &self.tok(0).tok {
            Tok::DefBreak => is_ident(self.tok(1)),
            Tok::Ident(_) => is_sym(self.tok(1), "=="),
            _ => false,
        };
        if named {
            if matches!(self.tok(0).tok, Tok::DefBreak) {
                self.advance();
            }
            v.push(self.identifier()?);
            v.push(self.expect_sym("==")?);
        }
        self.belch_def();
        v.push(self.expression()?);
        Ok(self.mk(N_Assumption, None, Self::heirs(v)))
    }

    // ----------------------------------------------------------- proofs

    fn is_assume_tok(t: &Token) -> bool {
        is_kw(t, "ASSUME") || is_kw(t, "[]ASSUME")
    }

    fn theorem(&mut self) -> R<NodeId> {
        let mut v = vec![self.tn()];
        if is_ident(self.tok(0)) && is_sym(self.tok(1), "==") {
            v.push(self.tn());
            v.push(self.tn());
        }
        self.belch_def();
        if Self::is_assume_tok(self.tok(0)) {
            v.push(self.assume_prove()?);
        } else {
            v.push(self.expression()?);
        }
        if self.begins_proof(0) {
            v.push(self.proof()?);
        }
        Ok(self.mk(N_Theorem, Self::heirs(v), None))
    }

    fn assume_prove(&mut self) -> R<NodeId> {
        let mut v = vec![];
        if is_ident(self.tok(0)) {
            let id = self.tn();
            let pre = self.mkz(N_IdPrefix, vec![]);
            v.push(self.mkz(N_GeneralId, vec![pre, id]));
            v.push(self.expect_sym("::")?);
            v.push(self.assume_prove()?);
            return Ok(self.mk(N_Label, Self::heirs(v), None));
        }
        if !Self::is_assume_tok(self.tok(0)) {
            return self.err("ASSUME");
        }
        v.push(self.tn());
        loop {
            let a = if Self::is_assume_tok(self.tok(0))
                || (is_sym(self.tok(1), "::") && Self::is_assume_tok(self.tok(2)))
            {
                self.assume_prove()?
            } else if matches!(
                self.tok(0).tok,
                Tok::Kw("NEW" | "CONSTANT" | "VARIABLE" | "STATE" | "ACTION" | "TEMPORAL")
            ) {
                self.new_symb()?
            } else {
                self.expression()?
            };
            v.push(a);
            if is_sym(self.tok(0), ",") {
                v.push(self.tn());
            } else {
                break;
            }
        }
        if !(is_kw(self.tok(0), "PROVE") || is_kw(self.tok(0), "[]PROVE")) {
            return self.err("PROVE");
        }
        v.push(self.tn());
        v.push(self.expression()?);
        Ok(self.mk(N_AssumeProve, Self::heirs(v), None))
    }

    fn new_symb(&mut self) -> R<NodeId> {
        let mut v = vec![];
        let new = is_kw(self.tok(0), "NEW");
        let k = if new {
            self.tok(1).clone()
        } else {
            self.tok(0).clone()
        };
        if is_kw(&k, "VARIABLE") {
            if new {
                v.push(self.tn());
            }
            v.push(self.tn());
            let id = self.identifier()?;
            v.push(self.mkz(N_IdentDecl, vec![id]));
        } else if matches!(k.tok, Tok::Kw("STATE" | "ACTION" | "TEMPORAL")) {
            if new {
                v.push(self.tn());
            }
            v.push(self.tn());
            v.push(self.ident_or_some_fix_decl()?);
        } else {
            if new {
                v.push(self.tn());
                if is_kw(self.tok(0), "CONSTANT") {
                    v.push(self.tn());
                }
            } else {
                v.push(self.expect_kw("CONSTANT")?);
            }
            if is_ident(self.tok(0)) {
                v.push(self.ident_decl()?);
                if is_sym(self.tok(0), "\\in") {
                    v.push(self.tn());
                    v.push(self.expression()?);
                }
            } else {
                v.push(self.some_fix_decl()?);
            }
        }
        Ok(self.mk(N_NewSymb, Self::heirs(v), None))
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

    fn correct_level(&mut self, img: &str) {
        let tok_level = Self::level_of_step(img);
        let last_level = if self.proof_depth > 0 {
            self.proof_levels[(self.proof_depth - 1) as usize]
        } else {
            -1
        };
        let d = self.proof_depth as usize;
        match tok_level {
            -1 | -2 => {
                if self.proof_levels[d] < 0 {
                    self.proof_levels[d] = last_level + 1;
                }
            }
            _ => {
                if self.proof_levels[d] < 0 {
                    self.proof_levels[d] = tok_level;
                }
            }
        }
    }

    fn proof(&mut self) -> R<NodeId> {
        self.proof_depth += 1;
        if self.proof_depth >= MAX_PROOF_DEPTH {
            return self.err("proof (nested too deep)");
        }
        self.proof_levels[self.proof_depth as usize] = -1;
        let tn;
        if is_kw(self.tok(0), "BY") || is_kw(self.tok(1), "BY") {
            tn = self.use_or_hide_or_by()?;
        } else if (is_kw(self.tok(0), "PROOF")
            && matches!(self.tok(1).tok, Tok::Kw("OBVIOUS" | "OMITTED")))
            || matches!(self.tok(0).tok, Tok::Kw("OBVIOUS" | "OMITTED"))
        {
            let mut sn = vec![];
            if is_kw(self.tok(0), "PROOF") {
                sn.push(self.tn());
            }
            sn.push(self.tn());
            tn = self.mkz(N_TerminalProof, sn);
        } else {
            let mut v = vec![];
            if is_kw(self.tok(0), "PROOF") && matches!(self.tok(1).tok, Tok::Step(..)) {
                v.push(self.tn());
            }
            while !is_kw(self.tok(1), "QED") {
                v.push(self.step()?);
            }
            v.push(self.qed_step()?);
            tn = self.mk(N_Proof, Self::heirs(v), None);
        }
        if self.proof_depth < 0 {
            return self.err("proof");
        }
        self.proof_depth -= 1;
        Ok(tn)
    }

    /// `StepStartToken()` with the level check and the corrected image.
    fn step_start(&mut self) -> R<NodeId> {
        let t = self.tok(0).clone();
        let (kind, img) = match &t.tok {
            Tok::Step(k, img) => (*k, img.clone()),
            _ => return self.err("step number"),
        };
        let i = self.advance();
        let n = self.tok_node(i);
        self.correct_level(&img);
        if matches!(kind, StepTok::Implicit | StepTok::Numbered | StepTok::Dot) {
            let c = self.corrected_step_num(&img);
            self.put(&c);
            self.tree.nodes[n as usize].image = Rc::from(c.as_str());
        }
        Ok(n)
    }

    fn qed_step(&mut self) -> R<NodeId> {
        let mut v = vec![self.step_start()?];
        let q = self.expect_kw("QED")?;
        v.push(self.mkz(N_QEDStep, vec![q]));
        if self.begins_proof(0) {
            v.push(self.proof()?);
        }
        Ok(self.mk(N_ProofStep, Self::heirs(v), None))
    }

    fn step(&mut self) -> R<NodeId> {
        let mut v = vec![self.step_start()?];
        let t0 = self.tok(0).clone();
        let tn = if is_kw(&t0, "USE") || is_kw(&t0, "HIDE") {
            self.use_or_hide_or_by()?
        } else if is_kw(&t0, "INSTANCE") {
            self.instantiation()?
        } else if matches!(t0.tok, Tok::DefBreak) || is_kw(&t0, "DEFINE") {
            let mut d = vec![];
            if is_kw(&t0, "DEFINE") {
                d.push(self.tn());
            }
            loop {
                let ok = matches!(self.tok(0).tok, Tok::DefBreak)
                    || (is_kw(self.tok(0), "LOCAL") && matches!(self.tok(1).tok, Tok::DefBreak));
                if !ok {
                    break;
                }
                d.push(self.operator_or_function_definition()?);
            }
            self.mk(N_DefStep, Self::heirs(d), None)
        } else if is_kw(&t0, "HAVE") {
            let h = self.tn();
            let e = self.expression()?;
            self.mkz(N_HaveStep, vec![h, e])
        } else if is_kw(&t0, "TAKE") {
            let mut d = vec![self.tn()];
            let bounded = is_sym(self.tok(0), "<<") || self.ident_list_then(|t| is_sym(t, "\\in"));
            if bounded {
                d.push(self.quant_bound()?);
                while is_sym(self.tok(0), ",") {
                    d.push(self.tn());
                    d.push(self.quant_bound()?);
                }
            } else {
                d.push(self.identifier()?);
                while is_sym(self.tok(0), ",") {
                    d.push(self.tn());
                    d.push(self.identifier()?);
                }
            }
            self.mk(N_TakeStep, Self::heirs(d), None)
        } else if is_kw(&t0, "WITNESS") {
            let mut d = vec![self.tn(), self.expression()?];
            while is_sym(self.tok(0), ",") {
                d.push(self.tn());
                d.push(self.expression()?);
            }
            self.mk(N_WitnessStep, Self::heirs(d), None)
        } else if is_kw(&t0, "PICK") {
            let mut d = vec![self.tn()];
            if self.ident_list_then(|t| is_sym(t, ":")) {
                d.push(self.identifier()?);
                while is_sym(self.tok(0), ",") {
                    d.push(self.tn());
                    d.push(self.identifier()?);
                }
            } else {
                d.push(self.quant_bound()?);
                while is_sym(self.tok(0), ",") {
                    d.push(self.tn());
                    d.push(self.quant_bound()?);
                }
            }
            d.push(self.expect_sym(":")?);
            d.push(self.expression()?);
            self.mk(N_PickStep, Self::heirs(d), None)
        } else if is_kw(&t0, "CASE") {
            let c = self.tn();
            let e = self.expression()?;
            self.mkz(N_CaseStep, vec![c, e])
        } else {
            let mut d = vec![];
            if is_kw(&t0, "SUFFICES") {
                d.push(self.tn());
            }
            if Self::is_assume_tok(self.tok(0)) {
                d.push(self.assume_prove()?);
            } else {
                d.push(self.expression()?);
            }
            self.mk(N_AssertStep, Self::heirs(d), None)
        };
        v.push(tn);
        if self.begins_proof(0) {
            v.push(self.proof()?);
        }
        Ok(self.mk(N_ProofStep, Self::heirs(v), None))
    }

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

    fn use_or_hide_or_by(&mut self) -> R<NodeId> {
        let mut v = vec![];
        let mut kind = N_UseOrHide;
        if is_kw(self.tok(0), "PROOF") || is_kw(self.tok(0), "BY") {
            if is_kw(self.tok(0), "PROOF") {
                v.push(self.tn());
            }
            v.push(self.expect_kw("BY")?);
            kind = N_TerminalProof;
            if is_kw(self.tok(0), "ONLY") {
                v.push(self.tn());
            }
        } else if is_kw(self.tok(0), "USE") {
            v.push(self.tn());
            if is_kw(self.tok(0), "ONLY") {
                v.push(self.tn());
            }
        } else {
            v.push(self.expect_kw("HIDE")?);
        }
        if is_kw(self.tok(0), "MODULE") || self.can_start_expression(self.tok(0)) {
            self.fact(&mut v)?;
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                self.fact(&mut v)?;
            }
        }
        if is_kw(self.tok(0), "DEF") {
            v.push(self.tn());
            self.fact(&mut v)?;
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                self.fact(&mut v)?;
            }
        }
        Ok(self.mk(kind, Self::heirs(v), None))
    }

    fn fact(&mut self, v: &mut Vec<NodeId>) -> R<()> {
        if is_kw(self.tok(0), "MODULE") {
            v.push(self.tn());
            v.push(self.identifier()?);
            return Ok(());
        }
        v.push(self.expression()?);
        Ok(())
    }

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

    fn stack(&mut self) -> &mut Vec<OsEl> {
        self.os.last_mut().expect("operator stack")
    }

    fn push(&mut self, node: Option<NodeId>, op: Option<Oper>) {
        self.stack().push(OsEl { node, op });
    }

    /// `pushOnStack(node, lastOp)` and `reduceStack()` unless the stack has
    /// one element.
    fn push_op_and_reduce(&mut self, node: NodeId, op: Option<Oper>) -> R<()> {
        self.push(Some(node), op);
        if self.stack().len() != 1 {
            self.reduce_stack()?;
        }
        Ok(())
    }

    /// `N_Gen*Op` node: `[N_IdPrefix(null), op]`.
    fn gen_op(&mut self, kind: i32, op: NodeId) -> NodeId {
        let pre = self.mk(N_IdPrefix, None, None);
        self.mkz(kind, vec![pre, op])
    }

    fn expression(&mut self) -> R<NodeId> {
        self.os.push(vec![]);
        let r = self.expression_body();
        self.os.pop();
        r
    }

    fn expression_body(&mut self) -> R<NodeId> {
        self.prefix_ops()?;
        let t = self.tok(0).clone();
        if is_open_start(&t) && self.above(t.col) {
            let e = self.open_expression()?;
            self.push(Some(e), None);
        } else if self.above(t.col) {
            self.extendable_expr()?;
        } else {
            return self.err("expression");
        }
        self.final_reduce()
    }

    /// `( PrefixOp() | InfixOp() /* "-" */ )*` of Expression/ExtendableExpr.
    fn prefix_ops(&mut self) -> R<()> {
        loop {
            let t = self.tok(0).clone();
            if (is_prefix_tok(&t) || is_sym(&t, "-")) && self.above(t.col) {
                let (op, kind) = if is_sym(&t, "-") {
                    (self.infix_op(), N_GenInfixOp)
                } else {
                    (self.prefix_op(), N_GenPrefixOp)
                };
                let g = self.gen_op(kind, op);
                let lo = self.last_op;
                self.push_op_and_reduce(g, lo)?;
            } else {
                return Ok(());
            }
        }
    }

    fn final_reduce(&mut self) -> R<NodeId> {
        self.put(VOID_OP.id);
        self.push(None, Some(VOID_OP));
        self.reduce_stack()?;
        let st = self.os.last().unwrap();
        if st.len() == 2 {
            if let Some(n) = st[0].node {
                return Ok(n);
            }
        }
        self.err("well-formed expression")
    }

    fn reduce_stack(&mut self) -> R<()> {
        loop {
            let st = self.os.last().unwrap();
            let n = st.len() - 1;
            let o_r = match st[n].op {
                Some(o) => o,
                None => break,
            };
            if is_postfix(&o_r) {
                if n == 0 {
                    return self.err("operand of postfix operator");
                }
                if let Some(o_l) = st[n - 1].op {
                    if is_infix(&o_l) || is_prefix(&o_l) {
                        return self.err("postfix operator placement");
                    }
                    self.reduce_postfix(n - 1);
                } else if n > 1 {
                    if let Some(o_l) = st[n - 2].op {
                        if succ(&o_l, &o_r) {
                            if is_infix(&o_l) {
                                self.reduce_infix(o_l);
                            } else {
                                self.reduce_prefix();
                            }
                        } else if !prec(&o_l, &o_r) {
                            return self.err("operator precedence");
                        } else {
                            break;
                        }
                    } else {
                        return self.err("operator between expressions");
                    }
                } else {
                    break;
                }
            } else if is_prefix(&o_r) {
                if n == 0 {
                    break;
                }
                match st[n - 1].op {
                    Some(o_l) => {
                        if is_postfix(&o_l) {
                            return self.err("prefix operator placement");
                        }
                        break;
                    }
                    None => return self.err("prefix operator placement"),
                }
            } else {
                if n == 0 {
                    if self.mixfix(&o_r).is_none() {
                        return self.err("infix operator operand");
                    }
                    break;
                }
                if let Some(o_l) = st[n - 1].op {
                    if is_infix(&o_l) || is_prefix(&o_l) {
                        match self.mixfix(&o_r) {
                            None => return self.err("infix operator operand"),
                            Some(mix_r) => {
                                if succ(&o_l, &mix_r) || (o_l == mix_r && o_l.assoc == Assoc::Left)
                                {
                                    return self.err("operator precedence");
                                }
                            }
                        }
                    } else {
                        self.reduce_postfix(n - 1);
                    }
                } else if n > 1 {
                    if let Some(o_l0) = st[n - 2].op {
                        let mut o_l = o_l0;
                        if let Some(mix_l) = self.mixfix(&o_l) {
                            if n == 2 || st[n - 3].op.is_some() {
                                o_l = mix_l;
                            }
                        }
                        if succ(&o_l, &o_r) || (o_l == o_r && o_l.assoc == Assoc::Left) {
                            if is_infix(&o_l) {
                                self.reduce_infix(o_l);
                            } else if is_prefix(&o_l) {
                                self.reduce_prefix();
                            } else {
                                return self.err("operator combination");
                            }
                        } else if !(prec(&o_l, &o_r) || (o_l == o_r && o_l.assoc == Assoc::Right)) {
                            return self.err("operator precedence");
                        } else {
                            break;
                        }
                    } else {
                        return self.err("operator between expressions");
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

    fn reduce_infix(&mut self, op: Oper) {
        let st = self.os.last().unwrap();
        let n = st.len() - 1;
        if n < 3 {
            return;
        }
        let op_node = st[n - 2].node.unwrap();
        let left = st[n - 3].node.unwrap();
        let right = st[n - 1].node.unwrap();
        let node = if op.fix == Fix::Nfix && self.tree.kind(left) == N_Times {
            let mut c = self.tree.heirs(left);
            c.push(op_node);
            c.push(right);
            self.mkz(N_Times, c)
        } else if op.fix == Fix::Nfix {
            self.mkz(N_Times, vec![left, op_node, right])
        } else {
            self.mkz(N_InfixExpr, vec![left, op_node, right])
        };
        let st = self.os.last_mut().unwrap();
        st.remove(n - 1);
        st.remove(n - 2);
        st[n - 3] = OsEl {
            node: Some(node),
            op: None,
        };
    }

    fn reduce_prefix(&mut self) {
        let st = self.os.last().unwrap();
        let n = st.len() - 1;
        if n < 2 {
            return;
        }
        let a = st[n - 2].node.unwrap();
        let b = st[n - 1].node.unwrap();
        let node = self.mkz(N_PrefixExpr, vec![a, b]);
        let st = self.os.last_mut().unwrap();
        st.remove(n - 1);
        st[n - 2] = OsEl {
            node: Some(node),
            op: None,
        };
    }

    /// `reducePostfix` of the operator at index `i` with the operand at `i - 1`.
    fn reduce_postfix(&mut self, i: usize) {
        if i < 1 {
            return;
        }
        let st = self.os.last().unwrap();
        let op = st[i].op;
        let op_node = st[i].node.unwrap();
        let e = st[i - 1].node.unwrap();
        let node = if op.map(|o| o.id) != Some(fcn_op().id) {
            self.mkz(N_PostfixExpr, vec![e, op_node])
        } else {
            let h = self.tree.heirs(op_node);
            self.mk(N_FcnAppl, Some(vec![e]), Some(h))
        };
        let st = self.os.last_mut().unwrap();
        st.remove(i);
        st[i - 1] = OsEl {
            node: Some(node),
            op: None,
        };
    }

    fn reduce_record(&mut self, middle: NodeId, right: NodeId) -> R<()> {
        let len = self.stack().len();
        if len == 0 {
            return self.err("record left-hand side");
        }
        let mut index = len - 1;
        let el = self.stack()[index].clone();
        if let Some(o) = el.op {
            let below_is_expr = index >= 1 && self.stack()[index - 1].op.is_none();
            if is_postfix(&o) && below_is_expr {
                self.reduce_postfix(index);
                index -= 1;
            } else {
                return self.err("record left-hand side");
            }
        }
        let left = self.stack()[index].node.unwrap();
        let rcd = self.mkz(N_RecordComponent, vec![left, middle, right]);
        self.stack()[index] = OsEl {
            node: Some(rcd),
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
                    Some(o) => is_prefix(&o) || is_infix(&o),
                    None => false,
                },
            },
        }
    }

    /// `ExtendableExpr()`; the Java production calls itself after an infix
    /// operator (a tail call), here a loop.
    fn extendable_expr(&mut self) -> R<()> {
        while self.extendable_expr_step()? {}
        Ok(())
    }

    fn extendable_expr_step(&mut self) -> R<bool> {
        let t = self.tok(0).clone();
        if bullet_kind(&t).is_some() && self.pre_in_empty_top() {
            let e = self.junctions()?;
            self.push(Some(e), None);
        } else if is_sym(&t, "(")
            || is_sym(&t, "{")
            || is_sym(&t, "[")
            || is_sym(&t, "<<")
            || is_kw(&t, "WF_")
            || is_kw(&t, "SF_")
        {
            let e = self.parentheses_expression()?;
            self.push(Some(e), None);
        } else {
            let e = self.primitive_exp()?;
            self.push(Some(e), None);
        }
        loop {
            let t = self.tok(0).clone();
            if is_postfix_tok(&t) && self.above(t.col) {
                let op = self.postfix_op();
                let g = self.gen_op(N_GenPostfixOp, op);
                let lo = self.last_op;
                self.push_op_and_reduce(g, lo)?;
            } else if is_sym(&t, ".") && self.above(t.col) {
                let dot = self.tn();
                let n = self.tok(0).clone();
                if !self.above(n.col) {
                    return self.err("field name");
                }
                let f = self.field_identifier()?;
                self.reduce_record(dot, f)?;
            } else if is_sym(&t, "[") && self.above(t.col) {
                let tn = self.sbracket_cases()?;
                if self.tree.kind(tn) == N_FcnAppl {
                    let lo = self.last_op;
                    self.push_op_and_reduce(tn, lo)?;
                } else {
                    self.push(Some(tn), None);
                }
            } else {
                break;
            }
        }
        let t = self.tok(0).clone();
        if is_infix_tok(&t) && self.above(t.col) {
            let op = self.infix_op();
            let g = self.gen_op(N_GenInfixOp, op);
            let lo = self.last_op;
            self.push_op_and_reduce(g, lo)?;
            self.prefix_ops()?;
            let t = self.tok(0).clone();
            if is_open_start(&t) && self.above(t.col) {
                let e = self.open_expression()?;
                self.push(Some(e), None);
            } else if self.above(t.col) {
                return Ok(true);
            } else {
                return self.err("expression");
            }
        } else if is_sym(&t, "::") && self.above(t.col) {
            let tn1 = self.tn();
            let tn0 = match self.stack().last() {
                Some(OsEl {
                    node: Some(n),
                    op: None,
                }) => *n,
                _ => return self.err("label"),
            };
            self.stack().pop();
            let tn2 = self.expression()?;
            let lab = self.mkz(N_Label, vec![tn0, tn1, tn2]);
            self.push(Some(lab), None);
        }
        Ok(false)
    }

    fn number(&mut self) -> R<NodeId> {
        let t1 = self.tn();
        if is_sym(self.tok(0), ".") && matches!(self.tok(1).tok, Tok::Number(_)) {
            let t2 = self.tn();
            let t3 = self.tn();
            return Ok(self.mkz(N_Real, vec![t1, t2, t3]));
        }
        Ok(self.mkz(N_Number, vec![t1]))
    }

    fn has_op_args(&self) -> bool {
        is_sym(self.tok(0), "(") && !is_sym(self.tok(1), ")")
    }

    fn op_args(&mut self) -> R<NodeId> {
        let mut v = vec![self.expect_sym("(")?];
        v.push(self.op_or_expr()?);
        while is_sym(self.tok(0), ",") {
            v.push(self.tn());
            v.push(self.op_or_expr()?);
        }
        v.push(self.expect_sym(")")?);
        Ok(self.mk(N_OpArgs, Self::heirs(v), None))
    }

    fn op_or_expr(&mut self) -> R<NodeId> {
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
            let (op, kind) = if is_ne_prefix_tok(&t1) {
                (self.non_exp_prefix_op(), N_GenNonExpPrefixOp)
            } else if is_infix_tok(&t1) {
                (self.infix_op(), N_GenInfixOp)
            } else {
                (self.postfix_op(), N_GenPostfixOp)
            };
            return Ok(self.gen_op(kind, op));
        }
        if is_kw(&t1, "LAMBDA") && self.above(t1.col) {
            return self.lambda();
        }
        self.expression()
    }

    fn lambda(&mut self) -> R<NodeId> {
        let mut v = vec![self.tn(), self.identifier()?];
        while is_sym(self.tok(0), ",") {
            v.push(self.tn());
            v.push(self.identifier()?);
        }
        v.push(self.expect_sym(":")?);
        v.push(self.expression()?);
        Ok(self.mk(N_Lambda, Self::heirs(v), None))
    }

    fn primitive_exp(&mut self) -> R<NodeId> {
        let t = self.tok(0).clone();
        match &t.tok {
            Tok::Str(_) => {
                let i = self.advance();
                let n = self.tok_node_kind(N_String, i);
                let r = reduce_string(&t.image);
                self.put(&r);
                self.tree.nodes[n as usize].image = Rc::from(r.as_str());
                return Ok(n);
            }
            Tok::Number(_) => return self.number(),
            _ => {}
        }
        let tn0 = match &t.tok {
            Tok::Ident(_) => self.tn(),
            Tok::Step(k @ (StepTok::Numbered | StepTok::Implicit), img) => {
                let i = self.advance();
                let n = self.tok_node(i);
                if *k == StepTok::Implicit {
                    let c = self.corrected_step_num(img);
                    self.put(&c);
                    self.tree.nodes[n as usize].image = Rc::from(c.as_str());
                }
                n
            }
            _ if is_infix_tok(&t) => self.infix_op(),
            _ if is_postfix_tok(&t) => self.postfix_op(),
            _ if is_sym(&t, "-.") => self.non_exp_prefix_op(),
            _ => return self.err("primitive expression"),
        };
        let op_args = if self.has_op_args() {
            Some(self.op_args()?)
        } else {
            None
        };
        let mut bangs = vec![];
        while is_sym(self.tok(0), "!") {
            bangs.push(self.bang_ext()?);
        }
        if bangs.is_empty() {
            let pre = self.mkz(N_IdPrefix, vec![]);
            let gid = self.mkz(N_GeneralId, vec![pre, tn0]);
            return Ok(match op_args {
                None => gid,
                Some(a) => self.mkz(N_OpApplication, vec![gid, a]),
            });
        }
        let mut heirs = Vec::with_capacity(bangs.len());
        let b0 = self.tree.heirs(bangs[0]);
        let elt = match op_args {
            None => vec![tn0, b0[0]],
            Some(a) => vec![tn0, a, b0[0]],
        };
        heirs.push(self.mkz(N_IdPrefixElement, elt));
        for i in 0..bangs.len() - 1 {
            let bi = self.tree.heirs(bangs[i]);
            let next0 = self.tree.heirs(bangs[i + 1])[0];
            let mut elt: Vec<NodeId> = bi[1..].to_vec();
            elt.push(next0);
            heirs.push(self.mkz(N_IdPrefixElement, elt));
        }
        let last = self.tree.heirs(*bangs.last().unwrap());
        let pre = self.mkz(N_IdPrefix, heirs);
        let gid = self.mkz(N_GeneralId, vec![pre, last[1]]);
        if last.len() == 2 {
            Ok(gid)
        } else {
            Ok(self.mkz(N_OpApplication, vec![gid, last[2]]))
        }
    }

    fn bang_ext(&mut self) -> R<NodeId> {
        let mut v = vec![self.expect_sym("!")?];
        let t = self.tok(0).clone();
        if is_ident(&t) && t.image != "@" {
            v.push(self.tn());
            if self.has_op_args() {
                v.push(self.op_args()?);
            }
        } else if is_ne_prefix_tok(&t) || is_infix_tok(&t) || is_postfix_tok(&t) {
            let op = if is_ne_prefix_tok(&t) {
                self.non_exp_prefix_op()
            } else if is_infix_tok(&t) {
                self.infix_op()
            } else {
                self.postfix_op()
            };
            v.push(op);
            if self.has_op_args() {
                v.push(self.op_args()?);
            }
        } else if is_sym(&t, "(") {
            v.push(self.op_args()?);
        } else if is_sym(&t, "<<")
            || is_sym(&t, ">>")
            || is_sym(&t, ":")
            || (is_ident(&t) && t.image == "@")
        {
            let i = self.advance();
            v.push(self.tok_node_kind(N_StructOp, i));
        } else if matches!(t.tok, Tok::Number(_)) {
            let n = self.number()?;
            v.push(self.mkz(N_StructOp, vec![n]));
        } else {
            return self.err("! extension");
        }
        Ok(self.mk(N_IdPrefixElement, Self::heirs(v), None))
    }

    fn parentheses_expression(&mut self) -> R<NodeId> {
        let t = self.tok(0).clone();
        if is_sym(&t, "(") {
            return self.paren_expr();
        }
        if is_sym(&t, "{") {
            return self.brace_cases();
        }
        if is_sym(&t, "[") {
            return self.sbracket_cases();
        }
        if is_sym(&t, "<<") {
            return self.tuple_or_action();
        }
        self.fairness_expr()
    }

    fn paren_expr(&mut self) -> R<NodeId> {
        let l = self.expect_sym("(")?;
        let e = self.expression()?;
        let r = self.expect_sym(")")?;
        Ok(self.mkz(N_ParenExpr, vec![l, e, r]))
    }

    fn identifier_tuple(&mut self) -> R<NodeId> {
        let mut v = vec![self.expect_sym("<<")?];
        if is_ident(self.tok(0)) {
            v.push(self.tn());
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                v.push(self.identifier()?);
            }
        }
        v.push(self.expect_sym(">>")?);
        Ok(self.mk(N_IdentifierTuple, Self::heirs(v), None))
    }

    /// `\in` as a `T_IN` node.
    fn t_in(&mut self) -> R<NodeId> {
        if !is_sym(self.tok(0), "\\in") {
            return self.err("\\in");
        }
        let i = self.advance();
        Ok(self.tok_node_kind(T_IN, i))
    }

    fn quant_bound(&mut self) -> R<NodeId> {
        let mut v = vec![];
        if is_sym(self.tok(0), "<<") {
            v.push(self.identifier_tuple()?);
        } else {
            v.push(self.identifier()?);
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                v.push(self.identifier()?);
            }
        }
        v.push(self.t_in()?);
        v.push(self.expression()?);
        Ok(self.mk(N_QuantBound, Self::heirs(v), None))
    }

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

    fn brace_cases(&mut self) -> R<NodeId> {
        let mut v = vec![self.expect_sym("{")?];
        let mut kind = N_SetEnumerate;
        let mut htn: Option<NodeId> = None;
        if self.match_fcn_const() {
            let tn_0 = if is_sym(self.tok(0), "<<") {
                self.identifier_tuple()?
            } else {
                self.identifier()?
            };
            let tn_1 = self.t_in()?;
            let tn_2 = self.expression()?;
            let p1 = self.mkz(N_IdPrefix, vec![]);
            let z0 = self.mkz(N_GeneralId, vec![p1, tn_0]);
            let p2 = self.mkz(N_IdPrefix, vec![]);
            let z1 = self.mkz(N_GenInfixOp, vec![p2, tn_1]);
            htn = Some(self.mkz(N_InfixExpr, vec![z0, z1, tn_2]));
            if is_sym(self.tok(0), ":") {
                htn = None;
                v.push(tn_0);
                v.push(tn_1);
                v.push(tn_2);
                v.push(self.tn());
                kind = N_SubsetOf;
                v.push(self.expression()?);
            } else if is_sym(self.tok(0), ",") {
                while is_sym(self.tok(0), ",") {
                    if let Some(h) = htn.take() {
                        v.push(h);
                    }
                    v.push(self.tn());
                    v.push(self.expression()?);
                }
            }
        } else if self.tuple_or_ident_then(|t| is_sym(t, ",")) {
            v.push(self.expression()?);
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                v.push(self.expression()?);
            }
        } else if self.tuple_or_ident_then(|t| is_sym(t, ":")) {
            kind = N_SetOfAll;
            v.push(self.expression()?);
            v.push(self.expect_sym(":")?);
            v.push(self.quant_bound()?);
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                v.push(self.quant_bound()?);
            }
        } else if !is_sym(self.tok(0), "}") {
            v.push(self.expression()?);
            if is_sym(self.tok(0), ":") {
                kind = N_SetOfAll;
                v.push(self.tn());
                v.push(self.quant_bound()?);
                while is_sym(self.tok(0), ",") {
                    v.push(self.tn());
                    v.push(self.quant_bound()?);
                }
            } else {
                while is_sym(self.tok(0), ",") {
                    v.push(self.tn());
                    v.push(self.expression()?);
                }
            }
        }
        if !is_sym(self.tok(0), "}") {
            return self.err("}");
        }
        if let Some(h) = htn {
            v.push(h);
        }
        v.push(self.tn());
        Ok(self.mk(kind, Self::heirs(v), None))
    }

    fn sbracket_cases(&mut self) -> R<NodeId> {
        let mut v = vec![self.expect_sym("[")?];
        let kind;
        let t0 = self.tok(0).clone();
        let t1 = self.tok(1).clone();
        if self.match_fcn_const() {
            kind = N_FcnConst;
            v.push(self.quant_bound()?);
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                v.push(self.quant_bound()?);
            }
            v.push(self.expect_sym("|->")?);
            v.push(self.expression()?);
            v.push(self.expect_sym("]")?);
        } else if is_sym(&t1, "|->") && (is_ident(&t0) || is_field_name_kw(&t0)) {
            kind = N_RcdConstructor;
            let f = self.field_identifier()?;
            v.push(self.field_val_rest(f)?);
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                let f = self.identifier()?;
                v.push(self.field_val_rest(f)?);
            }
            v.push(self.expect_sym("]")?);
        } else if is_ident(&t0) && is_sym(&t1, ":") {
            kind = N_SetOfRcds;
            loop {
                let f = self.identifier()?;
                let c = self.expect_sym(":")?;
                let e = self.expression()?;
                v.push(self.mkz(N_FieldSet, vec![f, c, e]));
                if is_sym(self.tok(0), ",") {
                    v.push(self.tn());
                } else {
                    break;
                }
            }
            v.push(self.expect_sym("]")?);
        } else {
            v.push(self.expression()?);
            let t = self.tok(0).clone();
            if is_sym(&t, ",") || is_sym(&t, "]") {
                while is_sym(self.tok(0), ",") {
                    v.push(self.tn());
                    v.push(self.expression()?);
                }
                v.push(self.expect_sym("]")?);
                kind = N_FcnAppl;
                self.last_op = Some(fcn_op());
            } else if is_sym(&t, "->") {
                kind = N_SetOfFcns;
                v.push(self.tn());
                v.push(self.expression()?);
                v.push(self.expect_sym("]")?);
            } else if is_kw(&t, "EXCEPT") {
                kind = N_Except;
                v.push(self.tn());
                v.push(self.except_spec()?);
                while is_sym(self.tok(0), ",") {
                    v.push(self.tn());
                    v.push(self.except_spec()?);
                }
                v.push(self.expect_sym("]")?);
            } else if is_sym(&t, "]_") {
                kind = N_ActionExpr;
                v.push(self.tn());
                v.push(self.reduced_expression()?);
            } else {
                return self.err("] , -> EXCEPT or ]_");
            }
        }
        Ok(self.mk(kind, Self::heirs(v), None))
    }

    fn field_val_rest(&mut self, f: NodeId) -> R<NodeId> {
        let m = self.expect_sym("|->")?;
        let e = self.expression()?;
        Ok(self.mkz(N_FieldVal, vec![f, m, e]))
    }

    fn except_spec(&mut self) -> R<NodeId> {
        let mut v = vec![self.expect_sym("!")?];
        loop {
            let mut c = vec![];
            if is_sym(self.tok(0), ".") {
                c.push(self.tn());
                c.push(self.field_identifier()?);
            } else if is_sym(self.tok(0), "[") {
                c.push(self.tn());
                c.push(self.expression()?);
                while is_sym(self.tok(0), ",") {
                    c.push(self.tn());
                    c.push(self.expression()?);
                }
                c.push(self.expect_sym("]")?);
            } else {
                break;
            }
            v.push(self.mk(N_ExceptComponent, Self::heirs(c), None));
        }
        if !is_sym(self.tok(0), "=") {
            return self.err("=");
        }
        let i = self.advance();
        v.push(self.tok_node_kind(T_EQUAL, i));
        v.push(self.expression()?);
        Ok(self.mk(N_ExceptSpec, Self::heirs(v), None))
    }

    fn tuple_or_action(&mut self) -> R<NodeId> {
        let mut v = vec![self.expect_sym("<<")?];
        if self.can_start_expression(self.tok(0)) {
            v.push(self.expression()?);
            while is_sym(self.tok(0), ",") {
                v.push(self.tn());
                v.push(self.expression()?);
            }
        }
        let kind;
        if is_sym(self.tok(0), ">>") {
            kind = N_Tuple;
            v.push(self.tn());
        } else if is_sym(self.tok(0), ">>_") {
            kind = N_ActionExpr;
            v.push(self.tn());
            v.push(self.reduced_expression()?);
        } else {
            return self.err(">>");
        }
        Ok(self.mk(kind, Self::heirs(v), None))
    }

    /// `NoOpExtension()`; `frame` is the heirs frame of the calling
    /// `ReducedExpression` (where the `N_IdPrefixElement`s are added).
    fn no_op_extension(&mut self, frame: &mut Vec<NodeId>) -> R<NodeId> {
        let tid = self.identifier()?;
        let top = if self.has_op_args() {
            Some(self.op_args()?)
        } else {
            None
        };
        if is_sym(self.tok(0), "!") {
            let bang = self.tn();
            let heirs = match top {
                None => vec![tid, bang],
                Some(a) => vec![tid, a, bang],
            };
            let cur = self.mkz(N_IdPrefixElement, heirs);
            frame.push(cur);
            return self.no_op_extension(frame);
        }
        self.fairness_hook = top;
        let h = std::mem::take(frame);
        let pre = self.mk(N_IdPrefix, Self::heirs(h), None);
        Ok(self.mkz(N_GeneralId, vec![pre, tid]))
    }

    fn reduced_expression(&mut self) -> R<NodeId> {
        let t = self.tok(0).clone();
        if is_ident(&t) {
            let mut frame = vec![];
            return self.no_op_extension(&mut frame);
        }
        if is_sym(&t, "(") {
            return self.paren_expr();
        }
        if is_sym(&t, "{") {
            return self.brace_cases();
        }
        if is_sym(&t, "[") {
            return self.sbracket_cases();
        }
        if is_sym(&t, "<<") {
            return self.tuple_or_action();
        }
        self.err("reduced expression")
    }

    fn fairness_expr(&mut self) -> R<NodeId> {
        self.fairness_hook = None;
        let z0 = self.tn();
        let mut expr = Some(self.reduced_expression()?);
        let mut zn: [Option<NodeId>; 5] = [Some(z0), None, None, None, None];
        if is_sym(self.tok(0), "(") && !is_sym(self.tok(1), ")") {
            zn[1] = expr.take();
            zn[2] = Some(self.tn());
            zn[3] = Some(self.expression()?);
            zn[4] = Some(self.expect_sym(")")?);
        }
        if let Some(e) = expr {
            let hook = match self.fairness_hook {
                Some(h) => h,
                None => return self.err("fairness expression"),
            };
            let params = self.tree.heirs(hook);
            if params.len() != 3 {
                return self.err("fairness expression");
            }
            zn[1] = Some(e);
            zn[2] = Some(params[0]);
            zn[3] = Some(params[1]);
            zn[4] = Some(params[2]);
        } else {
            let z1 = zn[1].unwrap();
            if self.tree.kind(z1) == N_GeneralId {
                if let Some(h) = self.fairness_hook {
                    zn[1] = Some(self.mkz(N_OpApplication, vec![z1, h]));
                }
            }
        }
        let v: Vec<NodeId> = zn.iter().map(|x| x.unwrap()).collect();
        Ok(self.mkz(N_FairnessExpr, v))
    }

    fn open_expression(&mut self) -> R<NodeId> {
        let t = self.tok(0).clone();
        match &t.tok {
            Tok::Sym(q) if q == "\\A" || q == "\\E" => {
                let mut v = vec![self.tn()];
                let kind;
                if self.ident_list_then(|t| is_sym(t, ":")) {
                    kind = N_UnboundQuant;
                    v.push(self.identifier()?);
                    while is_sym(self.tok(0), ",") {
                        v.push(self.tn());
                        v.push(self.identifier()?);
                    }
                } else {
                    kind = N_BoundQuant;
                    v.push(self.quant_bound()?);
                    while is_sym(self.tok(0), ",") {
                        v.push(self.tn());
                        v.push(self.quant_bound()?);
                    }
                }
                v.push(self.expect_sym(":")?);
                v.push(self.expression()?);
                Ok(self.mk(kind, Self::heirs(v), None))
            }
            Tok::Sym(q) if q == "\\AA" || q == "\\EE" => {
                let mut v = vec![self.tn(), self.identifier()?];
                while is_sym(self.tok(0), ",") {
                    v.push(self.tn());
                    v.push(self.identifier()?);
                }
                v.push(self.expect_sym(":")?);
                v.push(self.expression()?);
                Ok(self.mk(N_UnboundQuant, Self::heirs(v), None))
            }
            Tok::Kw("IF") => {
                let a = self.tn();
                let b = self.expression()?;
                let c = self.expect_kw("THEN")?;
                let d = self.expression()?;
                let e = self.expect_kw("ELSE")?;
                let f = self.expression()?;
                Ok(self.mkz(N_IfThenElse, vec![a, b, c, d, e, f]))
            }
            Tok::Kw("CASE") => {
                let mut v = vec![self.tn(), self.case_arm()?];
                loop {
                    let t = self.tok(0);
                    let case_sep = is_sym(t, "[]") && self.above(t.col);
                    if !case_sep {
                        break;
                    }
                    if is_kw(self.tok(1), "OTHER") {
                        v.push(self.tn());
                        let o = self.tn();
                        let a = self.expect_sym("->")?;
                        let e = self.expression()?;
                        v.push(self.mkz(N_OtherArm, vec![o, a, e]));
                        break;
                    }
                    v.push(self.tn());
                    v.push(self.case_arm()?);
                }
                Ok(self.mk(N_Case, Self::heirs(v), None))
            }
            Tok::Kw("LET") => {
                let l = self.tn();
                let mut d = vec![];
                loop {
                    let t0 = self.tok(0).clone();
                    if matches!(t0.tok, Tok::DefBreak) || is_kw(&t0, "LOCAL") {
                        d.push(self.operator_or_function_definition()?);
                    } else if is_kw(&t0, "RECURSIVE") {
                        d.push(self.recursive()?);
                    } else {
                        break;
                    }
                }
                let defs = self.mk(N_LetDefinitions, Self::heirs(d), None);
                let i = self.expect_kw("IN")?;
                let e = self.expression()?;
                Ok(self.mkz(N_LetIn, vec![l, defs, i, e]))
            }
            Tok::Kw("CHOOSE") => {
                let c = self.tn();
                let x = if is_sym(self.tok(0), "<<") {
                    self.identifier_tuple()?
                } else {
                    self.identifier()?
                };
                let mb = if is_sym(self.tok(0), "\\in") {
                    let i = self.t_in()?;
                    let e = self.expression()?;
                    self.mkz(N_MaybeBound, vec![i, e])
                } else {
                    self.mk(N_MaybeBound, None, None)
                };
                let colon = self.expect_sym(":")?;
                let e = self.expression()?;
                Ok(self.mkz(N_UnboundOrBoundChoose, vec![c, x, mb, colon, e]))
            }
            _ => self.err("open expression"),
        }
    }

    fn case_arm(&mut self) -> R<NodeId> {
        let c = self.expression()?;
        let a = self.expect_sym("->")?;
        let e = self.expression()?;
        Ok(self.mkz(N_CaseArm, vec![c, a, e]))
    }

    fn junctions(&mut self) -> R<NodeId> {
        let t = self.tok(0).clone();
        let conj = bullet_kind(&t).unwrap();
        let col = t.col;
        self.jl.push((col, conj));
        let mut v = vec![];
        let r = (|| -> R<()> {
            loop {
                let b = self.tn();
                let e = self.expression()?;
                let kind = if conj { N_ConjItem } else { N_DisjItem };
                v.push(self.mkz(kind, vec![b, e]));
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
        let kind = if conj { N_ConjList } else { N_DisjList };
        Ok(self.mk(kind, Self::heirs(v), None))
    }
}

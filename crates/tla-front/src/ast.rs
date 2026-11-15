//! Abstract syntax tree for TLA+ modules (corresponds to SANY's syntax tree
//! before semantic analysis).

use std::rc::Rc;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

impl Span {
    pub fn join(self, other: Span) -> Span {
        Span {
            line: self.line,
            col: self.col,
            end_line: other.end_line,
            end_col: other.end_col,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Module {
    pub name: String,
    pub extends: Vec<String>,
    pub units: Vec<Unit>,
    pub span: Span,
    pub file: Rc<str>,
    /// RECURSIVE declarations inside LET expressions of this module (the
    /// expression tree does not keep them).
    pub let_recursive: Vec<LetRecursive>,
}

/// A `RECURSIVE` declaration in the LET of the LET expression starting at
/// (`line`, `col`), appearing before its `before`-th definition.
#[derive(Clone, Debug)]
pub struct LetRecursive {
    pub line: u32,
    pub col: u32,
    pub before: usize,
    pub decls: Vec<OpDecl>,
}

#[derive(Clone, Debug)]
pub enum Unit {
    Variables(Vec<(String, Span)>),
    Constants(Vec<OpDecl>),
    Def(Rc<OpDef>),
    /// RECURSIVE F(_), G
    Recursive(Vec<OpDecl>),
    Instance(Instance),
    /// (name, statement, declared with AXIOM)
    Assume(Option<String>, Expr, bool),
    /// Legacy: no longer produced by the parser (see [`Unit::TheoremFull`]).
    Theorem(Option<String>, Expr),
    /// THEOREM / PROPOSITION / LEMMA / COROLLARY with its statement and proof.
    /// TLC ignores these.
    TheoremFull(Rc<Theorem>),
    /// Module-level USE / HIDE.
    UseOrHide(Rc<UseOrHide>),
    /// A nested module.
    Module(Rc<Module>),
    Separator,
}

#[derive(Clone, Debug)]
pub struct OpDecl {
    pub name: String,
    pub arity: usize,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Param {
    /// Ordinary identifier parameter `x`.
    Ident(String),
    /// Operator parameter `F(_, _)` or `_+_`.
    Op(String, usize),
}

impl Param {
    pub fn name(&self) -> &str {
        match self {
            Param::Ident(s) | Param::Op(s, _) => s,
        }
    }
    pub fn arity(&self) -> usize {
        match self {
            Param::Ident(_) => 0,
            Param::Op(_, n) => *n,
        }
    }
}

#[derive(Clone, Debug)]
pub enum DefKind {
    /// F(params) == body
    Op { params: Vec<Param>, body: Expr },
    /// f[x \in S, y \in T] == body
    Fun { bounds: Vec<Bound>, body: Expr },
    /// M(params) == INSTANCE ...
    Inst { params: Vec<Param>, inst: Instance },
}

#[derive(Clone, Debug)]
pub struct OpDef {
    pub name: String,
    pub local: bool,
    pub kind: DefKind,
    pub span: Span,
}

impl OpDef {
    pub fn arity(&self) -> usize {
        match &self.kind {
            DefKind::Op { params, .. } | DefKind::Inst { params, .. } => params.len(),
            DefKind::Fun { .. } => 0,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Instance {
    pub module: String,
    pub subst: Vec<(String, Expr)>,
    pub local: bool,
    pub span: Span,
}

/// A bound `x \in S`, `x, y \in S` or `<<x, y>> \in S` (set may be absent for
/// unbounded quantifiers).
#[derive(Clone, Debug)]
pub struct Bound {
    pub pat: BoundPat,
    pub set: Option<Expr>,
}

#[derive(Clone, Debug)]
pub enum BoundPat {
    /// One or more identifiers sharing the same set: `x, y \in S`.
    Names(Vec<String>),
    /// Tuple pattern `<<x, y>> \in S`.
    Tuple(Vec<String>),
}

impl Bound {
    pub fn names(&self) -> Vec<String> {
        match &self.pat {
            BoundPat::Names(v) | BoundPat::Tuple(v) => v.clone(),
        }
    }
}

// ------------------------------------------------------------------ proofs

/// `THEOREM [name ==] stmt [proof]` (also PROPOSITION/LEMMA/COROLLARY).
#[derive(Clone, Debug)]
pub struct Theorem {
    /// The keyword as written (THEOREM, LEMMA, ...).
    pub keyword: String,
    pub name: Option<String>,
    pub stmt: Statement,
    pub proof: Option<Proof>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Statement {
    Expr(Expr),
    AssumeProve(Rc<AssumeProve>),
}

/// `[lab ::] ASSUME a1, ..., an PROVE e` (`boxed` for `[]ASSUME ... []PROVE`).
#[derive(Clone, Debug)]
pub struct AssumeProve {
    pub label: Option<String>,
    pub boxed: bool,
    pub assumptions: Vec<Assumption>,
    pub prove: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Assumption {
    Expr(Expr),
    New(NewSymb),
    AssumeProve(Rc<AssumeProve>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NewKind {
    Constant,
    Variable,
    State,
    Action,
    Temporal,
}

/// `[NEW] [CONSTANT|VARIABLE|STATE|ACTION|TEMPORAL] decl [\in S]`.
#[derive(Clone, Debug)]
pub struct NewSymb {
    pub new: bool,
    pub kind: NewKind,
    pub decl: OpDecl,
    pub set: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ProofKind {
    Obvious,
    Omitted,
    /// `[PROOF] BY ...`
    By(Rc<UseOrHide>),
    /// A structured proof; `level` is the proof level (SANY's `getProofLevel`).
    Steps {
        level: i32,
        steps: Vec<ProofStep>,
    },
}

#[derive(Clone, Debug)]
pub struct Proof {
    pub kind: ProofKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ProofStep {
    /// Step number with `<*>`/`<+>` resolved and leading zeros removed
    /// (SANY's corrected image), e.g. `<1>2.`; unnumbered steps keep their
    /// image (`<1>`, `<1>.`).
    pub name: String,
    pub kind: StepKind,
    pub proof: Option<Proof>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StepKind {
    UseOrHide(Rc<UseOrHide>),
    Instance(Instance),
    Define(Vec<Rc<OpDef>>),
    Have(Expr),
    Take(Vec<Bound>),
    Witness(Vec<Expr>),
    Pick(Vec<Bound>, Expr),
    Case(Expr),
    Assert { suffices: bool, stmt: Statement },
    Qed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UseKind {
    Use,
    Hide,
    By,
}

#[derive(Clone, Debug)]
pub struct UseOrHide {
    pub kind: UseKind,
    pub only: bool,
    pub facts: Vec<Fact>,
    pub defs: Vec<Fact>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Fact {
    Expr(Expr),
    Module(String),
}

// -------------------------------------------------------------- expressions

pub type Expr = Rc<ExprNode>;

#[derive(Clone, Debug)]
pub struct ExprNode {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ExceptPathElem {
    Field(String),
    Index(Vec<Expr>),
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Num(String),
    Decimal(String, String),
    Str(String),
    Bool(bool),
    /// Identifier or operator application, possibly module-qualified:
    /// `M!N(1)!Op(a, b)` => path [("M", []), ("N", [1])], name "Op", args [a, b].
    ///
    /// The same shape encodes SANY's subexpression selectors: a path/name
    /// component may also be an operator symbol (`M!+(a, b)`, `F!-.(4)`), a
    /// positional selector (`"1"`, `"2"`, ...), a structural selector (`"<<"`,
    /// `">>"`, `":"`, `"@"`), or `"()"` for an argument-only component
    /// (`Op!(a, b)`). Proof step references (`<1>2`) are a bare `name`.
    /// A bare operator symbol used as an argument (`F(+)`) is `name: "+"`
    /// with no args.
    OpApp {
        path: Vec<(String, Vec<Expr>)>,
        name: String,
        args: Vec<Expr>,
    },
    /// Built-in prefix/infix/postfix operators that may be user-defined
    /// (+, \cup, ...). `name` is the canonical operator symbol.
    Op {
        name: String,
        args: Vec<Expr>,
    },
    /// Conjunction/disjunction lists (bulleted or infix) are kept as `And`/`Or`.
    And(Vec<Expr>),
    Or(Vec<Expr>),
    Not(Expr),
    Implies(Expr, Expr),
    Equiv(Expr, Expr),
    If(Expr, Expr, Expr),
    Case(Vec<(Expr, Expr)>, Option<Expr>),
    Let(Vec<Rc<OpDef>>, Expr),
    Forall(Vec<Bound>, Expr),
    Exists(Vec<Bound>, Expr),
    TemporalForall(Vec<String>, Expr),
    TemporalExists(Vec<String>, Expr),
    Choose(Bound, Expr),
    SetEnum(Vec<Expr>),
    /// {x \in S : P}
    SetFilter(Bound, Expr),
    /// {e : x \in S, ...}
    SetMap(Expr, Vec<Bound>),
    Tuple(Vec<Expr>),
    /// [x \in S |-> e]
    FunDef(Vec<Bound>, Expr),
    /// [S -> T]
    FunSet(Expr, Expr),
    /// f[a] or f[a, b] (the latter means f[<<a, b>>])
    FunApp(Expr, Vec<Expr>),
    /// [a |-> e, ...]
    Record(Vec<(String, Expr)>),
    /// [a : S, ...]
    RecordSet(Vec<(String, Expr)>),
    /// e.field
    Field(Expr, String),
    /// [f EXCEPT !.a[1] = e, ...]
    Except(Expr, Vec<(Vec<ExceptPathElem>, Expr)>),
    /// `@` inside EXCEPT
    At,
    /// S \X T \X U
    Times(Vec<Expr>),
    Prime(Expr),
    Unchanged(Expr),
    Enabled(Expr),
    /// [A]_v
    BoxAction(Expr, Expr),
    /// <<A>>_v
    AngleAction(Expr, Expr),
    Always(Expr),
    Eventually(Expr),
    LeadsTo(Expr, Expr),
    WF(Expr, Expr),
    SF(Expr, Expr),
    /// A \cdot B
    Cdot(Expr, Expr),
    /// -+->
    WhilePlus(Expr, Expr),
    Lambda(Vec<String>, Expr),
    /// lbl(args) :: e. The name is `lbl`, or `lbl(x,y)` when the label has
    /// parameters.
    Label(String, Expr),
}

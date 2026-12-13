//! Ports of `tla2tex.Position`, `Token` (+ `PfStepToken`),
//! `CommentToken` and `CToken`.

use crate::debug::{assert_msg, report_bug};
use crate::jstr::jlen;
use crate::symbols;

/// `tla2tex.Position`; `line == -1` is "nil".
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pos {
    pub line: i32,
    pub item: i32,
}

impl Pos {
    pub const NIL: Pos = Pos { line: -1, item: 0 };
    pub fn new(line: i32, item: i32) -> Pos {
        Pos { line, item }
    }
    pub fn is_nil(&self) -> bool {
        self.line == -1
    }
}

impl std::fmt::Display for Pos {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.line == -1 {
            write!(f, "nil")
        } else {
            write!(f, "({}, {})", self.line, self.item)
        }
    }
}

// Token types.
pub const BUILTIN: i32 = 1;
pub const NUMBER: i32 = 2;
pub const STRING: i32 = 3;
pub const IDENT: i32 = 4;
pub const COMMENT: i32 = 5;
pub const DASHES: i32 = 6;
pub const END_MODULE: i32 = 7;
pub const PROLOG: i32 = 8;
pub const EPILOG: i32 = 9;
pub const PF_STEP: i32 = 12;
pub const PCAL_LABEL: i32 = 13;

// CommentToken rsubtypes.
pub const NORMAL: i32 = 1;
pub const LINE: i32 = 2;
pub const BEGIN_OVERRUN: i32 = 3;
pub const END_OVERRUN: i32 = 4;
pub const OVERRUN: i32 = 5;
// CommentToken subtypes.
pub const ONE_LINE: i32 = 6;
pub const BEGIN_MULTI: i32 = 7;
pub const MULTI: i32 = 8;
pub const NULL: i32 = 9;
pub const PAR: i32 = 10;

#[derive(Debug, Clone)]
pub enum Kind {
    Plain,
    /// `Token.PfStepToken`.
    PfStep {
        needs_space: bool,
    },
    /// `CommentToken`.
    Comment {
        rsubtype: i32,
        subtype: i32,
        delimiters: i32,
    },
}

#[derive(Debug, Clone)]
pub struct Token {
    pub string: String,
    pub column: i32,
    pub ttype: i32,
    pub above_align: Pos,
    pub pre_space: f32,
    pub subscript: bool,
    pub below_align: Pos,
    pub is_alignment_point: bool,
    pub dist_from_margin: f32,
    pub kind: Kind,
}

pub type Spec = Vec<Vec<Token>>;

impl Token {
    pub fn new(s: String, col: i32, typ: i32) -> Token {
        Token {
            string: s,
            column: col,
            ttype: typ,
            above_align: Pos::NIL,
            pre_space: 0.0,
            subscript: false,
            below_align: Pos::NIL,
            is_alignment_point: false,
            dist_from_margin: 0.0,
            kind: Kind::Plain,
        }
    }

    /// `new CommentToken(str, col, sub, pseudo)`.
    pub fn comment(s: String, col: i32, sub: i32, pseudo: bool) -> Token {
        let delimiters = match sub {
            NORMAL => {
                if pseudo {
                    2
                } else {
                    4
                }
            }
            LINE | BEGIN_OVERRUN | END_OVERRUN => {
                if pseudo {
                    0
                } else {
                    2
                }
            }
            OVERRUN => 0,
            _ => report_bug("CommentToken constructor called with illegal subtype"),
        };
        let mut t = Token::new(s, col, COMMENT);
        t.kind = Kind::Comment {
            rsubtype: sub,
            subtype: 0,
            delimiters,
        };
        t
    }

    pub fn pf_step(s: String, col: i32, needs_space: bool) -> Token {
        let mut t = Token::new(s, col, PF_STEP);
        t.kind = Kind::PfStep { needs_space };
        t
    }

    pub fn get_width(&self) -> i32 {
        match self.kind {
            Kind::Comment { delimiters, .. } => jlen(&self.string) as i32 + delimiters,
            _ => {
                if self.ttype == STRING {
                    jlen(&self.string) as i32 + 2
                } else {
                    jlen(&self.string) as i32
                }
            }
        }
    }

    /// The `subtype` of a `CommentToken` (a `ClassCastException` otherwise).
    pub fn subtype(&self) -> i32 {
        match self.kind {
            Kind::Comment { subtype, .. } => subtype,
            _ => class_cast(),
        }
    }

    pub fn rsubtype(&self) -> i32 {
        match self.kind {
            Kind::Comment { rsubtype, .. } => rsubtype,
            _ => class_cast(),
        }
    }

    pub fn set_subtype(&mut self, v: i32) {
        match &mut self.kind {
            Kind::Comment { subtype, .. } => *subtype = v,
            _ => class_cast(),
        }
    }

    pub fn needs_space(&self) -> bool {
        match self.kind {
            Kind::PfStep { needs_space } => needs_space,
            _ => class_cast(),
        }
    }

    pub fn is_comment_obj(&self) -> bool {
        matches!(self.kind, Kind::Comment { .. })
    }
}

fn class_cast() -> ! {
    crate::error::throw_java("java.lang.ClassCastException".into())
}

/// `Position.toToken`.
pub fn at(spec: &Spec, p: Pos) -> &Token {
    check(spec, p);
    &spec[p.line as usize][p.item as usize]
}

pub fn at_mut(spec: &mut Spec, p: Pos) -> &mut Token {
    check(spec, p);
    &mut spec[p.line as usize][p.item as usize]
}

fn check(spec: &Spec, p: Pos) {
    assert_msg(
        (p.line as i64) < spec.len() as i64
            && p.line >= 0
            && p.item >= 0
            && (p.item as usize) < spec[p.line as usize].len(),
        "toToken method of Position called with bad object",
    );
}

/// `Token.FindPfStepTokens`.
pub fn find_pf_step_tokens(toks: &mut Spec) {
    for k in 0..toks.len() {
        let input = &toks[k];
        let n = input.len();
        let mut out: Vec<Token> = Vec::with_capacity(n);
        let mut i = 0usize;
        let mut changed = false;
        while i < n {
            if i + 2 < n
                && input[i].string == "<"
                && input[i + 1].column == input[i].column + 1
                && input[i + 1].ttype == NUMBER
                && input[i + 2].string == ">"
                && input[i + 2].column == input[i + 1].column + input[i + 1].get_width()
            {
                let mut num = 3;
                let mut needs_space = true;
                let mut s = format!("<{}>", input[i + 1].string);
                if i + 3 < n
                    && input[i + 3].column == input[i + 2].column + 1
                    && (input[i + 3].ttype == NUMBER || input[i + 3].ttype == IDENT)
                {
                    s.push_str(&input[i + 3].string);
                    num = 4;
                    if i + 4 < n
                        && input[i + 4].column == input[i + 3].column + input[i + 3].get_width()
                        && input[i + 4].string == "."
                    {
                        s.push('.');
                        num = 5;
                    }
                }
                if i + num < n && input[i + num].ttype == BUILTIN {
                    let st = symbols::sym(&input[i + num].string).symbol_type;
                    if st == symbols::INFIX || st == symbols::PUNCTUATION {
                        needs_space = false;
                    }
                }
                out.push(Token::pf_step(s, input[i].column, needs_space));
                i += num;
                changed = true;
            } else {
                out.push(input[i].clone());
                i += 1;
            }
        }
        if changed && out.len() != n {
            toks[k] = out;
        }
    }
}

/// `CommentToken.ProcessComments`.
pub fn process_comments(spec: &mut Spec) {
    let mut line = 0usize;
    let mut begin_line: i32 = -1;
    while line < spec.len() {
        let mut item = 0usize;
        let mut begin_multi = false;
        let mut end_multi = false;
        while item < spec[line].len() {
            if spec[line][item].ttype == COMMENT {
                let mut star_line = true;
                let last = spec[line].len() - 1;
                let (rsub, tstr, tcol) = {
                    let t = &spec[line][item];
                    (t.rsubtype(), t.string.clone(), t.column)
                };
                if item == last {
                    let cs: Vec<char> = tstr.chars().collect();
                    if (rsub != LINE && rsub != NORMAL) || cs.is_empty() {
                        star_line = false;
                    }
                    let mut ch = 0;
                    while star_line && ch < cs.len() && ch <= 3 {
                        if cs[ch] != '*' && cs[ch] != '-' {
                            star_line = false;
                        }
                        ch += 1;
                    }
                    ch = 4;
                    while star_line && ch < cs.len() {
                        if cs[ch] != '*' && cs[ch] != '-' && cs[ch] != ' ' {
                            star_line = false;
                        }
                        ch += 1;
                    }
                    let begin_col = |spec: &Spec| {
                        let bl = &spec[begin_line as usize];
                        bl[bl.len() - 1].column
                    };
                    if begin_line != -1
                        && ((rsub != LINE && rsub != NORMAL)
                            || tcol != begin_col(spec)
                            || star_line)
                    {
                        end_multi = true;
                    }
                    if star_line && (begin_line == -1 || tcol != begin_col(spec)) {
                        begin_multi = true;
                    }
                }
                let subtype = match rsub {
                    NORMAL | LINE => {
                        if begin_multi {
                            BEGIN_MULTI
                        } else if end_multi {
                            if star_line {
                                NULL
                            } else {
                                ONE_LINE
                            }
                        } else if begin_line != -1 && item == last {
                            MULTI
                        } else {
                            ONE_LINE
                        }
                    }
                    BEGIN_OVERRUN => {
                        if item == 0 {
                            PAR
                        } else {
                            ONE_LINE
                        }
                    }
                    END_OVERRUN => {
                        if item == last {
                            PAR
                        } else {
                            ONE_LINE
                        }
                    }
                    OVERRUN => PAR,
                    _ => report_bug("Bad token rsubtype in CommentToken.ProcessComments"),
                };
                spec[line][item].set_subtype(subtype);
                if subtype == MULTI || subtype == NULL {
                    let bl = begin_line as usize;
                    let p = Pos::new(begin_line, spec[bl].len() as i32 - 1);
                    spec[line][item].above_align = p;
                }
            } else if begin_line != -1 && item == spec[line].len() - 1 {
                end_multi = true;
            }
            item += 1;
        }
        if end_multi || spec[line].is_empty() {
            begin_line = -1;
        }
        if begin_multi {
            begin_line = line as i32;
        }
        line += 1;
    }
}

// CToken types.
pub mod ct {
    pub const BUILTIN: i32 = 1;
    pub const NUMBER: i32 = 2;
    pub const STRING: i32 = 3;
    pub const IDENT: i32 = 4;
    pub const OTHER: i32 = 5;
    pub const REP_CHAR: i32 = 6;
    pub const LEFT_DQUOTE: i32 = 7;
    pub const RIGHT_DQUOTE: i32 = 8;
    pub const VERB: i32 = 9;
    pub const TEX: i32 = 10;
    pub const NULL: i32 = 11;
    pub const PF_STEP: i32 = 12;
}

/// `tla2tex.CToken`.
#[derive(Debug, Clone)]
pub struct CToken {
    pub string: String,
    pub column: i32,
    pub is_tla: bool,
    pub is_ambiguous: bool,
    pub ttype: i32,
}

impl CToken {
    pub fn new(s: String, col: i32, typ: i32, tla: bool, amb: bool) -> CToken {
        CToken {
            string: s,
            column: col,
            is_tla: tla,
            is_ambiguous: amb,
            ttype: typ,
        }
    }

    pub fn null() -> CToken {
        CToken::new(String::new(), 0, ct::NULL, false, false)
    }

    pub fn get_width(&self) -> i32 {
        if self.ttype == ct::STRING {
            jlen(&self.string) as i32 + 2
        } else {
            jlen(&self.string) as i32
        }
    }
}

/// `CToken.FindPfStepCTokens`.
pub fn find_pf_step_ctokens(toks: &mut [Vec<CToken>]) {
    for line in toks.iter_mut() {
        let input = &*line;
        let n = input.len();
        let mut out: Vec<CToken> = Vec::with_capacity(n);
        let mut i = 0usize;
        while i < n {
            if i + 2 < n
                && input[i].string == "<"
                && input[i + 1].column == input[i].column + 1
                && input[i + 1].ttype == ct::NUMBER
                && input[i + 2].string == ">"
                && input[i + 2].column == input[i + 1].column + input[i + 1].get_width()
            {
                let mut num = 3;
                let mut s = format!("<{}>", input[i + 1].string);
                if i + 3 < n
                    && input[i + 3].column == input[i + 2].column + 1
                    && (input[i + 3].ttype == ct::NUMBER || input[i + 3].ttype == ct::IDENT)
                {
                    s.push_str(&input[i + 3].string);
                    num = 4;
                    if i + 4 < n
                        && input[i + 4].column == input[i + 3].column + input[i + 3].get_width()
                        && input[i + 4].string == "."
                    {
                        s.push('.');
                        num = 5;
                    }
                }
                out.push(CToken::new(
                    s,
                    input[i].column,
                    ct::PF_STEP,
                    input[i].is_tla,
                    input[i].is_ambiguous,
                ));
                i += num;
            } else {
                out.push(input[i].clone());
                i += 1;
            }
        }
        if out.len() != n {
            *line = out;
        }
    }
}

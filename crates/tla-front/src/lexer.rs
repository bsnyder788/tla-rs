//! TLA+ lexer: a port of the token manager generated from SANY's JavaCC
//! grammar `javacc/tla+.jj` (lexical states DEFAULT / PRAGMA / SPEC and the
//! comment states).
//!
//! Tokens carry 1-based line/column positions (tab stops every 8 columns, as
//! in JavaCC's `SimpleCharStream`); the parser relies on columns for bulleted
//! conjunction/disjunction lists. `end_col` is exclusive.
//!
//! Operator spellings are normalised to the canonical names used by the Rust
//! AST (see [`canonical_op`] and `docs/SANY_STATUS.md` for the mapping to
//! SANY's internal canonical names, e.g. `/\` here is `\land` in SANY).

use std::fmt;

/// Kind of a proof-step token (SANY's `ProofStepLexeme` & friends).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepTok {
    /// `<1>2`, `<1>a` (ProofStepLexeme)
    Numbered,
    /// `<*>a`, `<+>a` (ProofImplicitStepLexeme)
    Implicit,
    /// `<1>2.`, `<*>a..` (ProofStepDotLexeme)
    Dot,
    /// `<1>`, `<*>`, `<+>` (BareLevelLexeme)
    Bare,
    /// `<1>.`, `<1>*.`, `<1>-` (UnnumberedStepLexeme)
    Unnumbered,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    /// Identifier (also `@`, `TRUE`, `BOOLEAN`, `ℕ`, ... which SANY lexes as
    /// identifiers).
    Ident(String),
    /// Numeric literal, converted to decimal digits (may be large). The raw
    /// spelling is in [`Token::image`].
    Number(String),
    Str(String),
    /// A reserved word in canonical spelling (`CONSTANTS` -> `CONSTANT`,
    /// `LEMMA` -> `PROPOSITION`, `AXIOM` -> `ASSUMPTION`, `DEFS` -> `DEF`, ...).
    /// Also the word operators `ENABLED UNCHANGED SUBSET UNION DOMAIN`.
    Kw(&'static str),
    /// An operator or punctuation symbol in canonical (Rust AST) spelling.
    Sym(String),
    /// Proof step label, raw image (e.g. `<1>2.`).
    Step(StepTok, String),
    /// `---- MODULE` (SANY's `_BM0/_BM1/_BM2`).
    BeginModule,
    /// `----` separator line (4 or more dashes).
    Sep,
    /// `====` end of module (4 or more equals).
    End,
    /// SANY's (normally fictitious) `-|-` DEFBREAK token.
    DefBreak,
    /// `x./\` or `x.\/` (SANY's unusable BAND/BOR tokens).
    BandBor,
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
    /// The token text as written.
    pub image: String,
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Ident(s) => write!(f, "{}", s),
            Tok::Number(s) => write!(f, "{}", s),
            Tok::Str(s) => write!(f, "\"{}\"", s),
            Tok::Kw(s) => write!(f, "{}", s),
            Tok::Sym(s) => write!(f, "{}", s),
            Tok::Step(_, s) => write!(f, "{}", s),
            Tok::BeginModule => write!(f, "---- MODULE"),
            Tok::Sep => write!(f, "----"),
            Tok::End => write!(f, "===="),
            Tok::DefBreak => write!(f, "Beginning of definition"),
            Tok::BandBor => write!(f, "<BAND/BOR>"),
            Tok::Eof => write!(f, "<EOF>"),
        }
    }
}

/// Reserved words of the SPEC lexical state and their canonical token.
const KEYWORDS: &[(&str, &str)] = &[
    ("ACTION", "ACTION"),
    ("ACTIONS", "ACTION"),
    ("ASSUME", "ASSUME"),
    ("ASSUMPTION", "ASSUMPTION"),
    ("AXIOM", "ASSUMPTION"),
    ("CASE", "CASE"),
    ("CHOOSE", "CHOOSE"),
    ("CONSTANT", "CONSTANT"),
    ("CONSTANTS", "CONSTANT"),
    ("ELSE", "ELSE"),
    ("EXCEPT", "EXCEPT"),
    ("EXTENDS", "EXTENDS"),
    ("IF", "IF"),
    ("INSTANCE", "INSTANCE"),
    ("LET", "LET"),
    ("IN", "IN"),
    ("LOCAL", "LOCAL"),
    ("MODULE", "MODULE"),
    ("NEW", "NEW"),
    ("OTHER", "OTHER"),
    ("PROPOSITION", "PROPOSITION"),
    ("LEMMA", "PROPOSITION"),
    ("COROLLARY", "PROPOSITION"),
    ("THEN", "THEN"),
    ("BY", "BY"),
    ("ONLY", "ONLY"),
    ("DEFINE", "DEFINE"),
    ("DEF", "DEF"),
    ("DEFS", "DEF"),
    ("THEOREM", "THEOREM"),
    ("USE", "USE"),
    ("HIDE", "HIDE"),
    ("HAVE", "HAVE"),
    ("OBVIOUS", "OBVIOUS"),
    ("OMITTED", "OMITTED"),
    ("LAMBDA", "LAMBDA"),
    ("TAKE", "TAKE"),
    ("PROOF", "PROOF"),
    ("PROVE", "PROVE"),
    ("QED", "QED"),
    ("RECURSIVE", "RECURSIVE"),
    ("STATE", "STATE"),
    ("TEMPORAL", "TEMPORAL"),
    ("TEMPORALS", "TEMPORAL"),
    ("PICK", "PICK"),
    ("WITNESS", "WITNESS"),
    ("SUFFICES", "SUFFICES"),
    ("VARIABLE", "VARIABLE"),
    ("VARIABLES", "VARIABLE"),
    ("WITH", "WITH"),
    ("ENABLED", "ENABLED"),
    ("UNCHANGED", "UNCHANGED"),
    ("SUBSET", "SUBSET"),
    ("UNION", "UNION"),
    ("DOMAIN", "DOMAIN"),
];

/// The reserved words exactly as SANY reserves them (spellings).
pub fn reserved_words() -> impl Iterator<Item = &'static str> {
    KEYWORDS.iter().map(|(k, _)| *k).chain(["WF_", "SF_"])
}

fn keyword(s: &str) -> Option<&'static str> {
    KEYWORDS.iter().find(|(k, _)| *k == s).map(|(_, c)| *c)
}

/// Backslash words and their canonical (Rust AST) spelling.
const BACKSLASH_OPS: &[(&str, &str)] = &[
    ("\\land", "/\\"),
    ("\\lor", "\\/"),
    ("\\lnot", "~"),
    ("\\neg", "~"),
    ("\\in", "\\in"),
    ("\\notin", "\\notin"),
    ("\\cup", "\\union"),
    ("\\union", "\\union"),
    ("\\cap", "\\intersect"),
    ("\\intersect", "\\intersect"),
    ("\\subseteq", "\\subseteq"),
    ("\\subset", "\\subset"),
    ("\\supseteq", "\\supseteq"),
    ("\\supset", "\\supset"),
    ("\\equiv", "<=>"),
    ("\\leq", "<="),
    ("\\geq", ">="),
    ("\\X", "\\X"),
    ("\\times", "\\X"),
    ("\\div", "\\div"),
    ("\\o", "\\o"),
    ("\\circ", "\\o"),
    ("\\cdot", "\\cdot"),
    ("\\approx", "\\approx"),
    ("\\asymp", "\\asymp"),
    ("\\bigcirc", "\\bigcirc"),
    ("\\bullet", "\\bullet"),
    ("\\cong", "\\cong"),
    ("\\doteq", "\\doteq"),
    ("\\gg", "\\gg"),
    ("\\ll", "\\ll"),
    ("\\prec", "\\prec"),
    ("\\preceq", "\\preceq"),
    ("\\propto", "\\propto"),
    ("\\sim", "\\sim"),
    ("\\simeq", "\\simeq"),
    ("\\sqcap", "\\sqcap"),
    ("\\sqcup", "\\sqcup"),
    ("\\sqsubset", "\\sqsubset"),
    ("\\sqsubseteq", "\\sqsubseteq"),
    ("\\sqsupset", "\\sqsupset"),
    ("\\sqsupseteq", "\\sqsupseteq"),
    ("\\star", "\\star"),
    ("\\succ", "\\succ"),
    ("\\succeq", "\\succeq"),
    ("\\uplus", "\\uplus"),
    ("\\wr", "\\wr"),
    ("\\oplus", "(+)"),
    ("\\ominus", "(-)"),
    ("\\odot", "(.)"),
    ("\\oslash", "(/)"),
    ("\\otimes", "(\\X)"),
    ("\\A", "\\A"),
    ("\\E", "\\E"),
    ("\\forall", "\\A"),
    ("\\exists", "\\E"),
    ("\\AA", "\\AA"),
    ("\\EE", "\\EE"),
];

/// ASCII symbolic tokens (operators and punctuation) and their canonical spelling.
const SYMBOLS: &[(&str, &str)] = &[
    ("[]ASSUME", "[]ASSUME"),
    ("[]PROVE", "[]PROVE"),
    ("(\\X)", "(\\X)"),
    ("-+->", "-+->"),
    ("<=>", "<=>"),
    ("|->", "|->"),
    ("::=", "::="),
    ("...", "..."),
    ("(+)", "(+)"),
    ("(-)", "(-)"),
    ("(.)", "(.)"),
    ("(/)", "(/)"),
    (">>_", ">>_"),
    ("-|-", "-|-"),
    ("]_", "]_"),
    ("==", "=="),
    ("=>", "=>"),
    ("=<", "<="),
    ("=|", "=|"),
    ("<=", "<="),
    (">=", ">="),
    ("/=", "/="),
    ("/\\", "/\\"),
    ("\\/", "\\/"),
    ("<<", "<<"),
    (">>", ">>"),
    ("<>", "<>"),
    ("[]", "[]"),
    ("->", "->"),
    ("<-", "<-"),
    ("::", "::"),
    (":=", ":="),
    (":>", ":>"),
    ("<:", "<:"),
    ("..", ".."),
    ("++", "++"),
    ("--", "--"),
    ("**", "**"),
    ("//", "//"),
    ("^^", "^^"),
    ("||", "||"),
    ("&&", "&&"),
    ("$$", "$$"),
    ("??", "??"),
    ("%%", "%%"),
    ("@@", "@@"),
    ("!!", "!!"),
    ("|-", "|-"),
    ("|=", "|="),
    ("-|", "-|"),
    ("~>", "~>"),
    ("^+", "^+"),
    ("^*", "^*"),
    ("^#", "^#"),
    ("##", "##"),
    ("-.", "-."),
    ("(", "("),
    (")", ")"),
    ("[", "["),
    ("]", "]"),
    ("{", "{"),
    ("}", "}"),
    (",", ","),
    (":", ":"),
    ("!", "!"),
    ("'", "'"),
    ("=", "="),
    ("#", "/="),
    ("<", "<"),
    (">", ">"),
    ("+", "+"),
    ("-", "-"),
    ("*", "*"),
    ("/", "/"),
    ("\\", "\\"),
    ("^", "^"),
    ("|", "|"),
    ("&", "&"),
    ("$", "$"),
    ("%", "%"),
    ("~", "~"),
    (".", "."),
    ("_", "_"),
];

/// Unicode token spellings (`tla+.jj` and `Operators.OperatorSynonyms`).
const UNICODE: &[(char, &str)] = &[
    ('∀', "\\A"),
    ('∃', "\\E"),
    ('≜', "=="),
    ('⟨', "<<"),
    ('⟩', ">>"),
    ('→', "->"),
    ('←', "<-"),
    ('↦', "|->"),
    ('∷', "::"),
    ('□', "[]"),
    ('◇', "<>"),
    ('¬', "~"),
    ('∧', "/\\"),
    ('∨', "\\/"),
    ('∈', "\\in"),
    ('⁺', "^+"),
    ('≈', "\\approx"),
    ('≔', ":="),
    ('≍', "\\asymp"),
    ('◯', "\\bigcirc"),
    ('⩴', "::="),
    ('●', "\\bullet"),
    ('∩', "\\intersect"),
    ('⋅', "\\cdot"),
    ('∘', "\\o"),
    ('≅', "\\cong"),
    ('∪', "\\union"),
    ('÷', "\\div"),
    ('≐', "\\doteq"),
    ('‥', ".."),
    ('…', "..."),
    ('≡', "<=>"),
    ('‼', "!!"),
    ('≥', ">="),
    ('≫', "\\gg"),
    ('⇔', "<=>"),
    ('⇒', "=>"),
    ('⫤', "=|"),
    ('↝', "~>"),
    ('≤', "<="),
    ('≪', "\\ll"),
    ('⊣', "-|"),
    ('≠', "/="),
    ('∉', "\\notin"),
    ('⊙', "(.)"),
    ('⊖', "(-)"),
    ('⊕', "(+)"),
    ('⊘', "(/)"),
    ('⊗', "(\\X)"),
    ('⇸', "-+->"),
    ('≺', "\\prec"),
    ('⪯', "\\preceq"),
    ('∝', "\\propto"),
    ('⁇', "??"),
    ('⊨', "|="),
    ('⊢', "|-"),
    ('∼', "\\sim"),
    ('≃', "\\simeq"),
    ('⊓', "\\sqcap"),
    ('⊔', "\\sqcup"),
    ('⊏', "\\sqsubset"),
    ('⊑', "\\sqsubseteq"),
    ('⊐', "\\sqsupset"),
    ('⊒', "\\sqsupseteq"),
    ('⋆', "\\star"),
    ('⊂', "\\subset"),
    ('⊆', "\\subseteq"),
    ('≻', "\\succ"),
    ('⪰', "\\succeq"),
    ('⊃', "\\supset"),
    ('⊇', "\\supseteq"),
    ('×', "\\X"),
    ('⊎', "\\uplus"),
    ('‖', "||"),
    ('≀', "\\wr"),
];

/// Canonical (Rust AST) spelling of an operator symbol written in any of its
/// ASCII, backslash or Unicode forms. Returns `None` for non-operators.
pub fn canonical_op(s: &str) -> Option<&'static str> {
    if let Some((_, c)) = BACKSLASH_OPS.iter().find(|(k, _)| *k == s) {
        return Some(c);
    }
    if let Some((_, c)) = SYMBOLS.iter().find(|(k, _)| *k == s) {
        return Some(c);
    }
    let mut it = s.chars();
    if let (Some(ch), None) = (it.next(), it.next()) {
        if let Some((_, c)) = UNICODE.iter().find(|(k, _)| *k == ch) {
            return Some(c);
        }
    }
    match s {
        "ENABLED" | "UNCHANGED" | "SUBSET" | "UNION" | "DOMAIN" => keyword(s),
        _ => None,
    }
}

#[derive(Debug, Clone)]
pub struct LexError {
    pub msg: String,
    pub line: u32,
    pub col: u32,
}

pub struct Lexer<'a> {
    src: &'a [u8],
    pos: usize,
    line: u32,
    col: u32,
    /// The position JavaCC's `SimpleCharStream` gives the last character
    /// read (that of the `<EOF>` token): a tab's is the last column it
    /// spans, a line terminator's the column after the line's last char.
    last: Option<(u32, u32)>,
    /// When set, the comments (JavaCC special tokens) seen since the last
    /// token, and the comments preceding each token produced so far.
    comments: Option<(Vec<String>, Vec<Vec<String>>)>,
}

/// JavaCC's `TokenMgrError.addEscapes`.
fn add_escapes(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '\u{8}' => out.push_str("\\b"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\u{c}' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            '"' => out.push_str("\\\""),
            '\'' => out.push_str("\\'"),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let mut b = [0u16; 2];
                for u in c.encode_utf16(&mut b) {
                    out.push_str(&format!("\\u{:04x}", u));
                }
            }
            c => out.push(c),
        }
    }
    out
}

fn is_letter(c: u8) -> bool {
    c.is_ascii_alphabetic()
}
fn is_ident_char(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

impl<'a> Lexer<'a> {
    pub fn new(src: &'a str) -> Self {
        Lexer {
            src: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
            last: None,
            comments: None,
        }
    }

    /// Record a comment special token `src[start..end]`.
    fn special(&mut self, start: usize, end: usize) {
        if let Some((cur, _)) = &mut self.comments {
            cur.push(String::from_utf8_lossy(&self.src[start..end]).into_owned());
        }
    }

    fn peek(&self, off: usize) -> u8 {
        *self.src.get(self.pos + off).unwrap_or(&0)
    }

    fn at_end(&self) -> bool {
        self.pos >= self.src.len()
    }

    fn bump(&mut self) -> u8 {
        let c = self.peek(0);
        self.pos += 1;
        if c == b'\n' {
            self.last = Some((self.line, self.col));
            self.line += 1;
            self.col = 1;
        } else if c == b'\r' {
            self.last = Some((self.line, self.col));
            // JavaCC treats "\r" (and "\r\n") as a line terminator.
            if self.peek(0) != b'\n' {
                self.line += 1;
                self.col = 1;
            } else {
                // The "\n" of "\r\n" is in the next column.
                self.col += 1;
            }
        } else if c == b'\t' {
            // SANY (JavaCC SimpleCharStream) uses a tab size of 8.
            let c0 = self.col - 1;
            self.col = c0 + (8 - (c0 % 8)) + 1;
            self.last = Some((self.line, self.col - 1));
        } else if (c & 0xC0) == 0x80 {
            // UTF-8 continuation byte: does not advance the column.
        } else {
            self.last = Some((self.line, self.col));
            self.col += 1;
        }
        c
    }

    /// JavaCC's `TokenMgrError.LexicalError` for an unexpected end of
    /// input: positioned after the last character read (the start of the
    /// next line, column 0, after a line terminator).
    fn eof_lex_err(&self) -> LexError {
        let (l, c) = self.eof_pos();
        let nl = matches!(self.src.last(), Some(b'\n' | b'\r'));
        let (line, col) = if nl { (l + 1, 0) } else { (l, c + 1) };
        LexError {
            msg: format!(
                "Lexical error at line {}, column {}.  Encountered: <EOF> after : \"\"",
                line, col
            ),
            line,
            col,
        }
    }

    /// The position of the `<EOF>` token at the end of the input.
    fn eof_pos(&self) -> (u32, u32) {
        self.last.unwrap_or((self.line, self.col))
    }

    fn bump_n(&mut self, n: usize) {
        for _ in 0..n {
            self.bump();
        }
    }

    fn starts_with(&self, s: &str) -> bool {
        self.src[self.pos..].starts_with(s.as_bytes())
    }

    fn cur_char(&self) -> Option<char> {
        std::str::from_utf8(&self.src[self.pos..(self.pos + 4).min(self.src.len())])
            .ok()
            .or_else(|| {
                let l = utf8_len(self.peek(0));
                std::str::from_utf8(&self.src[self.pos..(self.pos + l).min(self.src.len())]).ok()
            })
            .and_then(|s| s.chars().next())
    }

    fn lex_err(&self, ch: Option<char>) -> LexError {
        let enc = match ch {
            Some(c) => format!("\"{}\" ({}),", add_escapes(&c.to_string()), c as u32),
            None => "<EOF>".to_string(),
        };
        LexError {
            msg: format!(
                "Lexical error at line {}, column {}.  Encountered: {} after : \"\"",
                self.line, self.col, enc
            ),
            line: self.line,
            col: self.col,
        }
    }

    /// Length of a `----+ *MODULE` header starting at the current position (0 if none).
    fn module_header_len(&self) -> usize {
        let rest = &self.src[self.pos..];
        let mut i = 0;
        while i < rest.len() && rest[i] == b'-' {
            i += 1;
        }
        if i < 4 {
            return 0;
        }
        while i < rest.len() && rest[i] == b' ' {
            i += 1;
        }
        if rest[i..].starts_with(b"MODULE") {
            i + 6
        } else {
            0
        }
    }

    /// DEFAULT/PRAGMA lexical states: skip text before the first `---- MODULE`.
    fn skip_to_module_start(&mut self) {
        while !self.at_end() {
            if self.module_header_len() > 0 {
                return;
            }
            self.bump();
        }
    }

    fn skip_ws_and_comments(&mut self) -> Result<(), LexError> {
        loop {
            let c = self.peek(0);
            if c == b' ' || c == b'\t' || c == b'\n' || c == b'\r' {
                self.bump();
            } else if c == b'\\' && self.peek(1) == b'*' {
                let start = self.pos;
                while !self.at_end() && self.peek(0) != b'\n' && self.peek(0) != b'\r' {
                    self.bump();
                }
                if self.at_end() {
                    // An end-of-line comment needs its line terminator.
                    return Err(self.eof_lex_err());
                }
                if self.comments.is_some() && !self.at_end() {
                    // The special token includes the line terminator.
                    let n = if self.peek(0) == b'\r' && self.peek(1) == b'\n' {
                        2
                    } else {
                        1
                    };
                    self.special(start, self.pos + n);
                }
            } else if c == b'(' && self.peek(1) == b'*' {
                // SANY's IN_COMMENT/EMBEDDED states: every nested `(*` and
                // every `*)` ends a special token.
                let mut seg = self.pos;
                let mut seg_line = self.line;
                self.bump_n(2);
                let mut depth = 1;
                while depth > 0 {
                    if self.at_end() {
                        if self.pos == seg {
                            // The input ends between two special tokens:
                            // the token manager returns <EOF>.
                            return Ok(());
                        }
                        // TLAplusParser.parse: a lexical error at EOF is
                        // reported as an open comment if the unfinished
                        // token spans lines.
                        if self.eof_pos().0 == seg_line {
                            return Err(self.eof_lex_err());
                        }
                        return Err(LexError {
                            msg: format!("Lexical {{error: EOF reached, possibly open comment starting around line {}", seg_line),
                            line: seg_line,
                            col: 0,
                        });
                    }
                    if self.peek(0) == b'(' && self.peek(1) == b'*' {
                        self.bump_n(2);
                        depth += 1;
                        if self.comments.is_some() {
                            self.special(seg, self.pos);
                        }
                        seg = self.pos;
                        seg_line = self.line;
                    } else if self.peek(0) == b'*' && self.peek(1) == b')' {
                        self.bump_n(2);
                        depth -= 1;
                        if self.comments.is_some() {
                            self.special(seg, self.pos);
                        }
                        seg = self.pos;
                        seg_line = self.line;
                    } else {
                        self.bump();
                    }
                }
            } else {
                return Ok(());
            }
        }
    }

    /// Tokenize starting directly in the SPEC lexical state (no skipping of
    /// text before `---- MODULE`, no stop at the closing `====`).
    pub fn tokenize_fragment(mut self) -> Result<Vec<Token>, LexError> {
        let mut out = Vec::new();
        loop {
            self.skip_ws_and_comments()?;
            let (line, col) = (self.line, self.col);
            if self.at_end() {
                let (line, col) = self.eof_pos();
                out.push(Token {
                    tok: Tok::Eof,
                    line,
                    col,
                    end_line: line,
                    end_col: col,
                    image: String::new(),
                });
                return Ok(out);
            }
            let start = self.pos;
            let tok = self.next_tok()?;
            let image = String::from_utf8_lossy(&self.src[start..self.pos]).into_owned();
            out.push(Token {
                tok,
                line,
                col,
                end_line: self.line,
                end_col: self.col,
                image,
            });
        }
    }

    fn tokenize_collect(mut self) -> Result<(Vec<Token>, Vec<Vec<String>>), LexError> {
        let toks = self.tokenize_inner()?;
        let all = self.comments.take().map(|(_, a)| a).unwrap_or_default();
        Ok((toks, all))
    }

    pub fn tokenize(mut self) -> Result<Vec<Token>, LexError> {
        self.tokenize_inner()
    }

    fn tokenize_inner(&mut self) -> Result<Vec<Token>, LexError> {
        self.skip_to_module_start();
        let mut out = Vec::new();
        // Open MODULE headers minus closed modules; text after the root module's
        // closing `====` is not part of the token stream (the parser stops there).
        let mut depth: i32 = 0;
        loop {
            self.skip_ws_and_comments()?;
            let (line, col) = (self.line, self.col);
            if self.at_end() {
                let (line, col) = self.eof_pos();
                out.push(Token {
                    tok: Tok::Eof,
                    line,
                    col,
                    end_line: line,
                    end_col: col,
                    image: String::new(),
                });
                return Ok(out);
            }
            let start = self.pos;
            let tok = self.next_tok()?;
            match &tok {
                Tok::BeginModule => depth += 1,
                Tok::End => depth -= 1,
                _ => {}
            }
            let is_end = matches!(tok, Tok::End);
            let image = String::from_utf8_lossy(&self.src[start..self.pos]).into_owned();
            if let Some((cur, all)) = &mut self.comments {
                all.push(std::mem::take(cur));
            }
            out.push(Token {
                tok,
                line,
                col,
                end_line: self.line,
                end_col: self.col,
                image,
            });
            if is_end && depth <= 0 {
                let (line, col) = (self.line, self.col);
                out.push(Token {
                    tok: Tok::Eof,
                    line,
                    col,
                    end_line: line,
                    end_col: col,
                    image: String::new(),
                });
                return Ok(out);
            }
        }
    }

    fn next_tok(&mut self) -> Result<Tok, LexError> {
        let c = self.peek(0);
        let hl = self.module_header_len();
        if hl > 0 {
            self.bump_n(hl);
            return Ok(Tok::BeginModule);
        }
        if c == b'-' && self.starts_with("----") {
            while self.peek(0) == b'-' {
                self.bump();
            }
            return Ok(Tok::Sep);
        }
        if c == b'=' && self.starts_with("====") {
            while self.peek(0) == b'=' {
                self.bump();
            }
            return Ok(Tok::End);
        }
        if c == b'"' {
            return self.string();
        }
        if c == b'<' {
            if let Some((kind, n)) = self.step_token() {
                let img = String::from_utf8_lossy(&self.src[self.pos..self.pos + n]).into_owned();
                self.bump_n(n);
                return Ok(Tok::Step(kind, img));
            }
        }
        if c == b'@' && self.peek(1) != b'@' {
            self.bump();
            return Ok(Tok::Ident("@".into()));
        }
        if is_ident_char(c) {
            return Ok(self.word());
        }
        if c == b'\\' {
            if let Some(t) = self.backslash()? {
                return Ok(t);
            }
        }
        for (sym, canon) in SYMBOLS {
            if self.starts_with(sym) {
                self.bump_n(sym.len());
                return Ok(match *sym {
                    "-|-" => Tok::DefBreak,
                    "[]ASSUME" => Tok::Kw("[]ASSUME"),
                    "[]PROVE" => Tok::Kw("[]PROVE"),
                    _ => Tok::Sym(canon.to_string()),
                });
            }
        }
        if c >= 0x80 {
            let ch = self.cur_char();
            if let Some(ch) = ch {
                if ch == '⟩' && self.src[self.pos + ch.len_utf8()..].starts_with(b"_") {
                    self.bump_n(ch.len_utf8() + 1);
                    return Ok(Tok::Sym(">>_".into()));
                }
                if let Some((_, canon)) = UNICODE.iter().find(|(k, _)| *k == ch) {
                    self.bump_n(ch.len_utf8());
                    return Ok(Tok::Sym(canon.to_string()));
                }
                if matches!(ch, 'ℕ' | 'ℤ' | 'ℝ') {
                    self.bump_n(ch.len_utf8());
                    let s = ch.to_string();
                    crate::intern::intern(&s);
                    return Ok(Tok::Ident(s));
                }
            }
            return Err(self.lex_err(ch));
        }
        Err(self.lex_err(Some(c as char)))
    }

    /// Proof step tokens. Returns the kind and byte length of the longest match.
    fn step_token(&self) -> Option<(StepTok, usize)> {
        let s = &self.src[self.pos..];
        let mut i = 1;
        let implicit;
        if i < s.len() && (s[i] == b'*' || s[i] == b'+') {
            implicit = true;
            i += 1;
        } else {
            let st = i;
            while i < s.len() && s[i].is_ascii_digit() {
                i += 1;
            }
            if i == st {
                return None;
            }
            implicit = false;
        }
        if i >= s.len() || s[i] != b'>' {
            return None;
        }
        i += 1;
        let after = i;
        // ( LETTER | DIGIT | "_" )+  (no "_" for the implicit non-dot form)
        let mut j = after;
        while j < s.len() && (s[j].is_ascii_alphanumeric() || s[j] == b'_') {
            j += 1;
        }
        let mut best = (StepTok::Bare, after);
        if j > after {
            let named = &s[after..j];
            let mut k = j;
            while k < s.len() && s[k] == b'.' {
                k += 1;
            }
            if k > j {
                best = (StepTok::Dot, k);
            } else if !implicit {
                best = (StepTok::Numbered, j);
            } else {
                // ProofImplicitStepLexeme does not allow "_".
                let m = named
                    .iter()
                    .take_while(|c| c.is_ascii_alphanumeric())
                    .count();
                if m > 0 {
                    best = (StepTok::Implicit, after + m);
                }
            }
        } else if after < s.len() && (s[after] == b'*' || s[after] == b'-') {
            let mut k = after + 1;
            while k < s.len() && s[k] == b'.' {
                k += 1;
            }
            best = (StepTok::Unnumbered, k);
        } else if after < s.len() && s[after] == b'.' {
            let mut k = after;
            while k < s.len() && s[k] == b'.' {
                k += 1;
            }
            best = (StepTok::Unnumbered, k);
        }
        Some(best)
    }

    /// Identifiers, keywords, numbers, `WF_`/`SF_`, and BAND/BOR.
    fn word(&mut self) -> Tok {
        let s = &self.src[self.pos..];
        // BAND / BOR: (alnum)+ "./\" or ".\/" (see CASE1b/1c/2b/2c/6b/6c).
        let alnum = s.iter().take_while(|c| c.is_ascii_alphanumeric()).count();
        if alnum > 0 && (s[alnum..].starts_with(b"./\\") || s[alnum..].starts_with(b".\\/")) {
            let f = s[0];
            let ok = if f.is_ascii_digit() {
                true
            } else if f == b'W' || f == b'S' {
                alnum >= 2 && s[1] != b'F' && s[1] != b'_'
            } else {
                true
            };
            if ok {
                self.bump_n(alnum + 3);
                return Tok::BandBor;
            }
        }
        if s.starts_with(b"WF_") || s.starts_with(b"SF_") {
            let kw = if s[0] == b'W' { "WF_" } else { "SF_" };
            self.bump_n(3);
            return Tok::Kw(kw);
        }
        let run = s.iter().take_while(|c| is_ident_char(**c)).count();
        let has_letter = s[..run].iter().any(|c| is_letter(*c));
        if !has_letter {
            if s[0] == b'_' {
                self.bump();
                return Tok::Sym("_".into());
            }
            let n = s.iter().take_while(|c| c.is_ascii_digit()).count();
            let digits = String::from_utf8_lossy(&s[..n]).into_owned();
            self.bump_n(n);
            // SANY interns every token image as it parses.
            crate::intern::intern(&digits);
            return Tok::Number(strip_zeros(&digits));
        }
        let w = String::from_utf8_lossy(&s[..run]).into_owned();
        self.bump_n(run);
        if let Some(k) = keyword(&w) {
            return Tok::Kw(k);
        }
        if !matches!(w.as_str(), "TRUE" | "FALSE" | "BOOLEAN" | "STRING") {
            crate::intern::intern(&w);
        }
        Tok::Ident(w)
    }

    /// Backslash operators and based numbers (`\b101`, `\o17`, `\hFF`), by
    /// longest match. Returns `None` to fall through to the plain `\` token.
    fn backslash(&mut self) -> Result<Option<Tok>, LexError> {
        let s = &self.src[self.pos..];
        let mut best: Option<(usize, Tok)> = None;
        for (k, canon) in BACKSLASH_OPS {
            if s.starts_with(k.as_bytes()) && best.as_ref().map(|b| b.0 < k.len()).unwrap_or(true) {
                best = Some((k.len(), Tok::Sym(canon.to_string())));
            }
        }
        if s.len() > 2 {
            let radix = match s[1] {
                b'b' | b'B' => 2,
                b'o' | b'O' => 8,
                b'h' | b'H' => 16,
                _ => 0,
            };
            if radix > 0 {
                let n = s[2..]
                    .iter()
                    .take_while(|c| (**c as char).is_digit(radix))
                    .count();
                if n > 0 && best.as_ref().map(|b| b.0 < n + 2).unwrap_or(true) {
                    let digits = std::str::from_utf8(&s[2..2 + n]).unwrap();
                    let v = to_decimal(digits, radix);
                    best = Some((n + 2, Tok::Number(v)));
                }
            }
        }
        match best {
            Some((n, t)) => {
                self.bump_n(n);
                Ok(Some(t))
            }
            None => Ok(None),
        }
    }

    fn string(&mut self) -> Result<Tok, LexError> {
        let (sl, sc) = (self.line, self.col);
        let start = self.pos;
        self.bump();
        let mut s = String::new();
        loop {
            if self.at_end() || self.peek(0) == b'\n' || self.peek(0) == b'\r' {
                return Err(LexError {
                    msg: format!(
                        "Lexical error at line {}, column {}.  Encountered: {} after : \"{}\"",
                        self.line,
                        self.col,
                        if self.at_end() {
                            "<EOF>".to_string()
                        } else {
                            "\"\\n\" (10),".to_string()
                        },
                        add_escapes(&String::from_utf8_lossy(&self.src[start..self.pos]))
                    ),
                    line: sl,
                    col: sc,
                });
            }
            let c = self.peek(0);
            match c {
                b'"' => {
                    self.bump();
                    break;
                }
                b'\\' => {
                    let e = self.peek(1);
                    let ch = match e {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        b'f' => '\x0c',
                        _ => {
                            self.bump();
                            let mut e = self.lex_err(self.cur_char());
                            let after = String::from_utf8_lossy(&self.src[start..self.pos]);
                            e.msg = e.msg.replacen(
                                "after : \"\"",
                                &format!("after : \"{}\"", add_escapes(&after)),
                                1,
                            );
                            return Err(e);
                        }
                    };
                    self.bump_n(2);
                    s.push(ch);
                }
                _ => {
                    let len = utf8_len(c);
                    let start = self.pos;
                    self.bump_n(len);
                    s.push_str(
                        std::str::from_utf8(&self.src[start..(start + len).min(self.src.len())])
                            .unwrap_or("?"),
                    );
                }
            }
        }
        // The contents of a string literal are interned only when the
        // semantic phase creates its StringNode (see `intern_string_literals`).
        Ok(Tok::Str(s))
    }
}

fn strip_zeros(d: &str) -> String {
    let t = d.trim_start_matches('0');
    if t.is_empty() {
        "0".into()
    } else {
        t.into()
    }
}

/// Convert digits in `radix` to a decimal digit string (arbitrary size).
fn to_decimal(digits: &str, radix: u32) -> String {
    // Little-endian base-10^9 bignum.
    let mut limbs: Vec<u64> = vec![0];
    for ch in digits.chars() {
        let d = ch.to_digit(radix).unwrap() as u64;
        let mut carry = d;
        for l in limbs.iter_mut() {
            let v = *l * radix as u64 + carry;
            *l = v % 1_000_000_000;
            carry = v / 1_000_000_000;
        }
        while carry > 0 {
            limbs.push(carry % 1_000_000_000);
            carry /= 1_000_000_000;
        }
    }
    let mut s = limbs.last().unwrap().to_string();
    for l in limbs.iter().rev().skip(1) {
        s.push_str(&format!("{:09}", l));
    }
    s
}

fn utf8_len(first: u8) -> usize {
    if first < 0x80 {
        1
    } else if first >> 5 == 0b110 {
        2
    } else if first >> 4 == 0b1110 {
        3
    } else {
        4
    }
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, LexError> {
    Lexer::new(src).tokenize()
}

/// [`tokenize`], also returning for each token (except the final `Eof`) the
/// comments right before it (`SyntaxTreeNode.comments`: the images of the
/// JavaCC special tokens, a nested comment split at each inner `(*` and
/// `*)`, a `\*` comment including its line terminator).
pub fn tokenize_with_comments(src: &str) -> Result<(Vec<Token>, Vec<Vec<String>>), LexError> {
    let mut lx = Lexer::new(src);
    lx.comments = Some((vec![], vec![]));
    lx.tokenize_collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(s: &str) -> Vec<Tok> {
        tokenize(s).unwrap().into_iter().map(|t| t.tok).collect()
    }

    #[test]
    fn basic_module() {
        let t = toks("---- MODULE M ----\nEXTENDS Naturals\nx == 1 + \\h1F (* c (* n *) *)\n====\ntrailing junk");
        assert_eq!(
            t,
            vec![
                Tok::BeginModule,
                Tok::Ident("M".into()),
                Tok::Sep,
                Tok::Kw("EXTENDS"),
                Tok::Ident("Naturals".into()),
                Tok::Ident("x".into()),
                Tok::Sym("==".into()),
                Tok::Number("1".into()),
                Tok::Sym("+".into()),
                Tok::Number("31".into()),
                Tok::End,
                Tok::Eof
            ]
        );
    }

    #[test]
    fn subscripts_and_ops() {
        let t = toks("---- MODULE M ----\n[][Next]_vars /\\ WF_vars(A) \\land x' # y \\o z\n====");
        assert!(t.contains(&Tok::Sym("[]".into())));
        assert!(t.contains(&Tok::Sym("]_".into())));
        assert!(t.contains(&Tok::Kw("WF_")));
        assert!(t.contains(&Tok::Sym("/=".into())));
        assert!(t.contains(&Tok::Sym("\\o".into())));
        assert_eq!(
            t.iter().filter(|x| **x == Tok::Sym("/\\".into())).count(),
            2
        );
    }

    #[test]
    fn longest_match() {
        let t = toks("---- MODULE M ----\n\\inx \\mod \\o17 \\odot <1>2. <*> <1>a ====");
        assert_eq!(t[3], Tok::Sym("\\in".into()));
        assert_eq!(t[4], Tok::Ident("x".into()));
        assert_eq!(t[5], Tok::Sym("\\".into()));
        assert_eq!(t[6], Tok::Ident("mod".into()));
        assert_eq!(t[7], Tok::Number("15".into()));
        assert_eq!(t[8], Tok::Sym("(.)".into()));
        assert_eq!(t[9], Tok::Step(StepTok::Dot, "<1>2.".into()));
        assert_eq!(t[10], Tok::Step(StepTok::Bare, "<*>".into()));
        assert_eq!(t[11], Tok::Step(StepTok::Numbered, "<1>a".into()));
    }

    #[test]
    fn unicode() {
        let t = toks("---- MODULE M ----\nf ≜ ∀ x ∈ ℕ : ⟨x⟩ ≠ x ∧ ¬x\n====");
        assert_eq!(t[4], Tok::Sym("==".into()));
        assert_eq!(t[5], Tok::Sym("\\A".into()));
        assert_eq!(t[8], Tok::Ident("ℕ".into()));
        assert!(t.contains(&Tok::Sym("<<".into())));
        assert!(t.contains(&Tok::Sym("/=".into())));
        assert!(t.contains(&Tok::Sym("~".into())));
    }
}

//! Port of `pcal.Tokenize`: a TLA+ tokenizer used to read the expressions of
//! a PlusCal algorithm (up to a delimiting PlusCal token) and the PlusCal
//! tokens themselves (`GetAlgorithmToken`).

use crate::builtins::{is_builtin_prefix, is_builtin_symbol, is_string_char, symbol_type};
use crate::charreader::{PcalCharReader, EOF_CHAR};
use crate::debug::{PResult, PcalError};
use crate::expr::{TLAExpr, TLAToken, Tok};

// tla2tex.Token types
const T_BUILTIN: i32 = 1;
const T_NUMBER: i32 = 2;
const T_STRING: i32 = 3;
const T_IDENT: i32 = 4;
const T_DASHES: i32 = 6;
const T_END_MODULE: i32 = 7;
const T_PROLOG: i32 = 8;
const T_EPILOG: i32 = 9;

const MODULE: i32 = 1;
const TLA: i32 = 2;

const PROLOG: i32 = 1;
const PROLOG_DASH: i32 = 2;
const PROLOG_DASHES: i32 = 3;
const PROLOG_SPACES: i32 = 4;
const PROLOG_ID: i32 = 5;
const START: i32 = 6;
const ID: i32 = 7;
const NUM_OR_ID: i32 = 8;
const BS: i32 = 9;
const NUM: i32 = 10;
const NUM_OR_BI: i32 = 11;
const BSBUILT_IN: i32 = 12;
const BUILT_IN: i32 = 13;
const DASH1: i32 = 14;
const DASH2: i32 = 15;
const DASH3: i32 = 16;
const DASHES: i32 = 17;
const EQ1: i32 = 18;
const EQ2: i32 = 19;
const EQ3: i32 = 20;
const EQS: i32 = 21;
const LEFT_PAREN_S: i32 = 22;
const STRING_S: i32 = 23;
const ESC_STRING: i32 = 24;
const LINE_COMMENT: i32 = 25;
const LINE_COM_PAREN: i32 = 26;
const LINE_COM_STAR: i32 = 27;
const COMMENT: i32 = 28;
const COMMENT_STAR: i32 = 29;
const COMMENT_PAREN: i32 = 30;
const OR_COMMENT: i32 = 31;
const OR_COMMENT_PAREN: i32 = 32;
const OR_COMMENT_STAR: i32 = 33;
const EPILOG: i32 = 34;
const DONE: i32 = 35;

/// The static state of `pcal.Tokenize`.
pub struct Tokenizer {
    pub delimiter: String,
    pub delimiter_line: i32,
    pub delimiter_col: i32,
    vspec: Vec<Vec<Tok>>,
    linev: Vec<Tok>,
    next_char: char,
    get_line_correction: i32,
    token: String,
    token1: String,
    token2: String,
    token3: String,
    col1: i32,
    col2: i32,
    col3: i32,
    paren_depth: i32,
    in_quantifier: bool,
    cdepth: i32,
    mdepth: i32,
    col: i32,
    ncol: i32,
    state: i32,
    expr_end: bool,
    parse_expression: bool,
    in_define_block: bool,
    prev_token: String,
}

fn is_space(c: char) -> bool {
    c == ' ' || c == '\u{000C}' || c == '\r'
}
fn is_letter(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}
fn is_digit(c: char) -> bool {
    c.is_ascii_digit()
}

fn is_delimiter(tok: &str) -> bool {
    matches!(
        tok,
        ";" | "do"
            | "then"
            | ":="
            | "≔"
            | "begin"
            | "variable"
            | "variables"
            | "||"
            | "‖"
            | "end"
            | "else"
            | "elsif"
            | "if"
            | "either"
            | "or"
            | "while"
            | "with"
            | "call"
            | "return"
            | "goto"
            | "print"
            | "assert"
            | "skip"
            | "procedure"
            | "define"
            | "process"
            | "fair"
    )
}

impl Default for Tokenizer {
    fn default() -> Self {
        Self::new()
    }
}

impl Tokenizer {
    pub fn new() -> Self {
        Tokenizer {
            delimiter: String::new(),
            delimiter_line: 0,
            delimiter_col: 0,
            vspec: Vec::new(),
            linev: Vec::new(),
            next_char: '\0',
            get_line_correction: 0,
            token: String::new(),
            token1: String::new(),
            token2: String::new(),
            token3: String::new(),
            col1: 0,
            col2: 0,
            col3: 0,
            paren_depth: 0,
            in_quantifier: false,
            cdepth: 0,
            mdepth: 0,
            col: 0,
            ncol: 0,
            state: 0,
            expr_end: false,
            parse_expression: true,
            in_define_block: false,
            prev_token: " ".into(),
        }
    }

    fn skip_next_char(&mut self, r: &mut PcalCharReader) {
        self.ncol = r.get_column_number();
        self.next_char = r.get_next_char();
        self.get_line_correction = if self.next_char == '\n' { -1 } else { 0 };
    }

    fn add_next_char(&mut self, r: &mut PcalCharReader) {
        self.token.push(self.next_char);
        self.skip_next_char(r);
    }

    fn goto_start(&mut self) {
        self.state = START;
        self.col = self.ncol;
    }

    fn tokenizing_error(&self, r: &PcalCharReader, msg: &str) -> PcalError {
        PcalError::new(format!(
            "{} `{}' found at\n    line {}, column {}",
            msg,
            self.token,
            r.get_line_number() + 1,
            self.col + 1
        ))
    }

    fn start_new_line(&mut self) {
        let l = std::mem::take(&mut self.linev);
        self.vspec.push(l);
        self.col = 0;
    }

    fn token_out(&mut self, r: &mut PcalCharReader, typ: i32) -> PResult<()> {
        if self.parse_expression {
            if typ == T_BUILTIN || typ == T_NUMBER || typ == T_STRING || typ == T_IDENT {
                if typ != T_STRING
                    && ((is_delimiter(&self.token)
                        && !(typ == T_IDENT
                            && (self.prev_token == "."
                                || self.prev_token == "["
                                || self.prev_token == ",")))
                        || (((self.token == "," && !self.in_quantifier && !self.in_define_block)
                            || self.token == ")"
                            || self.token == "}")
                            && self.paren_depth == 0))
                {
                    if self.paren_depth != 0 {
                        return Err(self.tokenizing_error(
                            r,
                            "Expression with an unmatched (, [, {, or << followed by",
                        ));
                    }
                    if self.in_quantifier {
                        return Err(self.tokenizing_error(
                            r,
                            "Expression with \\A or \\E but no following `:` followed by",
                        ));
                    }
                    self.expr_end = true;
                    self.delimiter = self.token.clone();
                    self.delimiter_col = self.col;
                    self.delimiter_line = r.get_line_number();
                    if self.next_char == '\n' {
                        self.delimiter_line -= 1;
                    }
                    if !self.linev.is_empty() {
                        self.start_new_line();
                    }
                } else {
                    if typ == T_BUILTIN {
                        let st = match symbol_type(&self.token) {
                            Some(t) => t,
                            None => crate::debug::runtime_exception("NullPointerException"),
                        };
                        if st == crate::builtins::LEFT_PAREN {
                            self.paren_depth += 1;
                        }
                        if st == crate::builtins::RIGHT_PAREN {
                            self.paren_depth -= 1;
                            if self.paren_depth < 0 {
                                return Err(self.tokenizing_error(r, "Extra (unmatching)"));
                            }
                        }
                    }
                    if typ == T_STRING {
                        self.prev_token = " ".into();
                    } else {
                        self.prev_token = self.token.clone();
                    }
                    if (self.token == "\\A"
                        || self.token == "∀"
                        || self.token == "\\E"
                        || self.token == "∃")
                        && self.paren_depth == 0
                    {
                        self.in_quantifier = true;
                    }
                    if self.in_quantifier && self.token == ":" && self.paren_depth == 0 {
                        self.in_quantifier = false;
                    }
                    if !self.token.is_empty() || typ == T_STRING {
                        self.linev.push(
                            TLAToken::with_line(
                                &self.token,
                                self.col,
                                typ,
                                r.get_line_number() + self.get_line_correction,
                            )
                            .tok(),
                        );
                    }
                    self.token = String::new();
                }
            } else {
                return Err(self.tokenizing_error(r, "Illegal token in an expression"));
            }
        } else {
            self.expr_end = true;
            self.delimiter = self.token.clone();
            self.delimiter_col = self.col;
            self.delimiter_line = r.get_line_number();
            if self.next_char == '\n' {
                self.delimiter_line -= 1;
            }
            self.token = String::new();
        }
        Ok(())
    }

    pub fn tokenize_expr(&mut self, r: &mut PcalCharReader) -> PResult<TLAExpr> {
        self.inner_tokenize(r, true)
    }

    pub fn tokenize_define_block(&mut self, r: &mut PcalCharReader) -> PResult<TLAExpr> {
        let saved = self.in_define_block;
        self.in_define_block = true;
        let res = self.inner_tokenize(r, true);
        self.in_define_block = saved;
        res
    }

    pub fn get_algorithm_token(&mut self, r: &mut PcalCharReader) -> PResult<String> {
        self.inner_tokenize(r, false)?;
        Ok(self.delimiter.clone())
    }

    fn inner_tokenize(&mut self, r: &mut PcalCharReader, is_expr: bool) -> PResult<TLAExpr> {
        let mode = TLA;
        self.ncol = r.get_column_number();
        self.col = self.ncol;
        self.parse_expression = is_expr;
        self.prev_token = " ".into();
        self.vspec = Vec::new();
        self.linev = Vec::new();
        self.token = String::new();
        self.next_char = r.get_next_char();
        self.get_line_correction = if self.next_char == '\n' { -1 } else { 0 };
        self.paren_depth = 0;
        self.in_quantifier = false;
        self.state = START;
        self.expr_end = false;
        while self.state != DONE && !self.expr_end {
            let nc = self.next_char;
            match self.state {
                START => {
                    if is_space(nc) {
                        self.skip_next_char(r);
                        self.goto_start();
                    } else if is_letter(nc) {
                        self.add_next_char(r);
                        self.state = ID;
                    } else if nc == 'ℕ' || nc == 'ℤ' || nc == 'ℝ' {
                        self.add_next_char(r);
                        self.token_out(r, T_IDENT)?;
                        self.goto_start();
                    } else if is_digit(nc) {
                        self.add_next_char(r);
                        self.state = NUM_OR_ID;
                    } else if nc == '\\' {
                        self.add_next_char(r);
                        self.state = BS;
                    } else if nc == '-' {
                        self.add_next_char(r);
                        self.state = DASH1;
                    } else if nc == '=' {
                        self.add_next_char(r);
                        self.state = EQ1;
                    } else if nc == '(' {
                        self.skip_next_char(r);
                        self.state = LEFT_PAREN_S;
                    } else if nc == '"' {
                        self.skip_next_char(r);
                        self.state = STRING_S;
                    } else if nc == '\n' {
                        self.skip_next_char(r);
                        self.start_new_line();
                        self.goto_start();
                    } else if is_builtin_prefix(&nc.to_string()) {
                        self.add_next_char(r);
                        self.state = BUILT_IN;
                    } else if nc == EOF_CHAR {
                        if mode == MODULE {
                            return Err(PcalError::new("Input ended before end of module"));
                        }
                        self.state = DONE;
                    } else {
                        self.add_next_char(r);
                        return Err(self.tokenizing_error(r, "Illegal lexeme"));
                    }
                }
                ID => {
                    if self.token.chars().count() == 3
                        && (self.token == "WF_" || self.token == "SF_")
                    {
                        self.token_out(r, T_BUILTIN)?;
                        self.goto_start();
                    } else if is_letter(nc) || is_digit(nc) {
                        self.add_next_char(r);
                    } else if is_builtin_symbol(&self.token) {
                        if self.token == "MODULE" {
                            self.mdepth += 1;
                        }
                        self.token_out(r, T_BUILTIN)?;
                        self.goto_start();
                    } else {
                        self.token_out(r, T_IDENT)?;
                        self.goto_start();
                    }
                }
                NUM_OR_ID => {
                    if is_digit(nc) {
                        self.add_next_char(r);
                        self.state = NUM_OR_ID;
                    } else if is_letter(nc) {
                        self.add_next_char(r);
                        self.state = ID;
                    } else {
                        self.token_out(r, T_NUMBER)?;
                        self.goto_start();
                    }
                }
                BS => {
                    if matches!(nc, 'b' | 'B' | 'o' | 'O' | 'h' | 'H') {
                        self.add_next_char(r);
                        self.state = NUM_OR_BI;
                    } else if is_letter(nc) {
                        self.state = BSBUILT_IN;
                    } else if nc == '*' {
                        self.skip_next_char(r);
                        self.token = String::new();
                        self.state = LINE_COMMENT;
                    } else {
                        self.state = BUILT_IN;
                    }
                }
                NUM_OR_BI => {
                    if is_digit(nc) {
                        self.state = NUM;
                    } else {
                        self.state = BSBUILT_IN;
                    }
                }
                NUM => {
                    if is_digit(nc) {
                        self.add_next_char(r);
                        self.state = NUM;
                    } else if is_letter(nc) {
                        self.add_next_char(r);
                        if self.token.starts_with('\\') {
                            return Err(self.tokenizing_error(r, "Illegal lexeme"));
                        } else {
                            self.state = ID;
                        }
                    } else {
                        self.token_out(r, T_NUMBER)?;
                        self.goto_start();
                    }
                }
                BSBUILT_IN => {
                    if is_letter(nc) && nc != '_' {
                        self.add_next_char(r);
                        self.state = BSBUILT_IN;
                    } else if is_builtin_symbol(&self.token) {
                        self.token_out(r, T_BUILTIN)?;
                        self.goto_start();
                    } else {
                        return Err(self.tokenizing_error(r, "Illegal lexeme "));
                    }
                }
                BUILT_IN => {
                    let mut cand = self.token.clone();
                    cand.push(nc);
                    if is_builtin_prefix(&cand) {
                        self.add_next_char(r);
                    } else {
                        if !is_builtin_symbol(&self.token) {
                            r.backspace();
                            while !is_builtin_symbol(&self.token) {
                                r.backspace();
                                if self.token.is_empty() {
                                    return Err(self.tokenizing_error(r, "Illegal lexeme"));
                                }
                                self.token.pop();
                            }
                            self.skip_next_char(r);
                        }
                        self.token_out(r, T_BUILTIN)?;
                        self.goto_start();
                    }
                }
                DASH1 => {
                    if nc == '-' {
                        self.add_next_char(r);
                        self.state = DASH2;
                    } else {
                        self.state = BUILT_IN;
                    }
                }
                DASH2 => {
                    if nc == '-' {
                        self.add_next_char(r);
                        self.state = DASH3;
                    } else {
                        self.state = BUILT_IN;
                    }
                }
                DASH3 => {
                    if nc == '-' {
                        self.add_next_char(r);
                        self.state = DASHES;
                    } else {
                        return Err(self.tokenizing_error(r, "Illegal lexeme"));
                    }
                }
                DASHES => {
                    if nc == '-' {
                        self.add_next_char(r);
                        self.state = DASHES;
                    } else {
                        self.token_out(r, T_DASHES)?;
                        self.goto_start();
                    }
                }
                EQ1 => {
                    if nc == '=' {
                        self.add_next_char(r);
                        self.state = EQ2;
                    } else {
                        self.state = BUILT_IN;
                    }
                }
                EQ2 => {
                    if nc == '=' {
                        self.add_next_char(r);
                        self.state = EQ3;
                    } else {
                        self.state = BUILT_IN;
                    }
                }
                EQ3 => {
                    if nc == '=' {
                        self.add_next_char(r);
                        self.state = EQS;
                    } else {
                        return Err(self.tokenizing_error(r, "Illegal lexeme"));
                    }
                }
                EQS => {
                    if nc == '=' {
                        self.add_next_char(r);
                        self.state = EQS;
                    } else {
                        self.mdepth -= 1;
                        self.token_out(r, T_END_MODULE)?;
                        if self.mdepth > 0 || mode == TLA {
                            self.goto_start();
                        } else if self.mdepth == 0 {
                            self.state = EPILOG;
                        } else {
                            return Err(PcalError::new(format!(
                                "Extra end-of-module lexeme on line {}",
                                r.get_line_number() + 1
                            )));
                        }
                    }
                }
                LEFT_PAREN_S => {
                    if nc == '*' {
                        self.skip_next_char(r);
                        self.cdepth = 1;
                        self.state = COMMENT;
                    } else {
                        self.token = "(".into();
                        self.state = BUILT_IN;
                    }
                }
                STRING_S => {
                    if nc == '\\' {
                        self.add_next_char(r);
                        self.state = ESC_STRING;
                    } else if nc == '"' {
                        self.skip_next_char(r);
                        self.token_out(r, T_STRING)?;
                        self.goto_start();
                    } else if is_string_char(nc) {
                        self.add_next_char(r);
                        self.state = STRING_S;
                    } else {
                        self.add_next_char(r);
                        return Err(self.tokenizing_error(r, "Illegal character in string"));
                    }
                }
                ESC_STRING => {
                    if matches!(nc, '"' | '\\' | 't' | 'n' | 'f' | 'r') {
                        self.add_next_char(r);
                        self.state = STRING_S;
                    } else {
                        self.add_next_char(r);
                        return Err(
                            self.tokenizing_error(r, "Illegal character following \\ in string")
                        );
                    }
                }
                LINE_COMMENT => {
                    if nc == '(' {
                        self.skip_next_char(r);
                        self.state = LINE_COM_PAREN;
                    } else if nc == '*' && self.cdepth > 0 {
                        self.skip_next_char(r);
                        self.state = LINE_COM_STAR;
                    } else if nc == '\n' || nc == EOF_CHAR {
                        self.token = String::new();
                        self.cdepth = 0;
                        self.goto_start();
                    } else {
                        if self.cdepth == 0 {
                            self.add_next_char(r);
                        } else {
                            self.skip_next_char(r);
                        }
                        self.state = LINE_COMMENT;
                    }
                }
                LINE_COM_PAREN => {
                    if nc == '*' {
                        self.skip_next_char(r);
                        self.cdepth += 1;
                        self.state = LINE_COMMENT;
                    } else {
                        if self.cdepth == 0 {
                            self.token.push('(');
                        }
                        self.state = LINE_COMMENT;
                    }
                }
                LINE_COM_STAR => {
                    if nc == ')' {
                        self.skip_next_char(r);
                        self.cdepth -= 1;
                        crate::debug::assert_msg(self.cdepth >= 0, "case LINE_COM_STAR");
                        self.state = LINE_COMMENT;
                    } else {
                        if self.cdepth == 0 {
                            self.token.push('*');
                        }
                        self.state = LINE_COMMENT;
                    }
                }
                COMMENT => {
                    if nc == '*' {
                        self.skip_next_char(r);
                        self.state = COMMENT_STAR;
                    } else if nc == '(' {
                        self.skip_next_char(r);
                        self.state = COMMENT_PAREN;
                    } else if nc == '\n' {
                        self.token = String::new();
                        self.skip_next_char(r);
                        self.start_new_line();
                        self.state = OR_COMMENT;
                    } else if nc == EOF_CHAR {
                        return Err(PcalError::new("Input ended in the middle of a comment"));
                    } else if self.cdepth == 1 {
                        self.add_next_char(r);
                    } else {
                        self.skip_next_char(r);
                    }
                }
                COMMENT_STAR => {
                    if nc == ')' {
                        self.skip_next_char(r);
                        self.cdepth -= 1;
                        if self.cdepth == 0 {
                            self.token = String::new();
                            self.goto_start();
                        } else {
                            self.state = COMMENT;
                        }
                    } else {
                        if self.cdepth == 1 {
                            self.token.push('*');
                        }
                        self.state = COMMENT;
                    }
                }
                COMMENT_PAREN => {
                    if nc == '*' {
                        self.skip_next_char(r);
                        self.cdepth += 1;
                        self.state = COMMENT;
                    } else {
                        if self.cdepth == 1 {
                            self.token.push('(');
                        }
                        self.state = COMMENT;
                    }
                }
                OR_COMMENT => {
                    if nc == '*' {
                        self.skip_next_char(r);
                        self.state = OR_COMMENT_STAR;
                    } else if nc == '(' {
                        self.skip_next_char(r);
                        self.state = OR_COMMENT_PAREN;
                    } else if nc == '\n' {
                        self.token = String::new();
                        self.skip_next_char(r);
                        self.start_new_line();
                        self.state = OR_COMMENT;
                    } else if nc == EOF_CHAR {
                        return Err(PcalError::new(
                            "Input ended in the middle of a multi-line comment",
                        ));
                    } else if self.cdepth == 1 {
                        self.add_next_char(r);
                    } else {
                        self.skip_next_char(r);
                    }
                }
                OR_COMMENT_STAR => {
                    if nc == ')' {
                        self.skip_next_char(r);
                        self.cdepth -= 1;
                        crate::debug::assert(self.cdepth >= 0);
                        if self.cdepth == 0 {
                            self.token = String::new();
                            self.goto_start();
                        } else {
                            self.state = OR_COMMENT;
                        }
                    } else {
                        if self.cdepth == 1 {
                            self.token.push('*');
                        }
                        self.state = OR_COMMENT;
                    }
                }
                OR_COMMENT_PAREN => {
                    if nc == '*' {
                        self.skip_next_char(r);
                        self.cdepth += 1;
                        self.state = OR_COMMENT;
                    } else {
                        if self.cdepth == 1 {
                            self.token.push('(');
                        }
                        self.state = OR_COMMENT;
                    }
                }
                PROLOG => {
                    if nc == '-' {
                        self.token1 = self.token.clone();
                        self.col1 = self.col;
                        self.col = self.ncol;
                        self.token = "-".into();
                        self.skip_next_char(r);
                        self.state = PROLOG_DASH;
                    } else if nc == '\n' {
                        self.token_out(r, T_PROLOG)?;
                        self.skip_next_char(r);
                        self.start_new_line();
                    } else if nc == EOF_CHAR {
                        return Err(PcalError::new("Input ended before beginning of module"));
                    } else {
                        self.add_next_char(r);
                    }
                }
                PROLOG_DASH => {
                    crate::debug::assert(self.token.chars().count() <= 3);
                    if nc == '-' {
                        self.add_next_char(r);
                        if self.token.chars().count() == 4 {
                            self.state = PROLOG_DASHES;
                        }
                    } else {
                        self.token = format!("{}{}", self.token1, self.token);
                        self.col = self.col1;
                        self.state = PROLOG;
                    }
                }
                PROLOG_DASHES => {
                    if nc == '-' {
                        self.add_next_char(r);
                    } else {
                        self.token2 = self.token.clone();
                        self.col2 = self.col;
                        self.token = String::new();
                        self.col = self.ncol;
                        self.state = PROLOG_SPACES;
                    }
                }
                PROLOG_SPACES => {
                    if nc == ' ' {
                        self.add_next_char(r);
                    } else if is_letter(nc) {
                        self.token3 = self.token.clone();
                        self.col3 = self.ncol;
                        self.token = String::new();
                        self.state = PROLOG_ID;
                    } else {
                        self.token = format!("{}{}", self.token1, self.token2);
                        self.col = self.col1;
                        self.state = PROLOG;
                    }
                }
                PROLOG_ID => {
                    if is_letter(nc) {
                        self.add_next_char(r);
                    } else if self.token == "MODULE" {
                        self.token = self.token1.clone();
                        self.col = self.col1;
                        self.token_out(r, T_PROLOG)?;
                        self.token = self.token2.clone();
                        self.col = self.col2;
                        self.token_out(r, T_DASHES)?;
                        self.token = "MODULE".into();
                        self.col = self.col3;
                        self.token_out(r, T_BUILTIN)?;
                        self.token = String::new();
                        self.mdepth = 1;
                        self.goto_start();
                    } else {
                        self.token = format!("{}{}{}", self.token1, self.token2, self.token3);
                        self.col = self.col1;
                        self.state = PROLOG;
                    }
                }
                EPILOG => {
                    if nc == '\n' {
                        self.token_out(r, T_EPILOG)?;
                        self.skip_next_char(r);
                        self.start_new_line();
                    } else if nc == EOF_CHAR {
                        self.token_out(r, T_EPILOG)?;
                        self.state = DONE;
                    } else {
                        self.add_next_char(r);
                    }
                }
                _ => crate::debug::report_bug("Illegal state in TokenizeSpec.Tokenize"),
            }
        }
        if self.next_char != '\n' {
            r.backspace();
        }
        let mut rval = TLAExpr::from_lines(std::mem::take(&mut self.vspec));
        rval.normalize();
        Ok(rval)
    }
}

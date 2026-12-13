//! Ports of `tla2tex.CharReader` (+ `FileCharReader`, `VectorCharReader`)
//! and `tla2tex.TokenizeSpec`.
//!
//! Java keeps the tokenizer state in static fields that are *not* reset
//! between calls of `Tokenize` (e.g. `mdepth`, `cdepth`, the identifier
//! tables); [`TokState`] holds them and lives as long as the program run.

use std::collections::HashSet;

use crate::debug::{assert, assert_msg, report_bug, report_error};
use crate::jstr::{is_blank, jlen};
use crate::misc::{has_letter, is_digit, is_letter, is_space};
use crate::params::Params;
use crate::symbols::{
    self, can_precede_label, is_builtin_prefix_p, is_builtin_symbol, is_builtin_symbol_p,
};
use crate::token::{self, at, at_mut, Pos, Spec, Token};

/// `tla2tex.CharReader` over a list of lines.
pub struct CharReader {
    lines: Vec<Vec<char>>,
    next_line: usize,
    current: Option<Vec<char>>,
    uninitialized: bool,
    line: i32,
    column: usize,
    vcolumn: i32,
    tab_to_spaces: bool,
}

impl CharReader {
    /// `new FileCharReader(fileName)`.
    pub fn from_file(file_name: &str) -> CharReader {
        match std::fs::read(file_name) {
            Ok(b) => CharReader::from_lines(crate::jstr::java_lines(&crate::jstr::decode(&b)), 0),
            Err(_) => report_error(&format!("Input file {} not found.", file_name)),
        }
    }

    /// `new VectorCharReader(vec, firstLine)`.
    pub fn from_lines(lines: Vec<String>, first_line: i32) -> CharReader {
        CharReader {
            lines: lines.into_iter().map(|l| l.chars().collect()).collect(),
            next_line: 0,
            current: None,
            uninitialized: true,
            line: first_line,
            column: 0,
            vcolumn: 0,
            tab_to_spaces: false,
        }
    }

    fn inner_get_next_line(&mut self) -> Option<Vec<char>> {
        if self.next_line == self.lines.len() {
            return None;
        }
        self.next_line += 1;
        Some(std::mem::take(&mut self.lines[self.next_line - 1]))
    }

    pub fn get_line_number(&self) -> i32 {
        self.line
    }

    pub fn get_column_number(&self) -> i32 {
        self.vcolumn
    }

    pub fn get_next_char(&mut self) -> char {
        if self.uninitialized {
            self.current = self.inner_get_next_line();
            self.uninitialized = false;
        }
        let Some(cur) = &self.current else {
            return '\t';
        };
        if self.tab_to_spaces {
            self.vcolumn += 1;
            if self.vcolumn % 8 == 0 {
                self.tab_to_spaces = false;
            }
            return ' ';
        }
        if cur.len() == self.column {
            self.line += 1;
            self.column = 0;
            self.vcolumn = 0;
            self.current = self.inner_get_next_line();
            return '\n';
        }
        let c = cur[self.column];
        self.column += 1;
        self.vcolumn += 1;
        if c == '\t' {
            if self.vcolumn % 8 != 0 {
                self.tab_to_spaces = true;
            }
            return ' ';
        }
        c
    }

    pub fn backspace(&mut self) {
        if self.column == 0 {
            report_bug("CharReader.backspace trying to move past beginning of line");
        }
        self.column -= 1;
        self.vcolumn -= 1;
    }
}

// The modes.
pub const MODULE: i32 = 1;
pub const TLA: i32 = 2;
pub const PLUSCAL: i32 = 3;
pub const P_PLUSCAL: i32 = 4;

// Lexer states.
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
const LEFT_PAREN: i32 = 22;
const STRING: i32 = 23;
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
const ID_OR_PCAL_LABEL: i32 = 36;
const PCAL_LABEL: i32 = 37;
const C_DASH: i32 = 38;
const C_DASH_DASH: i32 = 39;
const GET_ALG_TOKEN: i32 = 40;
const GET_ALG_NAME: i32 = 41;

/// The static fields of `TokenizeSpec`.
pub struct TokState {
    ident_table: HashSet<String>,
    used_builtin_table: HashSet<String>,
    string_table: HashSet<String>,
    pub has_pcal: bool,
    pub is_c_syntax: bool,
    pub pcal_start: Option<Pos>,
    pub pcal_end: Option<Pos>,
    in_pcal: bool,
    can_be_label: bool,
    pseudo_com: bool,
    or_com: bool,
    vspec: Vec<Vec<Token>>,
    linev: Vec<Token>,
    next_char: char,
    token: String,
    token1: String,
    token2: String,
    token3: String,
    col1: i32,
    col2: i32,
    col3: i32,
    cdepth: i32,
    mdepth: i32,
    col: i32,
    ncol: i32,
    state: i32,
}

impl Default for TokState {
    fn default() -> Self {
        TokState {
            ident_table: HashSet::new(),
            used_builtin_table: HashSet::new(),
            string_table: HashSet::new(),
            has_pcal: false,
            is_c_syntax: false,
            pcal_start: None,
            pcal_end: None,
            in_pcal: false,
            can_be_label: false,
            pseudo_com: false,
            or_com: false,
            vspec: Vec::new(),
            linev: Vec::new(),
            next_char: '\0',
            token: String::new(),
            token1: String::new(),
            token2: String::new(),
            token3: String::new(),
            col1: 0,
            col2: 0,
            col3: 0,
            cdepth: 0,
            mdepth: 0,
            col: 0,
            ncol: 0,
            state: 0,
        }
    }
}

impl TokState {
    pub fn is_ident(&self, s: &str) -> bool {
        self.ident_table.contains(s)
    }
    pub fn is_used_builtin(&self, s: &str) -> bool {
        self.used_builtin_table.contains(s)
    }
    pub fn is_string(&self, s: &str) -> bool {
        self.string_table.contains(s)
    }

    /// `pcalEnd`, dereferenced (a `NullPointerException` if unset).
    pub fn pcal_end(&self) -> Pos {
        self.pcal_end.unwrap_or_else(|| crate::error::npe())
    }

    pub fn pcal_start(&self) -> Pos {
        self.pcal_start.unwrap_or_else(|| crate::error::npe())
    }

    fn skip_next_char(&mut self, r: &mut CharReader) {
        self.ncol = r.get_column_number();
        self.next_char = r.get_next_char();
    }

    fn add_next_char(&mut self, r: &mut CharReader) {
        self.token.push(self.next_char);
        self.skip_next_char(r);
    }

    fn goto_start(&mut self) {
        self.state = START;
        self.col = self.ncol;
    }

    fn token_out(&mut self, typ: i32) {
        if !self.token.is_empty() || typ == token::STRING {
            self.linev
                .push(Token::new(self.token.clone(), self.col, typ));
        }
        if typ == token::IDENT {
            self.ident_table.insert(self.token.clone());
        } else if typ == token::STRING {
            self.string_table.insert(self.token.clone());
            self.ident_table.insert(self.token.clone());
        } else if typ == token::BUILTIN {
            self.used_builtin_table.insert(self.token.clone());
        }
        self.token.clear();
        self.can_be_label = false;
    }

    fn comment_token_out(&mut self, subtype: i32) {
        self.linev.push(Token::comment(
            self.token.clone(),
            self.col,
            subtype,
            self.pseudo_com,
        ));
        self.pseudo_com = false;
        self.token.clear();
    }

    fn start_new_line(&mut self) {
        let l = std::mem::take(&mut self.linev);
        self.vspec.push(l);
        self.col = 0;
    }

    fn skip_space_and_newlines(&mut self, r: &mut CharReader) {
        let mut not_done = true;
        while not_done {
            while is_space(self.next_char) {
                self.skip_next_char(r);
            }
            if self.next_char == '\n' {
                self.skip_next_char(r);
                self.start_new_line();
            } else {
                not_done = false;
            }
            self.col = self.ncol;
            self.token.clear();
        }
    }

    fn get_next_token_position(&self) -> Pos {
        Pos::new(self.vspec.len() as i32, self.linev.len() as i32)
    }

    fn tokenizing_error(&self, r: &CharReader, msg: &str) -> ! {
        report_error(&format!(
            "{} `{}' found at\n    line {}, column {}",
            msg,
            self.token,
            r.get_line_number() + 1,
            self.col + 1
        ))
    }

    /// `TokenizeSpec.Tokenize`.
    pub fn tokenize(&mut self, reader: &mut CharReader, mode: i32) -> Spec {
        self.vspec = Vec::new();
        self.next_char = reader.get_next_char();
        self.has_pcal = false;
        self.is_c_syntax = false;
        self.pcal_start = None;
        self.pcal_end = None;
        self.in_pcal = false;
        self.can_be_label = false;
        self.pseudo_com = false;
        self.or_com = false;
        let mut brace_depth = 0i32;
        match mode {
            MODULE => self.state = PROLOG,
            TLA => self.state = START,
            PLUSCAL => {
                self.state = START;
                self.has_pcal = true;
                self.pcal_start = Some(Pos::new(0, 0));
                self.in_pcal = true;
                self.can_be_label = true;
                self.is_c_syntax = true;
            }
            P_PLUSCAL => {
                self.state = START;
                self.has_pcal = true;
                self.pcal_start = Some(Pos::new(0, 0));
                self.in_pcal = true;
                self.can_be_label = true;
            }
            _ => report_bug("TokenizeSpec.Tokenize called with illegal mode"),
        }
        let r = reader;
        while self.state != DONE {
            let nc = self.next_char;
            match self.state {
                START => {
                    if is_space(nc) {
                        self.skip_next_char(r);
                        self.goto_start();
                    } else if is_letter(nc) {
                        self.add_next_char(r);
                        self.state = ID;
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
                        self.state = LEFT_PAREN;
                    } else if nc == '"' {
                        self.skip_next_char(r);
                        self.state = STRING;
                    } else if nc == '\n' {
                        self.skip_next_char(r);
                        self.start_new_line();
                        self.goto_start();
                    } else if is_builtin_prefix_p(&nc.to_string(), self.in_pcal) {
                        self.add_next_char(r);
                        if !(self.in_pcal && mode == MODULE) {
                            self.state = BUILT_IN;
                        } else if self.token == "*" && self.next_char == ')' {
                            self.pcal_end = Some(self.get_next_token_position());
                            self.in_pcal = false;
                            self.token.clear();
                            self.goto_start();
                        } else if self.is_c_syntax {
                            if self.token == "{" {
                                self.token_out(token::BUILTIN);
                                self.can_be_label = true;
                                brace_depth += 1;
                                self.goto_start();
                            } else if self.token == "}" {
                                self.token_out(token::BUILTIN);
                                brace_depth -= 1;
                                if brace_depth != 0 {
                                    self.goto_start();
                                } else {
                                    self.col = self.ncol;
                                    self.in_pcal = false;
                                    self.cdepth = 1;
                                    self.pcal_end = Some(self.get_next_token_position());
                                    self.pseudo_com = true;
                                    self.state = COMMENT;
                                }
                            } else {
                                self.state = BUILT_IN;
                            }
                        } else {
                            self.state = BUILT_IN;
                        }
                    } else if nc == '\t' {
                        if mode == MODULE {
                            report_error("Input ended before end of module");
                        }
                        self.state = DONE;
                    } else {
                        self.add_next_char(r);
                        self.tokenizing_error(r, "Illegal lexeme");
                    }
                }
                ID => {
                    if jlen(&self.token) == 3 && (self.token == "WF_" || self.token == "SF_") {
                        self.token_out(token::BUILTIN);
                        self.goto_start();
                    } else if is_letter(nc) || is_digit(nc) {
                        self.add_next_char(r);
                    } else if is_builtin_symbol_p(&self.token, self.in_pcal) {
                        if self.token == "MODULE" {
                            self.mdepth += 1;
                            self.token_out(token::BUILTIN);
                            self.goto_start();
                        } else if self.in_pcal
                            && self.token == "algorithm"
                            && !self.is_c_syntax
                            && mode == MODULE
                        {
                            self.token_out(token::BUILTIN);
                            self.col = self.ncol;
                            self.pcal_end = Some(self.get_next_token_position());
                            self.cdepth = 1;
                            self.in_pcal = false;
                            self.pseudo_com = true;
                            self.state = COMMENT;
                        } else {
                            let cbl = self.in_pcal && can_precede_label(&self.token);
                            self.token_out(token::BUILTIN);
                            self.can_be_label = cbl;
                            self.goto_start();
                        }
                    } else if self.in_pcal && self.can_be_label {
                        self.token1 = self.token.clone();
                        self.col1 = self.col;
                        self.state = ID_OR_PCAL_LABEL;
                    } else {
                        self.token_out(token::IDENT);
                        self.goto_start();
                    }
                }
                ID_OR_PCAL_LABEL => {
                    while is_space(self.next_char) {
                        self.add_next_char(r);
                    }
                    if self.next_char == ':' {
                        self.add_next_char(r);
                        if self.next_char != '=' && self.next_char != ':' {
                            self.token1 = self.token.clone();
                            self.state = PCAL_LABEL;
                        } else {
                            r.backspace();
                            self.ncol -= 1;
                            self.next_char = ':';
                            self.token = self.token1.clone();
                            self.token_out(token::IDENT);
                            self.goto_start();
                        }
                    } else {
                        self.token = self.token1.clone();
                        self.token_out(token::IDENT);
                        self.goto_start();
                    }
                }
                PCAL_LABEL => {
                    while is_space(self.next_char) {
                        self.add_next_char(r);
                    }
                    if self.next_char == '+' || self.next_char == '-' {
                        self.add_next_char(r);
                        self.token_out(token::PCAL_LABEL);
                        self.goto_start();
                    } else {
                        self.token = self.token1.clone();
                        self.token_out(token::PCAL_LABEL);
                        self.goto_start();
                    }
                }
                NUM_OR_ID => {
                    if is_digit(nc) {
                        self.add_next_char(r);
                    } else if is_letter(nc) {
                        self.add_next_char(r);
                        self.state = ID;
                    } else {
                        self.token_out(token::NUMBER);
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
                        self.token.clear();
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
                    } else if is_letter(nc) {
                        self.add_next_char(r);
                        if self.token.starts_with('\\') {
                            self.tokenizing_error(r, "Illegal lexeme");
                        } else {
                            self.state = ID;
                        }
                    } else {
                        self.token_out(token::NUMBER);
                        self.goto_start();
                    }
                }
                BSBUILT_IN => {
                    if is_letter(nc) && nc != '_' {
                        self.add_next_char(r);
                    } else if is_builtin_symbol(&self.token) {
                        self.token_out(token::BUILTIN);
                        self.goto_start();
                    } else {
                        self.tokenizing_error(r, "Illegal lexeme ");
                    }
                }
                BUILT_IN => {
                    let mut cand = self.token.clone();
                    cand.push(nc);
                    if is_builtin_prefix_p(&cand, self.in_pcal) {
                        self.add_next_char(r);
                    } else {
                        if !is_builtin_symbol_p(&self.token, self.in_pcal) {
                            r.backspace();
                            while !is_builtin_symbol_p(&self.token, self.in_pcal) {
                                r.backspace();
                                if self.token.is_empty() {
                                    self.tokenizing_error(r, "Illegal lexeme");
                                }
                                self.token.pop();
                            }
                            self.next_char = r.get_next_char();
                        }
                        let saved = can_precede_label(&self.token);
                        self.token_out(token::BUILTIN);
                        self.can_be_label = saved;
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
                        self.tokenizing_error(r, "Illegal lexeme");
                    }
                }
                DASHES => {
                    if nc == '-' {
                        self.add_next_char(r);
                    } else {
                        self.token_out(token::DASHES);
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
                        self.tokenizing_error(r, "Illegal lexeme");
                    }
                }
                EQS => {
                    if nc == '=' {
                        self.add_next_char(r);
                    } else {
                        self.mdepth -= 1;
                        self.token_out(token::END_MODULE);
                        if self.mdepth > 0 || mode == TLA {
                            self.goto_start();
                        } else if self.mdepth == 0 {
                            self.state = EPILOG;
                        } else {
                            report_error(&format!(
                                "Extra end-of-module lexeme on line {}",
                                r.get_line_number() + 1
                            ));
                        }
                    }
                }
                LEFT_PAREN => {
                    if nc == '*' {
                        self.skip_next_char(r);
                        self.cdepth = 1;
                        self.state = COMMENT;
                    } else {
                        self.token = "(".into();
                        self.state = BUILT_IN;
                    }
                }
                STRING => {
                    if nc == '\\' {
                        self.add_next_char(r);
                        self.state = ESC_STRING;
                    } else if nc == '"' {
                        self.skip_next_char(r);
                        self.token_out(token::STRING);
                        self.goto_start();
                    } else if symbols::is_string_char(nc) {
                        self.add_next_char(r);
                    } else {
                        self.add_next_char(r);
                        self.tokenizing_error(r, "Illegal character in string");
                    }
                }
                ESC_STRING => {
                    if matches!(nc, '"' | '\\' | 't' | 'n' | 'f' | 'r') {
                        self.add_next_char(r);
                        self.state = STRING;
                    } else {
                        self.add_next_char(r);
                        self.tokenizing_error(r, "Illegal character following \\ in string");
                    }
                }
                LINE_COMMENT => {
                    if nc == '(' {
                        self.skip_next_char(r);
                        self.state = LINE_COM_PAREN;
                    } else if nc == '*' && self.cdepth > 0 {
                        self.skip_next_char(r);
                        self.state = LINE_COM_STAR;
                    } else if nc == '\n' || nc == '\t' {
                        self.comment_token_out(token::LINE);
                        self.cdepth = 0;
                        self.goto_start();
                    } else {
                        if self.cdepth == 0 {
                            self.add_next_char(r);
                        } else {
                            self.skip_next_char(r);
                        }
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
                        assert_msg(self.cdepth >= 0, "case LINE_COM_STAR");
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
                        self.comment_token_out(token::BEGIN_OVERRUN);
                        self.skip_next_char(r);
                        self.start_new_line();
                        self.state = OR_COMMENT;
                    } else if nc == '\t' {
                        report_error("Input ended in the middle of a comment");
                    } else if nc == '-' && self.cdepth == 1 && mode == MODULE && !self.has_pcal {
                        self.token1 = std::mem::take(&mut self.token);
                        self.col1 = self.col;
                        self.col = self.ncol;
                        self.or_com = false;
                        self.add_next_char(r);
                        self.state = C_DASH;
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
                            self.comment_token_out(token::NORMAL);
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
                C_DASH => {
                    if nc == '-' {
                        self.add_next_char(r);
                        self.state = C_DASH_DASH;
                    } else {
                        self.token = format!("{}{}", self.token1, self.token);
                        self.col = self.col1;
                        self.state = if self.or_com { OR_COMMENT } else { COMMENT };
                    }
                }
                C_DASH_DASH => {
                    while is_letter(self.next_char) {
                        self.add_next_char(r);
                    }
                    let is_algorithm = self.token == "--algorithm";
                    if is_algorithm || self.token == "--fair" {
                        if !is_blank(&self.token1) {
                            self.pseudo_com = true;
                            self.token2 = self.token.clone();
                            self.col2 = self.col;
                            self.token = self.token1.clone();
                            self.col = self.col1;
                            self.comment_token_out(if self.or_com {
                                token::END_OVERRUN
                            } else {
                                token::NORMAL
                            });
                            self.token = self.token2.clone();
                            self.col = self.col2;
                        }
                        self.has_pcal = true;
                        self.pcal_start = Some(self.get_next_token_position());
                        self.token_out(token::BUILTIN);
                        self.skip_space_and_newlines(r);
                        self.state = if is_algorithm {
                            GET_ALG_NAME
                        } else {
                            GET_ALG_TOKEN
                        };
                    } else {
                        self.token = format!("{}{}", self.token1, self.token);
                        self.col = self.col1;
                        self.state = COMMENT;
                    }
                }
                GET_ALG_TOKEN => {
                    while is_letter(self.next_char) {
                        self.add_next_char(r);
                    }
                    if self.token == "algorithm" {
                        self.token_out(token::BUILTIN);
                        self.skip_space_and_newlines(r);
                        self.state = GET_ALG_NAME;
                    } else {
                        self.pcal_end = Some(self.get_next_token_position());
                        self.pseudo_com = true;
                        self.state = COMMENT;
                    }
                }
                GET_ALG_NAME => {
                    while is_letter(self.next_char) || is_digit(self.next_char) {
                        self.add_next_char(r);
                    }
                    if has_letter(&self.token) {
                        self.token_out(token::IDENT);
                        self.skip_space_and_newlines(r);
                        self.is_c_syntax = self.next_char == '{';
                        self.cdepth = 0;
                        self.in_pcal = true;
                        brace_depth = 0;
                        self.goto_start();
                    } else {
                        self.pcal_end = Some(self.get_next_token_position());
                        self.pseudo_com = true;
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
                        self.comment_token_out(token::OVERRUN);
                        self.skip_next_char(r);
                        self.start_new_line();
                    } else if nc == '-' && self.cdepth == 1 && mode == MODULE && !self.has_pcal {
                        self.token1 = std::mem::take(&mut self.token);
                        self.col1 = self.col;
                        self.col = self.ncol;
                        self.or_com = true;
                        self.add_next_char(r);
                        self.state = C_DASH;
                    } else if nc == '\t' {
                        report_error("Input ended in the middle of a multi-line comment");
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
                        assert(self.cdepth >= 0);
                        if self.cdepth == 0 {
                            self.comment_token_out(token::END_OVERRUN);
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
                        self.token1 = std::mem::take(&mut self.token);
                        self.col1 = self.col;
                        self.col = self.ncol;
                        self.token = "-".into();
                        self.skip_next_char(r);
                        self.state = PROLOG_DASH;
                    } else if nc == '\n' {
                        self.token_out(token::PROLOG);
                        self.skip_next_char(r);
                        self.start_new_line();
                    } else if nc == '\t' {
                        report_error("Input ended before beginning of module");
                    } else {
                        self.add_next_char(r);
                    }
                }
                PROLOG_DASH => {
                    assert(jlen(&self.token) <= 3);
                    if nc == '-' {
                        self.add_next_char(r);
                        if jlen(&self.token) == 4 {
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
                        self.token2 = std::mem::take(&mut self.token);
                        self.col2 = self.col;
                        self.col = self.ncol;
                        self.state = PROLOG_SPACES;
                    }
                }
                PROLOG_SPACES => {
                    if nc == ' ' {
                        self.add_next_char(r);
                    } else if is_letter(nc) {
                        self.token3 = std::mem::take(&mut self.token);
                        self.col3 = self.ncol;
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
                        self.token_out(token::PROLOG);
                        self.token = self.token2.clone();
                        self.col = self.col2;
                        self.token_out(token::DASHES);
                        self.token = "MODULE".into();
                        self.col = self.col3;
                        self.token_out(token::BUILTIN);
                        self.token.clear();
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
                        self.token_out(token::EPILOG);
                        self.skip_next_char(r);
                        self.start_new_line();
                    } else if nc == '\t' {
                        self.token_out(token::EPILOG);
                        self.state = DONE;
                    } else {
                        self.add_next_char(r);
                    }
                }
                _ => report_bug("Illegal state in TokenizeSpec.Tokenize"),
            }
        }
        if self.has_pcal && self.pcal_end.is_none() {
            self.pcal_end = Some(Pos::new(i32::MAX, 0));
        }
        std::mem::take(&mut self.vspec)
    }

    /// `TokenizeSpec.FixPlusCal`.
    pub fn fix_pluscal(&self, spec: &mut Spec, is_tex: bool, p: &Params) {
        if !self.has_pcal {
            return;
        }
        let pcal_end = self.pcal_end();
        if p.comment_shading
            && p.no_pluscal_shading
            && (pcal_end.line as i64) < spec.len() as i64
            && (pcal_end.item as usize) < spec[pcal_end.line as usize].len()
        {
            let pl = pcal_end.line as usize;
            let pi = pcal_end.item as usize;
            let tok = at(spec, pcal_end);
            if tok.ttype == token::COMMENT && is_blank(&tok.string) {
                let rsubtype = tok.rsubtype();
                let mut newline: Vec<Token> = Vec::new();
                for (i, t) in spec[pl].iter().enumerate() {
                    if i != pi {
                        newline.push(t.clone());
                    }
                }
                if rsubtype == token::NORMAL {
                    spec[pl] = newline;
                } else if rsubtype == token::BEGIN_OVERRUN {
                    let mut next: Option<Token> = Some(spec[pl + 1][0].clone());
                    let mut next_line = pl + 1;
                    while let Some(n) = &next {
                        if !(n.ttype == token::COMMENT
                            && n.rsubtype() == token::OVERRUN
                            && is_blank(&n.string))
                        {
                            break;
                        }
                        next_line += 1;
                        if !spec[next_line + 1].is_empty() {
                            next = Some(spec[next_line][0].clone());
                        } else {
                            next = None;
                        }
                    }
                    if let Some(n) = &next {
                        if n.ttype == token::COMMENT
                            && is_blank(&n.string)
                            && n.rsubtype() == token::END_OVERRUN
                        {
                            spec[pl] = newline;
                            for l in spec.iter_mut().take(next_line).skip(pl + 1) {
                                *l = Vec::new();
                            }
                            let rest: Vec<Token> = spec[next_line][1..].to_vec();
                            spec[next_line] = rest;
                        }
                    }
                }
            }
        }

        if !self.is_c_syntax {
            return;
        }
        let mut pos = self.pcal_start;
        let mut beginning = !is_tex;
        if is_tex {
            if let Some(ps) = pos {
                let first = &at(spec, ps).string;
                if first == "--algorithm" || first == "--fair" {
                    beginning = true;
                }
            }
        }
        if beginning {
            while let Some(ps) = pos {
                let t = at(spec, ps);
                if t.ttype == token::BUILTIN && t.string == "{" {
                    break;
                }
                pos = self.next_token_pos(Some(ps), spec);
            }
        }
        if let Some(ps) = pos {
            pos = self.process_pcal_brace(ps, spec, is_tex);
        }
        if is_tex {
            while let Some(ps) = pos {
                pos = self.process_pcal_brace(ps, spec, is_tex);
            }
        }
    }

    /// `TokenizeSpec.ProcessPcalBrace`.
    pub fn process_pcal_brace(&self, pos: Pos, spec: &mut Spec, is_tex: bool) -> Option<Pos> {
        const CAN_BE_LBRACE: i32 = 1;
        const NOT_LBRACE: i32 = 2;
        const SEEKING_LPAREN: i32 = 3;
        const SEEKING_IDENT_LPAREN: i32 = 4;
        const AFTER_VAR_DECL: i32 = 5;
        const AFTER_COMMA: i32 = 6;

        at(spec, pos);
        let mut cur_pos = Some(pos);
        if !is_tex {
            at_mut(spec, pos).string = symbols::PCAL_LEFT_BRACE.into();
            cur_pos = self.next_non_comment(Some(pos), spec);
        }
        let mut pstate = CAN_BE_LBRACE;
        while let Some(cp) = cur_pos {
            let (ttype, tstring) = {
                let t = at(spec, cp);
                (t.ttype, t.string.clone())
            };
            match pstate {
                CAN_BE_LBRACE => {
                    if ttype == token::BUILTIN && tstring == "{" {
                        cur_pos = self.process_pcal_brace(cp, spec, false);
                    } else {
                        pstate = NOT_LBRACE;
                    }
                }
                NOT_LBRACE => {
                    if ttype == token::PCAL_LABEL {
                        pstate = CAN_BE_LBRACE;
                    } else if ttype == token::BUILTIN {
                        if matches!(tstring.as_str(), ";" | "else" | "either" | "or" | "define") {
                            pstate = CAN_BE_LBRACE;
                        } else if tstring == "}" {
                            at_mut(spec, cp).string = symbols::PCAL_RIGHT_BRACE.into();
                            return self.next_non_comment(Some(cp), spec);
                        } else if symbols::sym(&tstring).symbol_type == symbols::LEFT_PAREN {
                            let n = self.next_non_comment(Some(cp), spec);
                            cur_pos = self.skip_to_unmatched_end(n, spec, false);
                        } else if tstring == "variable" || tstring == "variables" {
                            pstate = AFTER_VAR_DECL;
                        } else if matches!(tstring.as_str(), "if" | "while" | "with" | "process") {
                            pstate = SEEKING_LPAREN;
                        } else if tstring == "procedure" || tstring == "macro" {
                            pstate = SEEKING_IDENT_LPAREN;
                        }
                    }
                    cur_pos = self.next_non_comment(cur_pos, spec);
                }
                SEEKING_LPAREN => {
                    if ttype == token::BUILTIN && tstring == "(" {
                        at_mut(spec, cp).string = symbols::PCAL_LEFT_PAREN.into();
                        let n = self.next_non_comment(Some(cp), spec);
                        cur_pos = self.skip_to_unmatched_end(n, spec, false);
                        if let Some(c2) = cur_pos {
                            let t = at_mut(spec, c2);
                            if t.ttype == token::BUILTIN && t.string == ")" {
                                t.string = symbols::PCAL_RIGHT_PAREN.into();
                            } else {
                                crate::debug::println(&format!("Error SEEKING_LPAREN at {}", c2));
                            }
                        }
                        pstate = CAN_BE_LBRACE;
                    } else {
                        crate::debug::println(&format!("Error SEEKING_LPAREN(2) at {}", cp));
                        pstate = NOT_LBRACE;
                    }
                    cur_pos = self.next_non_comment(cur_pos, spec);
                }
                SEEKING_IDENT_LPAREN => {
                    if ttype == token::IDENT {
                        pstate = SEEKING_LPAREN;
                    } else {
                        crate::debug::println(&format!("Error SEEKING_IDENT_LPAREN at {}", cp));
                        pstate = NOT_LBRACE;
                    }
                    cur_pos = self.next_non_comment(cur_pos, spec);
                }
                AFTER_VAR_DECL => {
                    if ttype == token::BUILTIN && (tstring == "," || tstring == ";") {
                        pstate = AFTER_COMMA;
                    } else if ttype == token::BUILTIN
                        && symbols::sym(&tstring).symbol_type == symbols::LEFT_PAREN
                    {
                        let n = self.next_non_comment(Some(cp), spec);
                        cur_pos = self.skip_to_unmatched_end(n, spec, false);
                    }
                    cur_pos = self.next_non_comment(cur_pos, spec);
                }
                AFTER_COMMA => {
                    if ttype == token::BUILTIN && tstring == "{" {
                        cur_pos = self.process_pcal_brace(cp, spec, false);
                        pstate = NOT_LBRACE;
                    } else if ttype == token::BUILTIN
                        && matches!(
                            tstring.as_str(),
                            "define" | "macro" | "procedure" | "fair" | "process"
                        )
                    {
                        pstate = NOT_LBRACE;
                    } else {
                        pstate = AFTER_VAR_DECL;
                    }
                }
                _ => report_bug("Impossible case in TokenizeSpec.ProcessPcalBrace"),
            }
        }
        cur_pos
    }

    /// `TokenizeSpec.nextTokenPos`.
    fn next_token_pos(&self, pos: Option<Pos>, spec: &Spec) -> Option<Pos> {
        let pos = pos?;
        let pe = self.pcal_end();
        let next_item = pos.item + 1;
        if (next_item as usize) < spec[pos.line as usize].len()
            && (pos.line < pe.line || next_item < pe.item)
        {
            return Some(Pos::new(pos.line, next_item));
        }
        let mut next_line = pos.line as usize + 1;
        while next_line < spec.len() && spec[next_line].is_empty() {
            next_line += 1;
        }
        if next_line < spec.len()
            && ((next_line as i64) < pe.line as i64
                || (next_line as i64 == pe.line as i64 && 0 < pe.item))
        {
            return Some(Pos::new(next_line as i32, 0));
        }
        None
    }

    fn next_non_comment(&self, pos: Option<Pos>, spec: &Spec) -> Option<Pos> {
        let mut np = self.next_token_pos(pos, spec);
        while let Some(p) = np {
            if at(spec, p).ttype != token::COMMENT {
                break;
            }
            np = self.next_token_pos(Some(p), spec);
        }
        np
    }

    /// `TokenizeSpec.skipToUnmatchedEnd`.
    pub fn skip_to_unmatched_end(&self, pos: Option<Pos>, spec: &Spec, punct: bool) -> Option<Pos> {
        let mut np = pos;
        while let Some(p) = np {
            let t = at(spec, p);
            if t.ttype == token::BUILTIN {
                let st = symbols::sym(&t.string).symbol_type;
                if st == symbols::RIGHT_PAREN || (punct && (t.string == ";" || t.string == ",")) {
                    return Some(p);
                }
                if st == symbols::LEFT_PAREN {
                    np = self.next_non_comment(np, spec);
                    np = self.skip_to_unmatched_end(np, spec, false);
                }
            }
            np = self.next_non_comment(np, spec);
        }
        None
    }
}

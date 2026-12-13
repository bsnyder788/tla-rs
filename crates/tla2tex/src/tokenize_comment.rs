//! Port of `tla2tex.TokenizeComment`.  As in Java, `linev`, `inDQuote`
//! and `inSQuote` are static and persist from one comment to the next.

use crate::debug::{report_bug, report_error};
use crate::format_comments as fc;
use crate::jstr::{is_blank, jchar, jlen};
use crate::misc::{is_digit, is_letter, is_space};
use crate::symbols::{is_builtin_prefix, is_builtin_symbol, is_string_char};
use crate::token::{ct, CToken};
use crate::tokenize_spec::TokState;

const START: i32 = 1;
const ID: i32 = 2;
const NUM_OR_ID: i32 = 3;
const BS: i32 = 4;
const NUM_OR_BI: i32 = 5;
const NUM: i32 = 6;
const BSBUILT_IN: i32 = 7;
const BUILT_IN: i32 = 8;
const REPEAT_CHAR: i32 = 9;
const STRING: i32 = 10;
const ESC_STRING: i32 = 11;
const LEFT_DQUOTE: i32 = 12;
const RIGHT_DQUOTE: i32 = 13;
const LEFT_SQUOTE: i32 = 14;
const RIGHT_SQUOTE: i32 = 15;
const TEX: i32 = 16;
const TEX_CARET: i32 = 17;
const THROW_AWAY: i32 = 18;
const THROW_AWAY_TILDE: i32 = 19;
const VERB: i32 = 20;
const VERB_DOT: i32 = 21;
const DONE: i32 = 22;

#[derive(Default)]
pub struct ComState {
    vspec: Vec<Vec<CToken>>,
    linev: Vec<CToken>,
    arg_vec: Vec<String>,
    next_char: char,
    token: String,
    in_dquote: bool,
    in_squote: bool,
    col: i32,
    ncol: i32,
    line: usize,
    cur_string: Vec<char>,
    state: i32,
}

impl ComState {
    fn is_all_underscores(&self) -> bool {
        self.token.chars().all(|c| c == '_')
    }

    fn skip_next_char(&mut self) {
        self.ncol += 1;
        let len = self.cur_string.len() as i32;
        if self.ncol < len {
            self.next_char = self.cur_string[self.ncol as usize];
        } else if self.ncol == len {
            self.next_char = '\n';
        } else {
            self.line += 1;
            if self.line < self.arg_vec.len() {
                self.cur_string = self.arg_vec[self.line].chars().collect();
            } else {
                self.cur_string = vec!['\t'];
            }
            self.ncol = 0;
            if self.cur_string.is_empty() {
                self.next_char = '\n';
            } else {
                self.next_char = self.cur_string[0];
            }
        }
    }

    fn add_next_char(&mut self) {
        self.token.push(self.next_char);
        self.skip_next_char();
    }

    fn backspace(&mut self, n: i32) {
        self.ncol -= n;
        if self.ncol < 0 {
            report_bug("TokenizeComment: Backspacing off end of line");
        }
    }

    fn goto_start(&mut self) {
        self.state = START;
        self.col = self.ncol;
    }

    fn ctoken_out(&mut self, typ: i32, ts: &TokState) {
        if !self.token.is_empty() || typ == ct::STRING {
            let mut tla = false;
            let mut amb = false;
            if self.in_squote && typ != ct::VERB {
                tla = true;
            } else {
                match typ {
                    ct::BUILTIN => {
                        if fc::is_ambiguous(&self.token) {
                            if ts.is_used_builtin(&self.token) {
                                amb = true;
                            }
                        } else {
                            tla = true;
                        }
                    }
                    ct::NUMBER => {
                        if jchar(&self.token, 0) == '\\' {
                            tla = true;
                        } else {
                            amb = true;
                        }
                    }
                    ct::STRING => tla = true,
                    ct::IDENT => {
                        if fc::is_word(&self.token) {
                            if ts.is_ident(&self.token) {
                                amb = true;
                            }
                        } else if ts.is_ident(&self.token) {
                            tla = true;
                        } else {
                            amb = true;
                        }
                    }
                    ct::VERB => {
                        if self.token.contains("\\end{verbatim}") {
                            report_error(
                                "Sorry, but you can't put the string\n\n       \\end{verbatim}\n\n    between `. and .' ",
                            );
                        }
                    }
                    ct::OTHER | ct::REP_CHAR | ct::LEFT_DQUOTE | ct::RIGHT_DQUOTE | ct::TEX => {}
                    _ => report_bug("TokenizeComment.CTokenOut called with illegal type"),
                }
            }
            self.linev
                .push(CToken::new(self.token.clone(), self.col, typ, tla, amb));
        }
        self.token.clear();
    }

    fn start_new_line(&mut self) {
        let l = std::mem::take(&mut self.linev);
        self.vspec.push(l);
        self.col = 0;
        self.ncol = 0;
    }

    /// `TokenizeComment.Tokenize`.
    pub fn tokenize(&mut self, vec: &[String], ts: &TokState) -> Option<Vec<Vec<CToken>>> {
        if vec.is_empty() {
            return None;
        }
        self.arg_vec = vec.to_vec();
        self.line = 0;
        self.cur_string = self.arg_vec[0].chars().collect();
        if self.cur_string.is_empty() {
            self.next_char = '\n';
        } else {
            self.next_char = self.cur_string[0];
        }
        self.col = 0;
        self.ncol = 0;
        let mut rep_char = ' ';
        self.state = START;
        while self.state != DONE {
            let nc = self.next_char;
            match self.state {
                START => {
                    if is_space(nc) {
                        self.skip_next_char();
                        self.goto_start();
                    } else if is_letter(nc) {
                        self.add_next_char();
                        self.state = ID;
                    } else if is_digit(nc) {
                        self.add_next_char();
                        self.state = NUM_OR_ID;
                    } else if nc == '\n' {
                        self.skip_next_char();
                        self.start_new_line();
                        self.goto_start();
                    } else if nc == '\\' {
                        self.add_next_char();
                        self.state = BS;
                    } else if fc::is_repeat_char(nc) {
                        rep_char = nc;
                        self.add_next_char();
                        self.state = REPEAT_CHAR;
                    } else if nc == '"' {
                        if self.in_dquote {
                            self.add_next_char();
                            self.state = RIGHT_DQUOTE;
                        } else {
                            self.skip_next_char();
                            self.state = STRING;
                        }
                    } else if nc == '`' {
                        self.add_next_char();
                        self.state = LEFT_SQUOTE;
                    } else if nc == '\'' {
                        if self.in_squote {
                            self.skip_next_char();
                            self.in_squote = false;
                            self.goto_start();
                        } else {
                            self.add_next_char();
                            self.state = RIGHT_SQUOTE;
                        }
                    } else if is_builtin_prefix(&nc.to_string()) {
                        self.add_next_char();
                        self.state = BUILT_IN;
                    } else if nc == '\t' {
                        self.state = DONE;
                    } else {
                        self.add_next_char();
                        self.ctoken_out(ct::OTHER, ts);
                        self.goto_start();
                    }
                }
                ID => {
                    if jlen(&self.token) == 3 && (self.token == "WF_" || self.token == "SF_") {
                        self.ctoken_out(ct::BUILTIN, ts);
                        self.goto_start();
                    } else if is_letter(nc) || is_digit(nc) {
                        self.add_next_char();
                    } else if is_builtin_symbol(&self.token) {
                        self.ctoken_out(ct::BUILTIN, ts);
                        self.goto_start();
                    } else {
                        if self.is_all_underscores() {
                            self.ctoken_out(ct::REP_CHAR, ts);
                        } else {
                            self.ctoken_out(ct::IDENT, ts);
                        }
                        self.goto_start();
                    }
                }
                NUM_OR_ID => {
                    if is_digit(nc) {
                        self.add_next_char();
                    } else if is_letter(nc) {
                        self.add_next_char();
                        self.state = ID;
                    } else {
                        self.ctoken_out(ct::NUMBER, ts);
                        self.goto_start();
                    }
                }
                BS => {
                    if matches!(nc, 'b' | 'B' | 'o' | 'O' | 'h' | 'H') {
                        self.add_next_char();
                        self.state = NUM_OR_BI;
                    } else if is_letter(nc) {
                        self.state = BSBUILT_IN;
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
                        self.add_next_char();
                    } else if is_letter(nc) && jchar(&self.token, 0) != '\\' {
                        self.add_next_char();
                        self.state = ID;
                    } else {
                        self.ctoken_out(ct::NUMBER, ts);
                        self.goto_start();
                    }
                }
                BSBUILT_IN => {
                    if is_letter(nc) {
                        self.add_next_char();
                    } else if is_builtin_symbol(&self.token) {
                        self.ctoken_out(ct::BUILTIN, ts);
                        self.goto_start();
                    } else {
                        self.ctoken_out(ct::OTHER, ts);
                        self.goto_start();
                    }
                }
                BUILT_IN => {
                    let mut cand = self.token.clone();
                    cand.push(nc);
                    if is_builtin_prefix(&cand) {
                        self.add_next_char();
                    } else {
                        if !is_builtin_symbol(&self.token) {
                            while !is_builtin_symbol(&self.token) {
                                self.backspace(1);
                                if self.token.is_empty() {
                                    report_bug("Error tokenizing built-in symbol");
                                }
                                self.token.pop();
                            }
                            let n = self.ncol as usize;
                            self.next_char = match self.cur_string.get(n) {
                                Some(c) => *c,
                                None => crate::error::throw_java(format!(
                                    "java.lang.StringIndexOutOfBoundsException: Index {} out of bounds for length {}",
                                    n,
                                    self.cur_string.len()
                                )),
                            };
                        }
                        self.ctoken_out(ct::BUILTIN, ts);
                        self.goto_start();
                    }
                }
                REPEAT_CHAR => {
                    if nc == rep_char {
                        self.add_next_char();
                    } else if jlen(&self.token) as i32 >= fc::get_repeat_char_min(rep_char) {
                        self.ctoken_out(ct::REP_CHAR, ts);
                        self.state = START;
                    } else {
                        self.state = BUILT_IN;
                    }
                }
                STRING => {
                    if nc == '\\' {
                        self.add_next_char();
                        self.state = ESC_STRING;
                    } else if is_string_char(nc) {
                        self.add_next_char();
                    } else if nc == '"' && (ts.is_string(&self.token) || self.in_squote) {
                        self.skip_next_char();
                        self.ctoken_out(ct::STRING, ts);
                        self.goto_start();
                    } else {
                        self.state = LEFT_DQUOTE;
                    }
                }
                ESC_STRING => {
                    if matches!(nc, '"' | '\\' | 't' | 'n' | 'f' | 'r') {
                        self.add_next_char();
                        self.state = STRING;
                    } else {
                        self.state = LEFT_DQUOTE;
                    }
                }
                LEFT_DQUOTE => {
                    self.backspace(jlen(&self.token) as i32 + 1);
                    self.token = "\"".into();
                    self.ctoken_out(ct::LEFT_DQUOTE, ts);
                    self.in_dquote = true;
                    self.skip_next_char();
                    self.goto_start();
                }
                RIGHT_DQUOTE => {
                    self.ctoken_out(ct::RIGHT_DQUOTE, ts);
                    self.in_dquote = false;
                    self.goto_start();
                }
                LEFT_SQUOTE => {
                    if nc == '`' {
                        self.add_next_char();
                        self.ctoken_out(ct::OTHER, ts);
                        self.goto_start();
                    } else if nc == '^' {
                        self.skip_next_char();
                        self.token = "  ".into();
                        self.state = TEX;
                    } else if nc == '~' {
                        self.skip_next_char();
                        self.token = "  ".into();
                        self.state = THROW_AWAY;
                    } else if nc == '.' {
                        self.skip_next_char();
                        self.token = "  ".into();
                        self.state = VERB;
                    } else {
                        self.token.clear();
                        self.in_squote = true;
                        self.col = self.ncol - 1;
                        self.state = START;
                    }
                }
                RIGHT_SQUOTE => {
                    if nc == '\'' {
                        self.add_next_char();
                        self.ctoken_out(ct::OTHER, ts);
                        self.goto_start();
                    } else {
                        self.state = BUILT_IN;
                    }
                }
                TEX => {
                    if nc == '^' {
                        self.skip_next_char();
                        self.state = TEX_CARET;
                    } else if nc == '\n' {
                        self.skip_next_char();
                        if self.token.is_empty() {
                            self.token = " ".into();
                        }
                        self.ctoken_out(ct::TEX, ts);
                        self.start_new_line();
                    } else if nc == '\t' {
                        if !is_blank(&self.token) {
                            self.ctoken_out(ct::TEX, ts);
                        }
                        self.token.clear();
                        self.state = DONE;
                    } else {
                        self.add_next_char();
                    }
                }
                TEX_CARET => {
                    if nc == '\'' {
                        self.skip_next_char();
                        if !is_blank(&self.token) {
                            self.ctoken_out(ct::TEX, ts);
                        }
                        self.token.clear();
                        self.goto_start();
                    } else {
                        self.token.push('^');
                        self.state = TEX;
                    }
                }
                THROW_AWAY => {
                    if nc == '~' {
                        self.skip_next_char();
                        self.state = THROW_AWAY_TILDE;
                    } else if nc == '\n' {
                        self.skip_next_char();
                        if !self.linev.is_empty() {
                            self.start_new_line();
                        }
                        self.col = 0;
                        self.ncol = 0;
                    } else if nc == '\t' {
                        self.state = DONE;
                    } else {
                        self.add_next_char();
                    }
                }
                THROW_AWAY_TILDE => {
                    if nc == '\'' {
                        self.skip_next_char();
                        self.token.clear();
                        self.goto_start();
                    } else {
                        self.skip_next_char();
                        self.state = THROW_AWAY;
                    }
                }
                VERB => {
                    if nc == '.' {
                        self.skip_next_char();
                        self.state = VERB_DOT;
                    } else if nc == '\n' {
                        self.skip_next_char();
                        if !is_blank(&self.token) {
                            self.ctoken_out(ct::VERB, ts);
                        }
                        self.token.clear();
                        self.start_new_line();
                    } else if nc == '\t' {
                        if !is_blank(&self.token) {
                            self.ctoken_out(ct::VERB, ts);
                        }
                        self.state = DONE;
                    } else {
                        self.add_next_char();
                    }
                }
                VERB_DOT => {
                    if nc == '\'' {
                        self.skip_next_char();
                        self.ctoken_out(ct::VERB, ts);
                        self.goto_start();
                    } else {
                        self.token.push('.');
                        self.state = VERB;
                    }
                }
                _ => report_bug("Unexpected state in comment-parsing algorithm"),
            }
        }
        Some(std::mem::take(&mut self.vspec))
    }
}

/// `TokenizeComment.TeXTokenize`.
pub fn tex_tokenize(vec: &[String]) -> Option<Vec<Vec<CToken>>> {
    if vec.is_empty() {
        return None;
    }
    Some(
        vec.iter()
            .map(|s| vec![CToken::new(s.clone(), 0, ct::TEX, false, false)])
            .collect(),
    )
}

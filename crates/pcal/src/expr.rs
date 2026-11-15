//! Port of `pcal.TLAToken`, `pcal.TLAExpr`, `pcal.Region`, `pcal.PCalLocation`.
//!
//! Java objects are reference types and the translator relies on aliasing
//! (e.g. the anchor tokens of an expression are references to tokens of the
//! same expression), so tokens and expressions are `Rc<RefCell<..>>`.
//! The `beginSubst`/`endSubst`/`isAppended` fields of `TLAToken` only feed
//! the TLA+ to PlusCal source mapping (Toolbox only) and are not ported.

use crate::debug::{report_bug, PResult, PcalError};
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PCalLocation {
    pub line: i32,
    pub column: i32,
}

impl PCalLocation {
    pub fn new(line: i32, column: i32) -> Self {
        PCalLocation { line, column }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    pub begin: PCalLocation,
    pub end: PCalLocation,
}

impl Region {
    pub fn new(begin: PCalLocation, end: PCalLocation) -> Self {
        Region { begin, end }
    }
    pub fn from_width(line: i32, bcol: i32, width: i32) -> Self {
        Region {
            begin: PCalLocation::new(line, bcol),
            end: PCalLocation::new(line, bcol + width),
        }
    }
}

pub const BUILTIN: i32 = 1;
pub const NUMBER: i32 = 2;
pub const STRING: i32 = 3;
pub const IDENT: i32 = 4;
pub const ADDED: i32 = 5;

#[derive(Clone, Debug)]
pub struct TLAToken {
    pub string: String,
    pub column: i32,
    pub ttype: i32,
    pub source: Option<Region>,
}

pub type Tok = Rc<RefCell<TLAToken>>;

/// Java `String.length()` (we index by code points).
pub fn jlen(s: &str) -> i32 {
    s.chars().count() as i32
}

impl TLAToken {
    pub fn new(s: &str, col: i32, typ: i32) -> Self {
        TLAToken {
            string: s.to_string(),
            column: col,
            ttype: typ,
            source: None,
        }
    }
    pub fn with_line(s: &str, col: i32, typ: i32, line: i32) -> Self {
        TLAToken {
            string: s.to_string(),
            column: col,
            ttype: typ,
            source: Some(Region::from_width(line, col, jlen(s))),
        }
    }
    pub fn tok(self) -> Tok {
        Rc::new(RefCell::new(self))
    }
    /// `TLAToken.getWidth()`
    pub fn width(&self) -> i32 {
        if self.ttype == STRING {
            jlen(&self.string) + 2
        } else {
            jlen(&self.string)
        }
    }
}

/// `new TLAToken(other)` (copy constructor)
pub fn copy_tok(t: &Tok) -> Tok {
    Rc::new(RefCell::new(t.borrow().clone()))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntPair {
    pub one: i32,
    pub two: i32,
}

impl IntPair {
    pub fn new(one: i32, two: i32) -> Self {
        IntPair { one, two }
    }
}

#[derive(Default)]
pub struct TLAExpr {
    pub tokens: Vec<Vec<Tok>>,
    pub anchor_tokens: Option<Vec<Option<Tok>>>,
    pub anchor_tok_col: Option<Vec<i32>>,
    pub origin: Option<Region>,
}

pub type Expr = Rc<RefCell<TLAExpr>>;

pub fn new_expr() -> Expr {
    Rc::new(RefCell::new(TLAExpr::new()))
}

pub fn expr_of(e: TLAExpr) -> Expr {
    Rc::new(RefCell::new(e))
}

fn spaces(n: i32) -> String {
    let mut s = String::new();
    let mut i = 0;
    while i < n {
        s.push(' ');
        i += 1;
    }
    s
}

impl TLAExpr {
    pub fn new() -> Self {
        TLAExpr::default()
    }
    pub fn from_lines(t: Vec<Vec<Tok>>) -> Self {
        TLAExpr {
            tokens: t,
            anchor_tokens: None,
            anchor_tok_col: None,
            origin: None,
        }
    }

    pub fn add_token(&mut self, tok: Tok) {
        let n = self.tokens.len();
        self.tokens[n - 1].push(tok);
    }

    pub fn add_token_offset(&mut self, tok: Tok, offset: i32) {
        let n = self.tokens.len();
        let last_line = &mut self.tokens[n - 1];
        let mut new_col = offset;
        if let Some(last) = last_line.last() {
            let lt = last.borrow();
            new_col = new_col + lt.column + jlen(&lt.string);
        }
        tok.borrow_mut().column = new_col;
        last_line.push(tok);
    }

    pub fn add_line(&mut self) {
        self.tokens.push(Vec::new());
    }

    pub fn normalize(&mut self) {
        while !self.tokens.is_empty() && self.tokens[0].is_empty() {
            self.tokens.remove(0);
        }
        while !self.tokens.is_empty() && self.tokens[self.tokens.len() - 1].is_empty() {
            self.tokens.pop();
        }
        let mut min_col = 999999;
        for line in &self.tokens {
            if let Some(t) = line.first() {
                let c = t.borrow().column;
                if c < min_col {
                    min_col = c;
                }
            }
        }
        for line in &self.tokens {
            for t in line {
                t.borrow_mut().column -= min_col;
            }
        }
        let n = self.tokens.len();
        let mut atoks: Vec<Option<Tok>> = vec![None; n];
        let mut acol: Vec<i32> = vec![0; n];
        for i in 0..n {
            let cur_line = &self.tokens[i];
            if !cur_line.is_empty() {
                let cur_line_first_col = cur_line[0].borrow().column;
                let mut j = i as i64 - 1;
                let mut line_not_found = true;
                while j >= 0 && line_not_found {
                    let anc_line = &self.tokens[j as usize];
                    if !anc_line.is_empty() && anc_line[0].borrow().column <= cur_line_first_col {
                        line_not_found = false;
                        let mut k = 0;
                        while k + 1 < anc_line.len()
                            && anc_line[k + 1].borrow().column <= cur_line_first_col
                        {
                            k += 1;
                        }
                        let tok = anc_line[k].clone();
                        acol[i] = tok.borrow().column;
                        atoks[i] = Some(tok);
                    }
                    j -= 1;
                }
            }
        }
        self.anchor_tokens = Some(atoks);
        self.anchor_tok_col = Some(acol);
    }

    pub fn renormalize(&mut self) -> PResult<()> {
        let n = self.tokens.len();
        for i in 0..n {
            let anc = self.anchor_tokens.as_ref().expect("anchorTokens")[i].clone();
            if let Some(anc) = anc {
                let acol = anc.borrow().column;
                let cols = self.anchor_tok_col.as_mut().expect("anchorTokCol");
                let k = acol - cols[i];
                cols[i] = acol;
                if k < 0 {
                    return Err(PcalError::new(
                        "TLAExpr.renormalize() found anchor has moved to left.",
                    ));
                }
                for t in &self.tokens[i] {
                    t.borrow_mut().column += k;
                }
            }
        }
        Ok(())
    }

    /// `TLAExpr.toStringVector()`
    pub fn to_string_vector(&self) -> Vec<String> {
        let mut result = Vec::with_capacity(self.tokens.len());
        for i in 0..self.tokens.len() {
            let cur_tok_line = &self.tokens[i];
            let mut cur_string = String::new();
            let atoks = self.anchor_tokens.as_ref().expect("anchorTokens");
            let cur_anc_tok = &atoks[i];
            let cur_anc_col = self.anchor_tok_col.as_ref().expect("anchorTokCol")[i];
            if let Some(a) = cur_anc_tok {
                cur_string = spaces(a.borrow().column - cur_anc_col);
            }
            let mut last: Option<(i32, i32)> = None;
            for (j, t) in cur_tok_line.iter().enumerate() {
                let t = t.borrow();
                if j == 0 {
                    cur_string.push_str(&spaces(t.column));
                } else {
                    let (lc, lw) = last.unwrap();
                    cur_string.push_str(&spaces(t.column - lc - lw));
                }
                if t.ttype == STRING {
                    cur_string.push('"');
                    cur_string.push_str(&t.string);
                    cur_string.push('"');
                } else {
                    cur_string.push_str(&t.string);
                }
                last = Some((t.column, t.width()));
            }
            result.push(cur_string);
        }
        result
    }

    /// `TLAExpr.toString()`
    pub fn to_java_string(&self) -> String {
        let mut result = String::from("<< ");
        let mut nonempty = false;
        for (i, cur_line) in self.tokens.iter().enumerate() {
            if i > 0 {
                result.push('\n');
            }
            for t in cur_line {
                let tok = t.borrow();
                if nonempty {
                    result.push_str(", ");
                }
                nonempty = true;
                if tok.ttype == STRING {
                    result.push_str("\"\\\"\", \"");
                    result.push_str(&tok.string);
                    result.push_str("\", \"\\\"\"");
                } else if tok.string == "\\/" {
                    result.push_str(&format!("\"(col{}) \\\\/\"", tok.column));
                } else if tok.string.starts_with('\\') {
                    result.push_str("\"\\");
                    result.push_str(&tok.string);
                    result.push('"');
                } else if tok.string == "/\\" {
                    result.push_str(&format!("\"(col{}) /\\\\\"", tok.column));
                } else {
                    if tok.string.is_empty() {
                        // Java: tok.string.charAt(0) throws.
                        crate::debug::runtime_exception("StringIndexOutOfBoundsException");
                    }
                    result.push('"');
                    result.push_str(&tok.string);
                    result.push('"');
                }
            }
        }
        result.push_str(" >>");
        result
    }

    /// `TLAExpr.cloneAndNormalize()`
    pub fn clone_and_normalize(&self) -> TLAExpr {
        let mut result = TLAExpr::new();
        for line in &self.tokens {
            result
                .tokens
                .push(line.iter().map(copy_tok).collect::<Vec<_>>());
        }
        result.origin = self.origin;
        result.normalize();
        result
    }

    /// `TLAExpr.prepend(expr, spaces)`. The lines and tokens of `expr` become
    /// shared with `self` (as in Java); callers discard `expr` afterwards.
    pub fn prepend(&mut self, expr: &TLAExpr, spaces_: i32) -> PResult<()> {
        let mut i = 0usize;
        while i + 1 < expr.tokens.len() {
            self.tokens.insert(i, expr.tokens[i].clone());
            i += 1;
        }
        let expr_line = expr.tokens[i].clone();
        let incr = {
            let tok = expr_line.last().expect("lastElement").borrow();
            tok.column + tok.width() + spaces_
        };
        for t in &self.tokens[i] {
            t.borrow_mut().column += incr;
        }
        for (j, t) in expr_line.iter().enumerate() {
            self.tokens[i].insert(j, t.clone());
        }
        let n = self.tokens.len();
        let mut new_atoks: Vec<Option<Tok>> = vec![None; n];
        let mut new_atcol: Vec<i32> = vec![0; n];
        let e_at = expr.anchor_tokens.as_ref().expect("anchorTokens");
        let e_ac = expr.anchor_tok_col.as_ref().expect("anchorTokCol");
        let mut j = 0usize;
        while j < expr.tokens.len() {
            new_atoks[j] = e_at[j].clone();
            new_atcol[j] = e_ac[j];
            j += 1;
        }
        while j < n {
            // Java only dereferences this.anchorTokens if this loop runs.
            let idx = j + 1 - expr.tokens.len();
            new_atoks[j] = self.anchor_tokens.as_ref().expect("anchorTokens")[idx].clone();
            new_atcol[j] = self.anchor_tok_col.as_ref().expect("anchorTokCol")[idx];
            j += 1;
        }
        self.anchor_tokens = Some(new_atoks);
        self.anchor_tok_col = Some(new_atcol);
        self.renormalize()
    }

    /// `TLAExpr.SeqSubstituteForAll`
    pub fn seq_substitute_for_all(
        exp_vec: &[Expr],
        exprs: &[Expr],
        strs: &[String],
    ) -> PResult<Vec<Expr>> {
        let mut result = Vec::new();
        for e in exp_vec {
            let mut e = e.borrow().clone_and_normalize();
            e.substitute_for_all(exprs, strs, true)?;
            result.push(expr_of(e));
        }
        Ok(result)
    }

    /// `TLAExpr.substituteForAll(exprs, strs, parenthesize)`
    pub fn substitute_for_all(
        &mut self,
        exprs: &[Expr],
        strs: &[String],
        parenthesize: bool,
    ) -> PResult<()> {
        let n = exprs.len();
        let mut next_array: Vec<Option<IntPair>> = Vec::with_capacity(n);
        for s in strs.iter().take(n) {
            next_array.push(self.find_next_instance_in(s, IntPair::new(0, 0)));
        }
        loop {
            let mut next_pos: Option<IntPair> = None;
            let mut next_idx: usize = 0;
            for (i, pos) in next_array.iter().enumerate() {
                if let Some(pos) = pos {
                    match next_pos {
                        None => {
                            next_pos = Some(*pos);
                            next_idx = i;
                        }
                        Some(np) => {
                            if pos.one < np.one || (pos.one == np.one && pos.two < np.two) {
                                next_pos = Some(*pos);
                                next_idx = i;
                            }
                        }
                    }
                }
            }
            let next_pos = match next_pos {
                None => break,
                Some(p) => p,
            };
            let after_next_pos = self.step_coord(next_pos, 1);
            let new_pos = {
                let e = exprs[next_idx].borrow();
                self.substitute_at(&e, next_pos, parenthesize)?
            };
            next_array[next_idx] = match new_pos {
                None => None,
                Some(np) => self.find_next_instance_in(&strs[next_idx], np),
            };
            for i in 0..n {
                if i != next_idx {
                    if let Some(na) = next_array[i].as_mut() {
                        if new_pos.is_none() {
                            debug_assert_bug("Doing substitutions in wrong order.");
                        }
                        let new_pos = new_pos.unwrap();
                        // Java: afterNextPos may be null (NPE); treat as bug.
                        let after = match after_next_pos {
                            Some(a) => a,
                            None => crate::debug::runtime_exception("NullPointerException"),
                        };
                        if after.one == new_pos.one {
                            if na.one == next_pos.one {
                                na.two += new_pos.two - after.two;
                                if na.two <= next_pos.two {
                                    debug_assert_bug("Wrong substitution order.");
                                }
                            }
                        } else if na.one == next_pos.one {
                            na.one += new_pos.one - after.one;
                            if na.two <= next_pos.two {
                                debug_assert_bug("Wrong substitution order.");
                            }
                            na.two += new_pos.two - after.two;
                        } else {
                            na.one += new_pos.one - after.one;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// `TLAExpr.substituteAt`
    pub fn substitute_at(
        &mut self,
        expr: &TLAExpr,
        coord: IntPair,
        par: bool,
    ) -> PResult<Option<IntPair>> {
        let tok = self.token_at(coord);
        if self.is_one_token() {
            let cloned = expr.clone_and_normalize();
            self.tokens = cloned.tokens;
            self.anchor_tokens = cloned.anchor_tokens;
            self.anchor_tok_col = cloned.anchor_tok_col;
            return Ok(None);
        }
        let c1 = coord.one as usize;
        let c2 = coord.two as usize;
        let mut spaces_ = 0;
        if c2 + 1 < self.tokens[c1].len() {
            let next_tok = self.tokens[c1][c2 + 1].borrow();
            let t = tok.borrow();
            spaces_ = next_tok.column - (t.column + t.width());
        }
        let rest_of_line: Vec<Tok> = self.tokens[c1].split_off(c2 + 1);
        let mut cur_line = c1;
        if expr.tokens.len() == 1 && expr.tokens[0].len() == 1 {
            let etok = expr.tokens[0][0].borrow();
            let mut t = tok.borrow_mut();
            t.string = etok.string.clone();
            t.ttype = etok.ttype;
            t.source = etok.source;
        } else {
            let mut indent = (if par { 1 } else { 0 }) + tok.borrow().column;
            let mut do_insert = true;
            if par {
                let mut t = tok.borrow_mut();
                t.string = "(".into();
                t.ttype = BUILTIN;
                do_insert = false;
                t.source = None;
            }
            let new_expr = expr.clone_and_normalize();
            let mut i = 0usize;
            while i < new_expr.tokens.len() {
                for next_tok in &new_expr.tokens[i] {
                    next_tok.borrow_mut().column += indent;
                    if do_insert {
                        let nt = next_tok.borrow();
                        let mut t = tok.borrow_mut();
                        t.string = nt.string.clone();
                        t.ttype = nt.ttype;
                        do_insert = false;
                    } else {
                        self.tokens[cur_line].push(next_tok.clone());
                    }
                }
                i += 1;
                if i < new_expr.tokens.len() {
                    indent = 0;
                    cur_line += 1;
                    self.tokens.insert(cur_line, Vec::new());
                    let n = self.tokens.len();
                    let old_at = self.anchor_tokens.as_ref().expect("anchorTokens").clone();
                    let old_ac = self.anchor_tok_col.as_ref().expect("anchorTokCol").clone();
                    let ne_at = new_expr.anchor_tokens.as_ref().expect("anchorTokens");
                    let ne_ac = new_expr.anchor_tok_col.as_ref().expect("anchorTokCol");
                    let mut a_tok: Vec<Option<Tok>> = vec![None; n];
                    let mut a_tcol: Vec<i32> = vec![0; n];
                    for k in 0..n {
                        if k < cur_line {
                            a_tok[k] = old_at[k].clone();
                            a_tcol[k] = old_ac[k];
                        } else if k == cur_line {
                            a_tok[k] = ne_at[i].clone();
                            a_tcol[k] = ne_ac[i];
                        } else {
                            a_tok[k] = old_at[k - 1].clone();
                            a_tcol[k] = old_ac[k - 1];
                        }
                    }
                    self.anchor_tokens = Some(a_tok);
                    self.anchor_tok_col = Some(a_tcol);
                }
            }
            if par {
                let (lc, lw) = {
                    let last = self.tokens[cur_line].last().expect("lastTok").borrow();
                    (last.column, last.width())
                };
                let rparen = TLAToken::new(")", lc + lw, BUILTIN).tok();
                self.tokens[cur_line].push(rparen);
            }
        }
        let result = IntPair::new(cur_line as i32, self.tokens[cur_line].len() as i32 - 1);
        if !rest_of_line.is_empty() {
            let (pc, pw) = {
                let prev = self.tokens[cur_line].last().expect("prevTok").borrow();
                (prev.column, prev.width())
            };
            let first_col = rest_of_line[0].borrow().column;
            let indent = pc + pw + spaces_ - first_col;
            for old in rest_of_line {
                old.borrow_mut().column += indent;
                self.tokens[cur_line].push(old);
            }
        }
        self.renormalize()?;
        Ok(self.step_coord(result, 1))
    }

    /// `TLAExpr.findNextInstanceIn`
    pub fn find_next_instance_in(&self, id: &str, start: IntPair) -> Option<IntPair> {
        let mut result = Some(start);
        if self.is_empty() {
            result = None;
        }
        while let Some(r) = result {
            let tok = self.token_at(r);
            let tok = tok.borrow();
            if tok.ttype == STRING {
                result = self.step_coord(r, 1);
            } else if tok.string == "." {
                result = self.step_coord(r, 2);
            } else if (tok.string == "[" || tok.string == ",")
                && self.step_coord(r, 2).is_some()
                && self.token_at(self.step_coord(r, 2).unwrap()).borrow().ttype != STRING
                && {
                    let t2 = self.token_at(self.step_coord(r, 2).unwrap());
                    let s = &t2.borrow().string;
                    s == ":" || s == "|->" || s == "↦"
                }
            {
                result = self.step_coord(r, 3);
            } else if tok.string == id {
                return Some(r);
            } else {
                result = self.step_coord(r, 1);
            }
        }
        None
    }

    pub fn token_at(&self, coord: IntPair) -> Tok {
        let line = match self.tokens.get(coord.one as usize) {
            Some(l) if coord.one >= 0 => l,
            _ => crate::debug::runtime_exception("ArrayIndexOutOfBoundsException"),
        };
        match line.get(coord.two as usize) {
            Some(t) if coord.two >= 0 => t.clone(),
            _ => crate::debug::runtime_exception("ArrayIndexOutOfBoundsException"),
        }
    }

    /// `TLAExpr.stepCoord`
    pub fn step_coord(&self, coord: IntPair, incr: i32) -> Option<IntPair> {
        if self.tokens.len() as i32 <= coord.one {
            report_bug("TLAExpr.StepCoord called with line too big");
        }
        let mut line_len = self.tokens[coord.one as usize].len() as i32;
        if line_len <= coord.two {
            report_bug("TLAExpr.StepCoord called with col too big");
        }
        let mut result = coord;
        let mut i = 0;
        while i < incr {
            result.two += 1;
            if line_len == result.two {
                result.two = 0;
                result.one += 1;
                while (result.one as usize) < self.tokens.len()
                    && self.tokens[result.one as usize].is_empty()
                {
                    result.one += 1;
                }
                if result.one as usize == self.tokens.len() {
                    return None;
                }
                line_len = self.tokens[result.one as usize].len() as i32;
            }
            i += 1;
        }
        Some(result)
    }

    pub fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    pub fn is_one_token(&self) -> bool {
        !self.is_empty() && self.tokens.len() == 1 && self.tokens[0].len() == 1
    }

    pub fn first_token(&self) -> Tok {
        self.tokens[0][0].clone()
    }

    pub fn last_token(&self) -> Tok {
        let l = &self.tokens[self.tokens.len() - 1];
        l[l.len() - 1].clone()
    }
}

/// `tla2tex.Debug.Assert(false, msg)` -> `tla2tex.Debug.ReportBug`
pub fn debug_assert_bug(msg: &str) {
    tla2tex_report_bug(&format!("Failure of assertion: {}", msg));
}

/// `tla2tex.Debug.ReportBug`
pub fn tla2tex_report_bug(msg: &str) -> ! {
    use crate::debug::println;
    println("");
    println("You have discovered a bug in TLATeX.");
    println("Send the following information and the");
    println("input file to the current maintainer(s).");
    println("");
    println(&format!(" -- {}.", msg));
    println("");
    std::panic::panic_any(crate::debug::ReportBugError(msg.to_string()));
}

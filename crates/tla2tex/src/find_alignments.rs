//! Port of `tla2tex.FindAlignments`.

use crate::debug::assert_msg;
use crate::symbols::{self, sym};
use crate::token::{self, at, at_mut, Pos, Spec};
use crate::tokenize_spec::TokState;

fn line_len(spec: &Spec, l: i32) -> usize {
    spec[l as usize].len()
}

/// `FindAlignments.FindAlignments`.
pub fn find_alignments(spec: &mut Spec, ts: &TokState) {
    set_subscript_field(spec);
    let mut line = 0usize;
    let mut in_prolog = true;
    while in_prolog && line < spec.len() {
        if !spec[line].is_empty() && spec[line][0].ttype != token::PROLOG {
            in_prolog = false;
        } else {
            line += 1;
        }
    }

    while line < spec.len() {
        let mut item = 0usize;
        let mut prev_infix_inner = false;
        while item < spec[line].len() {
            let pos = Pos::new(line as i32, item as i32);
            if !spec[line][item].subscript {
                if is_right_comment(spec, pos) {
                    let bpos = blocking_position(spec, pos);
                    let subtype = spec[line][item].subtype();
                    if subtype == token::MULTI || subtype == token::NULL {
                        assert_msg(
                            !bpos.is_nil() && at(spec, bpos).ttype == token::COMMENT,
                            "Bad blocking token for a MULTI or NULL token",
                        );
                        let btok = at(spec, bpos);
                        let new_above = if btok.subtype() == token::BEGIN_MULTI {
                            bpos
                        } else {
                            btok.above_align
                        };
                        spec[line][item].above_align = new_above;
                        at_mut(spec, bpos).below_align = pos;
                    } else {
                        let cond = !bpos.is_nil() && {
                            let btok = at(spec, bpos);
                            is_right_comment(spec, bpos)
                                && btok.column == spec[line][item].column
                                && ((btok.above_align.is_nil() && bpos.item > 0)
                                    || (!btok.above_align.is_nil()
                                        && !at(spec, btok.above_align).below_align.is_nil()))
                        };
                        if cond {
                            let b_above = at(spec, bpos).above_align;
                            at_mut(spec, bpos).below_align = pos;
                            spec[line][item].above_align =
                                if b_above.is_nil() { bpos } else { b_above };
                        } else if item == 0 || (item == 1 && spec[line][0].ttype == token::COMMENT)
                        {
                            let c = covering_position(spec, pos, true);
                            spec[line][item].above_align = c;
                        }
                    }
                    prev_infix_inner = false;
                }

                // Java has no `else` here: this block runs for right
                // comments too.
                if prev_infix_inner {
                    assert_msg(pos.item > 0, "prevInfixInner true for first item on line");
                    let lpos = Pos::new(pos.line, pos.item - 1);
                    assert_msg(
                        !at(spec, lpos).above_align.is_nil(),
                        "prevInfixInner true, but token to left not aligned",
                    );
                    let al_pos = at(spec, lpos).above_align;
                    at(spec, al_pos);
                    if ((al_pos.item + 1) as usize) < line_len(spec, al_pos.line) {
                        let a_pos = Pos::new(al_pos.line, al_pos.item + 1);
                        let c_pos = covering_position(spec, pos, true);
                        let atoken = at(spec, a_pos);
                        if c_pos.line == a_pos.line
                            && c_pos.item == a_pos.item
                            && spec[line][item].column == atoken.column
                            && atoken.ttype != token::COMMENT
                        {
                            spec[line][item].above_align = a_pos;
                        }
                    }
                    prev_infix_inner = false;
                } else if (item == 0 && spec[line][item].ttype != token::COMMENT)
                    || (item == 1 && spec[line][0].ttype == token::COMMENT)
                {
                    let c = covering_position(spec, pos, true);
                    spec[line][item].above_align = c;
                } else if is_left_comment(spec, pos) {
                    let c = covering_position(spec, pos, false);
                    spec[line][item].above_align = c;
                } else {
                    let cpos = covering_position(spec, pos, true);
                    let has_c = !cpos.is_nil();
                    if has_c {
                        at(spec, cpos);
                    }
                    let tok = &spec[line][item];
                    let align_class = if tok.ttype == token::BUILTIN {
                        sym(&tok.string).alignment_type
                    } else {
                        0
                    };
                    let calign_class = if has_c && at(spec, cpos).ttype == token::BUILTIN {
                        sym(&at(spec, cpos).string).alignment_type
                    } else {
                        0
                    };
                    let tcol = tok.column;
                    if has_c
                        && tcol == at(spec, cpos).column
                        && align_class != 0
                        && align_class == calign_class
                    {
                        let c_above = at(spec, cpos).above_align;
                        at_mut(spec, cpos).below_align = pos;
                        spec[line][item].above_align =
                            if c_above.is_nil() { cpos } else { c_above };
                        prev_infix_inner = true;
                    } else if (item == 1 || (item == 2 && spec[line][0].ttype == token::COMMENT))
                        && spec[line][item - 1].ttype == token::BUILTIN
                        && sym(&spec[line][item - 1].string).symbol_type == symbols::INFIX
                        && has_c
                        && tcol == at(spec, cpos).column
                        && !spec[line][item - 1].above_align.is_nil()
                    {
                        let al_pos = spec[line][item - 1].above_align;
                        at(spec, al_pos);
                        if al_pos.line == cpos.line && al_pos.item == cpos.item - 1 {
                            spec[line][item].above_align = cpos;
                        } else if cpos.item == 0
                            || (cpos.item == 1
                                && spec[cpos.line as usize][0].ttype == token::COMMENT)
                        {
                            spec[line][item].above_align = cpos;
                            at_mut(spec, cpos).below_align = pos;
                        }
                    }
                }
            } else {
                prev_infix_inner = false;
            }
            item += 1;
        }
        line += 1;
        if line < spec.len() && !spec[line].is_empty() && spec[line][0].ttype == token::EPILOG {
            line = spec.len();
        }
    }

    find_label_alignments(spec, ts);

    for line in 0..spec.len() {
        for item in 0..spec[line].len() {
            let above = spec[line][item].above_align;
            if !above.is_nil() {
                if item > 0 {
                    spec[line][item].is_alignment_point = true;
                }
                if above.item != 0 {
                    at_mut(spec, above).is_alignment_point = true;
                }
            }
            let below = spec[line][item].below_align;
            if !below.is_nil() {
                if item > 0 {
                    spec[line][item].is_alignment_point = true;
                }
                if below.line != 0 {
                    at_mut(spec, below).is_alignment_point = true;
                }
            }
        }
    }
}

/// `FindAlignments.FindLabelAlignments`.
pub fn find_label_alignments(spec: &mut Spec, ts: &TokState) {
    if !ts.has_pcal {
        return;
    }
    let pcal_start_line = ts.pcal_start().line as i64 + 1;
    let pcal_end_line = ts.pcal_end().line as i64;
    let slen = spec.len() as i64;
    let mut cur_label_line = pcal_start_line;
    while cur_label_line <= pcal_end_line && cur_label_line < slen {
        let cl = cur_label_line as usize;
        if spec[cl].len() > 1 && spec[cl][0].ttype == token::PCAL_LABEL {
            let align_col = spec[cl][1].column;
            let mut cur_line = cur_label_line + 1;
            let mut align_line = cl;
            let mut align_item = 1usize;
            let mut not_done = true;
            while not_done && cur_line < slen {
                let cu = cur_line as usize;
                let mut cur_item = 0usize;
                let mut should_skip = false;
                if !spec[cu].is_empty() {
                    if spec[cu][0].ttype == token::PCAL_LABEL {
                        if spec[cu].len() > 1 {
                            cur_item = 1;
                        } else {
                            not_done = spec[cu][0].column >= align_col;
                            should_skip = true;
                        }
                    }
                    if !should_skip {
                        if spec[cu][cur_item].column < align_col {
                            not_done = false;
                        } else if spec[cu][cur_item].column == align_col {
                            spec[align_line][align_item].below_align =
                                Pos::new(cur_line as i32, cur_item as i32);
                            spec[cu][cur_item].above_align =
                                Pos::new(align_line as i32, align_item as i32);
                            align_line = cu;
                            align_item = cur_item;
                        }
                    }
                }
                cur_line += 1;
                if cur_line > pcal_end_line || cur_line >= slen {
                    not_done = false;
                }
            }

            let tok_above = spec[cl][1].above_align;
            if !tok_above.is_nil()
                && at(spec, tok_above).below_align == Pos::new(cur_label_line as i32, 1)
            {
                // already aligned with above tokens
            } else {
                let mut cur_line = cur_label_line - 1;
                let mut align_line = cl;
                let mut align_item = 1usize;
                let mut not_done = true;
                while not_done {
                    let cu = cur_line as usize;
                    let row = &spec[cu];
                    if !row.is_empty()
                        && row[0].column <= align_col
                        && (row[0].ttype != token::PCAL_LABEL
                            || (row.len() > 1 && row[1].column <= align_col))
                    {
                        if row[0].column == align_col {
                            spec[align_line][align_item].above_align = Pos::new(cur_line as i32, 0);
                            spec[cu][0].below_align =
                                Pos::new(align_line as i32, align_item as i32);
                            align_line = cu;
                            align_item = 0;
                        } else if spec[align_line][align_item].above_align.is_nil() {
                            let mut item: i64 = 0;
                            while (item as usize) < spec[cu].len()
                                && spec[cu][item as usize].column <= align_col
                            {
                                item += 1;
                            }
                            item -= 1;
                            let altok = if item > 0 {
                                Some(spec[cu][(item - 1) as usize].clone())
                            } else {
                                None
                            };
                            if let Some(altok) = altok {
                                if altok.ttype == token::PCAL_LABEL
                                    || (altok.ttype == token::BUILTIN
                                        && symbols::is_builtin_symbol_p(&altok.string, true)
                                        && !symbols::is_builtin_symbol_p(&altok.string, false))
                                {
                                    spec[align_line][align_item].above_align =
                                        Pos::new(cur_line as i32, item as i32);
                                    if spec[cu][item as usize].column == align_col {
                                        spec[cu][item as usize].below_align =
                                            Pos::new(align_line as i32, align_item as i32);
                                    }
                                }
                            }
                            not_done = false;
                        } else {
                            not_done = false;
                        }
                    }
                    cur_line -= 1;
                    if cur_line < pcal_start_line {
                        not_done = false;
                    }
                }
            }
        }
        cur_label_line += 1;
    }
}

fn is_left_comment(spec: &Spec, p: Pos) -> bool {
    p.item == 0
        && spec[p.line as usize][0].ttype == token::COMMENT
        && spec[p.line as usize].len() > 1
}

fn is_right_comment(spec: &Spec, p: Pos) -> bool {
    let l = &spec[p.line as usize];
    p.item as usize == l.len() - 1 && l[p.item as usize].ttype == token::COMMENT
}

fn covering_position(spec: &Spec, p: Pos, ignore: bool) -> Pos {
    let mut line = p.line as i64 - 1;
    let tcol = at(spec, p).column;
    let mut not_done = true;
    while line >= 0 && not_done {
        let l = &spec[line as usize];
        if !l.is_empty() {
            if l[0].ttype == token::PROLOG {
                line = -1;
                not_done = false;
            } else {
                let mut item = 0;
                if ignore && is_left_comment(spec, Pos::new(line as i32, 0)) {
                    item = 1;
                }
                if l[item].column <= tcol {
                    not_done = false;
                }
            }
        }
        if not_done {
            line -= 1;
        }
    }
    if line == -1 {
        return Pos::new(-1, 0);
    }
    let l = &spec[line as usize];
    let mut item = 0usize;
    let mut ns_item = 0usize;
    let mut dash_found = l[0].ttype == token::DASHES;
    while !dash_found && item + 1 < l.len() && l[item + 1].column <= tcol {
        if l[item + 1].ttype == token::DASHES {
            dash_found = true;
        }
        item += 1;
        if !l[item].subscript {
            ns_item = item;
        }
    }
    if dash_found {
        return Pos::new(-1, 0);
    }
    Pos::new(line as i32, ns_item as i32)
}

fn blocking_position(spec: &Spec, p: Pos) -> Pos {
    let mut line = p.line as i64 - 1;
    let mut item = 0usize;
    let tcol = at(spec, p).column;
    let mut not_done = true;
    while line >= 0 && not_done {
        let l = &spec[line as usize];
        if !l.is_empty() {
            if l[0].ttype == token::PROLOG {
                line = -1;
                not_done = false;
            } else {
                item = 0;
                if is_left_comment(spec, Pos::new(line as i32, 0)) {
                    item = 1;
                }
                while not_done && item < l.len() {
                    if l[item].column >= tcol && !l[item].subscript {
                        not_done = false;
                    } else {
                        item += 1;
                    }
                }
            }
        }
        if not_done {
            line -= 1;
        }
    }
    if line == -1 {
        return Pos::new(-1, 0);
    }
    Pos::new(line as i32, item as i32)
}

fn set_subscript_field(spec: &mut Spec) {
    for line in 0..spec.len() {
        let mut item = 0usize;
        let mut start_sub: i64 = -1;
        let mut nesting = 0;
        while item < spec[line].len() {
            let tok = &spec[line][item];
            if start_sub == -1 {
                if tok.ttype == token::BUILTIN
                    && (sym(&tok.string).symbol_type == symbols::SUBSCRIPTED || tok.string == "^")
                {
                    start_sub = item as i64 + 1;
                }
            } else {
                let st = if tok.ttype == token::BUILTIN {
                    sym(&tok.string).symbol_type
                } else {
                    symbols::NOT_A_SYMBOL
                };
                if (nesting == 0 && st != symbols::LEFT_PAREN)
                    || (nesting == 1 && st == symbols::RIGHT_PAREN)
                {
                    nesting = 0;
                    while start_sub <= item as i64 {
                        spec[line][start_sub as usize].subscript = true;
                        start_sub += 1;
                    }
                    start_sub = -1;
                } else if st == symbols::LEFT_PAREN {
                    nesting += 1;
                } else if st == symbols::RIGHT_PAREN {
                    nesting -= 1;
                }
            }
            item += 1;
        }
    }
}

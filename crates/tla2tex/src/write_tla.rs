//! Port of `tla2tex.WriteTLAFile` (the `-tlaOut` file).

use crate::debug::report_bug;
use crate::jstr::{is_blank, jindex_of, jlast_index_of, jlen, jsub, jsub_from};
use crate::misc::OutputFileWriter;
use crate::token::{self, at, Spec};

pub fn write(spec: &Spec, file_name: &str) {
    let mut w = OutputFileWriter::new(file_name);
    let mut deleting = false;
    let mut multi_below = 0;
    for line in 0..spec.len() {
        let mut out = String::new();
        let mut null_comment = false;
        for item in 0..spec[line].len() {
            let tok = &spec[line][item];
            if item > 0 {
                let prev = &spec[line][item - 1];
                out.push_str(&spaces(tok.column - prev.column - prev.get_width()));
            } else {
                out.push_str(&spaces(tok.column));
            }
            match tok.ttype {
                token::BUILTIN
                | token::NUMBER
                | token::IDENT
                | token::PCAL_LABEL
                | token::DASHES
                | token::END_MODULE
                | token::PROLOG
                | token::EPILOG
                | token::PF_STEP => out.push_str(&tok.string),
                token::STRING => {
                    out.push('"');
                    out.push_str(&tok.string);
                    out.push('"');
                }
                token::COMMENT => {
                    let mut ctok = Some(tok);
                    if tok.subtype() == token::BEGIN_MULTI {
                        deleting = false;
                        multi_below = 0;
                    }
                    let mut comment = String::new();
                    if tok.subtype() == token::MULTI || tok.subtype() == token::NULL {
                        let mut i = 0;
                        while let Some(c) = ctok {
                            if i >= multi_below {
                                break;
                            }
                            let bpos = c.below_align;
                            ctok = None;
                            if !bpos.is_nil() {
                                let b = at(spec, bpos);
                                if b.ttype == token::COMMENT
                                    && (b.subtype() == token::MULTI || b.subtype() == token::NULL)
                                {
                                    ctok = Some(b);
                                }
                            }
                            i += 1;
                        }
                        if let Some(c) = ctok {
                            comment = c.string.clone();
                            if deleting {
                                comment = format!("`^{}", comment);
                            }
                            deleting = unmatched_delete(&comment);
                            comment = remove_deletions(&comment);
                            while deleting && is_blank(&comment) {
                                let Some(c) = ctok else { break };
                                let bpos = c.below_align;
                                ctok = None;
                                if !bpos.is_nil() {
                                    let b = at(spec, bpos);
                                    if b.ttype == token::COMMENT
                                        && (b.subtype() == token::MULTI
                                            || b.subtype() == token::NULL)
                                    {
                                        ctok = Some(b);
                                        multi_below += 1;
                                        comment = b.string.clone();
                                        deleting = unmatched_delete(&format!("`^{}", comment));
                                        comment = remove_deletions(&format!("`^{}", comment));
                                    }
                                }
                            }
                        }
                        if let Some(c) = ctok {
                            if is_blank(&comment) {
                                comment = spaces(jlen(&c.string) as i32);
                            }
                        }
                    } else {
                        comment = remove_deletions(&tok.string);
                        let pad = jlen(&tok.string) as i32 - jlen(&comment) as i32;
                        comment.push_str(&spaces(pad));
                    }
                    if let Some(c) = ctok {
                        comment = replace_quote_tildes(&comment);
                        match c.rsubtype() {
                            token::NORMAL => out.push_str(&format!("(*{}*)", comment)),
                            token::LINE => out.push_str(&format!("\\*{}", comment)),
                            token::BEGIN_OVERRUN => out.push_str(&format!("(*{}", comment)),
                            token::END_OVERRUN => out.push_str(&format!("{}*)", comment)),
                            token::OVERRUN => out.push_str(&comment),
                            _ => report_bug("Bad CommentToken subtype found."),
                        }
                    } else {
                        null_comment = true;
                    }
                }
                _ => report_bug("Bad token type found."),
            }
        }
        if !(null_comment && spec[line].len() == 1) {
            w.put_line(&out);
        }
    }
    w.close();
}

fn spaces(n: i32) -> String {
    " ".repeat(n.max(0) as usize)
}

fn unmatched_delete(s: &str) -> bool {
    jlast_index_of(s, "^'") < jlast_index_of(s, "`^")
}

fn remove_deletions(s: &str) -> String {
    let mut rest = s.to_string();
    let mut start = String::new();
    let mut next_del = jindex_of(&rest, "`^");
    while next_del != -1 {
        start.push_str(&jsub(&rest, 0, next_del as usize));
        rest = jsub_from(&rest, next_del as usize);
        let next_end = jindex_of(&rest, "^'");
        if next_end == -1 {
            next_del = -1;
            rest.clear();
        } else {
            rest = jsub_from(&rest, next_end as usize + 2);
            next_del = jindex_of(&rest, "`^");
        }
    }
    start + &rest
}

fn replace_quote_tildes(s: &str) -> String {
    let mut r = s.to_string();
    for pat in ["`~", "~'", "`.", ".'"] {
        while r.contains(pat) {
            r = r.replacen(pat, "  ", 1);
        }
    }
    r
}

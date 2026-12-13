//! Port of `tla2tex.FormatComments`.

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use crate::debug::{assert_msg, report_bug};
use crate::jstr::{jchar, jlen};
use crate::latex_output::pf_step_string;
use crate::misc::{
    break_string_out, float_to_string, is_capitalized, is_lower_case, is_upper_case, texify,
    texify_ident, write_if_non_null, OutputFileWriter,
};
use crate::params::{self, Params};
use crate::symbols::{self, sym};
use crate::token::{ct, find_pf_step_ctokens, CToken};
use crate::tokenize_comment::{tex_tokenize, ComState};
use crate::tokenize_spec::TokState;

pub const ONE_LINE: i32 = 1;
pub const ZERO_WIDTH: i32 = 2;
pub const PAR: i32 = 3;
pub const RIGHT_MULTI: i32 = 4;

struct Tables {
    words: HashSet<String>,
    ambiguous: HashMap<&'static str, &'static str>,
    align_tokens: HashSet<&'static str>,
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let mut words = HashSet::new();
        for w in crate::jstr::java_lines(crate::resources::get(params::WORD_FILE)) {
            let first = crate::jstr::jsub(&w, 0, 1).to_uppercase();
            let cap = first + &crate::jstr::jsub_from(&w, 1);
            words.insert(w);
            words.insert(cap);
        }
        let ambiguous: HashMap<&'static str, &'static str> = [
            ("_", "\\_"),
            ("(", "("),
            ("[", "["),
            (")", ")"),
            ("]", "]"),
            ("~", "\\ensuremath{\\sim}"),
            ("'", "\\mbox{'}"),
            ("-", "-"),
            ("+", "+"),
            ("*", "*"),
            ("/", "/"),
            ("&", "\\&"),
            ("#", "\\#"),
            (":", ":"),
            ("...", "\\.{\\dots}"),
            ("$", "\\.{\\$}"),
            ("?", "\\.{?}"),
            ("??", "\\.{??}"),
            ("%", "\\.{\\%}"),
            ("!!", "\\.{!!}"),
            (",", ","),
            ("!", "!"),
            (".", "."),
            ("@", "@"),
            ("--", "--"),
        ]
        .into_iter()
        .collect();
        let align_tokens: HashSet<&'static str> = [
            "=>",
            "\\cdot",
            "<=>",
            "\\equiv",
            "~>",
            "-+->",
            "\\ll",
            "\\gg",
            "\\",
            "\\cap",
            "\\intersect",
            "\\cup",
            "\\union",
            "/\\",
            "\\/",
            "\\land",
            "\\lor",
            "\\X",
            "-",
            "+",
            "*",
            "^",
            "|",
            "||",
            "&",
            "&&",
            "++",
            "--",
            "**",
            "^^",
            "|-",
            "|=",
            "-|",
            "=|",
            "<:",
            ":>",
            ":=",
            "::=",
            "(+)",
            "(-)",
            "\\oplus",
            "\\ominus",
            "(.)",
            "\\odot",
            "(/)",
            "\\oslash",
            "(\\X)",
            "\\otimes",
            "\\uplus",
            "\\sqcap",
            "\\sqcup",
            "\\div",
            "\\star",
            "\\o",
            "\\circ",
            "\\bigcirc",
            "\\bullet",
            "\\in",
            "\\notin",
            "=",
            "#",
            "/=",
            "<",
            ">",
            "=<",
            ">=",
            "\\prec",
            "\\succ",
            "\\preceq",
            "\\succeq",
            "\\sim",
            "\\simeq",
            "\\approx",
            "\\doteq",
            "\\asymp",
            "\\sqsubset",
            "\\sqsupset",
            "\\sqsubseteq",
            "\\sqsupseteq",
            "\\propto",
            ":",
            "->",
            "|->",
            "<-",
            "==",
            "ELSE",
            "THEN",
            "LET",
            "IN",
            "[]",
            "..",
            "...",
            "$",
            "$$",
            "%",
            "%%",
            "##",
            "@@",
            "\\times",
            "\\leq",
            "\\geq",
            "\\mod",
            "\\wr",
            "\\cong",
            "-.",
            "@",
        ]
        .into_iter()
        .collect();
        Tables {
            words,
            ambiguous,
            align_tokens,
        }
    })
}

/// `FormatComments.Initialize` (forces the tables to be built, which reads
/// the word resource).
pub fn initialize() {
    tables();
}

pub fn is_word(s: &str) -> bool {
    tables().words.contains(s)
}

pub fn is_ambiguous(s: &str) -> bool {
    tables().ambiguous.contains_key(s)
}

fn get_ambiguous(s: &str) -> String {
    // Java concatenates a possibly-null result, printing "null".
    tables()
        .ambiguous
        .get(s)
        .copied()
        .unwrap_or("null")
        .to_string()
}

/// (char, command, minimum repetitions).
fn repeat_char(ch: char) -> Option<(&'static str, i32)> {
    match ch {
        '-' => Some(("\\cdash", 3)),
        '=' => Some(("\\ceqdash", 3)),
        '^' => Some(("", 3)),
        '#' => Some(("", 3)),
        '_' => Some(("\\usdash", 2)),
        '~' => Some(("\\tdash", 2)),
        '*' => Some(("", 3)),
        '.' => Some(("", 4)),
        '+' => Some(("", 3)),
        _ => None,
    }
}

pub fn is_repeat_char(ch: char) -> bool {
    repeat_char(ch).is_some()
}

fn get_repeat_char_command(ch: char) -> &'static str {
    repeat_char(ch).unwrap_or_else(|| crate::error::npe()).0
}

pub fn get_repeat_char_min(ch: char) -> i32 {
    repeat_char(ch).unwrap_or_else(|| crate::error::npe()).1
}

fn is_align_token(s: &str) -> bool {
    tables().align_tokens.contains(s)
}

type Com = Vec<Vec<CToken>>;

/// (line, item) of a CToken, or `None` for `CToken.nullCToken`.
type CRef = Option<(usize, usize)>;

fn cget(com: &Com, r: CRef) -> CToken {
    match r {
        Some((l, i)) => com[l][i].clone(),
        None => CToken::null(),
    }
}

fn next_ctoken(com: &Com, line: usize, item: usize) -> CRef {
    if item + 1 < com[line].len() {
        Some((line, item + 1))
    } else if line + 1 < com.len() && !com[line + 1].is_empty() {
        Some((line + 1, 0))
    } else {
        None
    }
}

fn previous_ctoken(com: &Com, line: usize, item: usize) -> CRef {
    if item > 0 {
        Some((line, item - 1))
    } else if line > 0 && !com[line - 1].is_empty() {
        Some((line - 1, com[line - 1].len() - 1))
    } else {
        None
    }
}

fn possible_alignment(com: &Com, line: usize, item: usize) -> bool {
    let t = &com[line][item];
    let p = &com[line][item - 1];
    t.column > p.column + p.get_width() + 1
        || (t.column > p.column + p.get_width()
            && p.ttype == ct::BUILTIN
            && p.string != "."
            && p.string != ",")
}

fn is_previous_adjacent(com: &Com, line: usize, item: usize) -> bool {
    item > 0
        && com[line][item - 1].column + com[line][item - 1].get_width() == com[line][item].column
}

fn is_next_adjacent(com: &Com, line: usize, item: usize) -> bool {
    item + 1 < com[line].len()
        && com[line][item].column + com[line][item].get_width() == com[line][item + 1].column
}

fn set<F: FnOnce(&mut CToken)>(com: &mut Com, r: CRef, f: F) {
    if let Some((l, i)) = r {
        f(&mut com[l][i]);
    }
}

/// `FormatComments.WriteComment`.
#[allow(clippy::too_many_arguments)]
pub fn write_comment(
    writer: &mut OutputFileWriter,
    vec: &[String],
    comment_type: i32,
    indent_or_width: f32,
    tla_mode: bool,
    cs: &mut ComState,
    ts: &TokState,
    p: &Params,
) {
    let tokens = if tla_mode {
        cs.tokenize(vec, ts)
    } else {
        tex_tokenize(vec)
    };
    let Some(mut tokens) = tokens else {
        return;
    };
    find_pf_step_ctokens(&mut tokens);
    if tla_mode {
        adjust_is_tla(&mut tokens, p);
    }
    inner_write_comment(writer, &tokens, comment_type, indent_or_width, p);
}

/// `FormatComments.adjustIsTLA`.
pub fn adjust_is_tla(com: &mut Com, p: &Params) {
    for line in 0..com.len() {
        for item in 0..com[line].len() {
            if com[line][item].is_tla {
                continue;
            }
            let pr = previous_ctoken(com, line, item);
            let nr = next_ctoken(com, line, item);
            let tstr = com[line][item].string.clone();
            if tstr == "'" && is_next_adjacent(com, line, item) && cget(com, nr).ttype == ct::IDENT
            {
                com[line][item].is_ambiguous = false;
                set(com, nr, |t| {
                    t.is_ambiguous = false;
                    t.is_tla = false;
                });
            }
            if tstr == "-" && is_previous_adjacent(com, line, item) {
                let ptok = cget(com, pr);
                if item == com[line].len() - 1 && ptok.ttype == ct::IDENT && !ptok.is_tla {
                    com[line][item].is_ambiguous = false;
                    set(com, pr, |t| t.is_ambiguous = false);
                }
                let ptok = cget(com, pr);
                let ntok = cget(com, nr);
                if is_next_adjacent(com, line, item)
                    && ntok.ttype == ct::IDENT
                    && (!ntok.is_tla || !ptok.is_tla)
                {
                    com[line][item].is_ambiguous = false;
                    set(com, pr, |t| t.is_ambiguous = false);
                    set(com, nr, |t| t.is_ambiguous = false);
                }
            }
            if tstr == "+" && is_previous_adjacent(com, line, item) && cget(com, pr).string == "TLA"
            {
                com[line][item].is_ambiguous = false;
                set(com, pr, |t| t.is_ambiguous = false);
            }
        }
    }

    for line in 0..com.len() {
        for item in 0..com[line].len() {
            if com[line][item].string == "."
                && is_next_adjacent(com, line, item)
                && com[line][item + 1].ttype == ct::IDENT
            {
                com[line][item].is_tla = true;
                com[line][item + 1].is_tla = true;
                if is_previous_adjacent(com, line, item) {
                    com[line][item - 1].is_tla = true;
                }
            } else if (com[line][item].string == "(" || com[line][item].string == "[")
                && is_previous_adjacent(com, line, item)
            {
                com[line][item].is_tla = true;
                com[line][item - 1].is_tla = true;
            }
        }
    }

    for line in 0..com.len() {
        for item in 0..com[line].len() {
            let ptok = cget(com, previous_ctoken(com, line, item));
            let tok = &com[line][item];
            let tstr = &tok.string;
            if tok.ttype == ct::IDENT
                && tok.is_ambiguous
                && !(is_lower_case(tstr)
                    || (is_upper_case(tstr) && is_word(&tstr.to_lowercase()))
                    || (is_capitalized(tstr)
                        && (item == 0
                            || ptok.string == "."
                            || ptok.string == "("
                            || ptok.string == ")"
                            || ptok.ttype == ct::RIGHT_DQUOTE
                            || ptok.ttype == ct::LEFT_DQUOTE
                            || ptok.column + ptok.get_width() <= tok.column - 2)))
            {
                com[line][item].is_tla = true;
            }
        }
    }

    for line in 0..com.len() {
        for item in 0..com[line].len() {
            let n = com[line].len();
            let tok = &com[line][item];
            if tok.ttype == ct::BUILTIN
                && is_upper_case(&tok.string)
                && ((item > 0
                    && com[line][item - 1].ttype == ct::IDENT
                    && !com[line][item - 1].is_tla
                    && is_upper_case(&com[line][item - 1].string))
                    || (item + 1 < n
                        && com[line][item + 1].ttype == ct::IDENT
                        && !com[line][item + 1].is_tla
                        && is_upper_case(&com[line][item + 1].string)))
            {
                com[line][item].ttype = ct::IDENT;
                com[line][item].is_tla = false;
            }
        }
    }

    let mut paren_level = 0;
    for line in 0..com.len() {
        for item in 0..com[line].len() {
            if paren_level > 0 {
                com[line][item].is_tla = true;
            }
            let tok = &com[line][item];
            if tok.ttype == ct::BUILTIN
                && sym(&tok.string).symbol_type == symbols::LEFT_PAREN
                && (paren_level > 0 || tok.is_tla)
            {
                paren_level += 1;
            } else if tok.ttype == ct::BUILTIN
                && (sym(&tok.string).symbol_type == symbols::RIGHT_PAREN || tok.string == "]_")
                && paren_level > 0
            {
                paren_level -= 1;
            }
        }
    }

    for line in 0..com.len() {
        for item in 0..com[line].len() {
            let pr = previous_ctoken(com, line, item);
            let nr = next_ctoken(com, line, item);
            let tok = com[line][item].clone();
            if !tok.is_tla && tok.is_ambiguous {
                match tok.ttype {
                    ct::IDENT | ct::NUMBER => {
                        if p.tla_comment_option {
                            com[line][item].is_tla = true;
                        } else {
                            let ptok = cget(com, pr);
                            if ptok.ttype == ct::BUILTIN {
                                let st = sym(&ptok.string).symbol_type;
                                if (st == symbols::INFIX || st == symbols::PREFIX)
                                    && (ptok.is_tla || ptok.is_ambiguous)
                                {
                                    com[line][item].is_tla = true;
                                    set(com, pr, |t| t.is_tla = true);
                                }
                            }
                        }
                        let ntok = cget(com, nr);
                        if ntok.ttype == ct::BUILTIN {
                            let st = sym(&ntok.string).symbol_type;
                            if (st == symbols::INFIX || st == symbols::POSTFIX)
                                && (ntok.is_tla || ntok.is_ambiguous)
                            {
                                com[line][item].is_tla = true;
                                set(com, nr, |t| t.is_tla = true);
                            }
                        }
                    }
                    ct::BUILTIN => {
                        let st = sym(&tok.string).symbol_type;
                        let ntok = cget(com, nr);
                        if (st == symbols::PREFIX || st == symbols::INFIX)
                            && (ntok.is_tla || ntok.is_ambiguous)
                        {
                            com[line][item].is_tla = true;
                            set(com, nr, |t| t.is_tla = true);
                        }
                        let ptok = cget(com, pr);
                        if (st == symbols::INFIX || st == symbols::POSTFIX)
                            && (ptok.is_tla || ptok.is_ambiguous)
                        {
                            com[line][item].is_tla = true;
                            set(com, pr, |t| t.is_tla = true);
                        }
                    }
                    _ => report_bug("FormatComments.adjustIsTLA: ambiguous CToken of wrong type"),
                }
            }
        }
    }

    let mut this_comment_tla: HashSet<String> = HashSet::new();
    for l in com.iter() {
        for t in l {
            if t.ttype == ct::IDENT && t.is_tla {
                this_comment_tla.insert(t.string.clone());
            }
        }
    }
    for l in com.iter_mut() {
        for t in l.iter_mut() {
            if t.is_ambiguous && !is_word(&t.string) && this_comment_tla.contains(&t.string) {
                t.is_tla = true;
            }
        }
    }
    for l in com.iter_mut() {
        for t in l.iter_mut() {
            if t.ttype == ct::VERB || t.ttype == ct::TEX {
                t.is_tla = false;
            }
        }
    }
}

fn is_tla_line(l: &[CToken]) -> bool {
    l.iter().all(|t| t.is_tla)
}

fn is_par_type(t: i32) -> bool {
    t == PAR || t == RIGHT_MULTI
}

fn close_paragraph(
    writer: &mut OutputFileWriter,
    cur_output: &str,
    open_math: bool,
    open_verb: bool,
) {
    let mut cur = cur_output.to_string();
    if open_math {
        cur.push_str("}%");
    }
    if open_verb {
        write_if_non_null(writer, &cur);
        cur.clear();
        writer.put_line("\\end{verbatim}");
        writer.put_line("\\end{minipage}");
    }
    write_if_non_null(writer, &cur);
    writer.put_line(&format!("\\end{{{}}}%", params::LATEX_COMMENT_PAR));
}

/// `FormatComments.InnerWriteComment`.
fn inner_write_comment(
    writer: &mut OutputFileWriter,
    com: &Com,
    comment_type: i32,
    indent_or_width: f32,
    p: &Params,
) {
    let n = com.len();
    let mut line_type = vec![0i32; n];
    let mut par_start: Vec<String> = vec![String::new(); n];
    let mut one_line = vec![false; n];

    let mut prev_aligned = false;
    let mut line = 0usize;
    while line < n {
        let mut this_aligned = false;
        if line + 1 < n && !com[line + 1].is_empty() {
            let mut m = 0usize;
            let mut nn = 0usize;
            let lastn = com[line + 1].len();
            while !this_aligned
                && m < com[line].len()
                && com[line][m].column <= com[line + 1][lastn - 1].column
            {
                let mtok = &com[line][m];
                if (is_align_token(&mtok.string) || mtok.ttype == ct::REP_CHAR)
                    && !(is_previous_adjacent(com, line, m) && is_next_adjacent(com, line, m))
                {
                    while !this_aligned && nn < lastn && mtok.column >= com[line + 1][nn].column {
                        let ntok = &com[line + 1][nn];
                        if mtok.column == ntok.column
                            && mtok.string == ntok.string
                            && !(is_previous_adjacent(com, line + 1, nn)
                                && is_next_adjacent(com, line + 1, nn))
                        {
                            this_aligned = true;
                        }
                        nn += 1;
                    }
                }
                m += 1;
            }
        }
        one_line[line] = this_aligned
            || is_tla_line(&com[line])
            || (prev_aligned
                && line + 1 < n
                && !com[line + 1].is_empty()
                && com[line][0].column > com[line + 1][0].column);
        if this_aligned && (line + 2 == n || com[line + 2].is_empty()) {
            one_line[line + 1] = true;
        }
        prev_aligned = this_aligned;
        line += 1;
    }

    line = 0;
    while line + 1 < n {
        if !com[line].is_empty() {
            let tok = &com[line][0];
            if !com[line + 1].is_empty()
                && tok.string == com[line + 1][0].string
                && (tok.ttype != ct::IDENT
                    || (jlen(&tok.string) >= 4 && tok.is_ambiguous)
                    || tok.is_tla)
                && tok.is_tla == com[line + 1][0].is_tla
            {
                one_line[line] = true;
                if line + 2 == n || com[line + 2].is_empty() {
                    one_line[line + 1] = true;
                }
            }
        }
        line += 1;
    }

    line = 0;
    while line + 1 < n {
        if !com[line].is_empty()
            && com[line][0].ttype == ct::NUMBER
            && !com[line + 1].is_empty()
            && com[line + 1][0].ttype == ct::NUMBER
        {
            one_line[line] = true;
            if line + 2 == n || com[line + 2].is_empty() {
                one_line[line + 1] = true;
            }
        }
        line += 1;
    }

    line = 0;
    while line < n {
        let mut item_no = 1usize;
        let mut max_unaligned = line + 1;
        while item_no <= 5 && item_no < com[line].len() {
            if possible_alignment(com, line, item_no) {
                let col = com[line][item_no].column;
                let mut next_line = line + 1;
                while next_line < n
                    && item_no < com[next_line].len()
                    && possible_alignment(com, next_line, item_no)
                    && com[next_line][item_no].column == col
                {
                    next_line += 1;
                }
                if next_line > max_unaligned {
                    max_unaligned = next_line;
                }
            }
            item_no += 1;
        }
        if max_unaligned - line >= 3 {
            let mut kk = line;
            while kk + 1 < max_unaligned {
                one_line[kk] = true;
                kk += 1;
            }
            if max_unaligned == n || com[max_unaligned].is_empty() {
                one_line[max_unaligned - 1] = true;
            }
        }
        line += 1;
    }

    for (l, ol) in com.iter().zip(one_line.iter_mut()) {
        if !l.is_empty() && l.iter().all(|t| t.ttype == ct::REP_CHAR) {
            *ol = true;
        }
    }

    let mut margin_depth: usize = 0;
    let mut margin = [0i32; 200];
    margin[0] = 999;
    for l in com.iter() {
        if !l.is_empty() && l[0].column < margin[0] {
            margin[0] = l[0].column;
        }
    }

    if is_par_type(comment_type) {
        line = 0;
        while line < n {
            if com[line].is_empty() {
                line_type[line] = -2;
                line += 1;
            } else {
                let mut next_par_line = line + 1;
                let mut new_margin = com[line][0].column;
                let mut label_item = 0usize;
                let mut pop_arg = 0;
                let mut nest_arg = "F";
                let mut is_label_arg = "F";
                let mut is_label = false;
                let mut dim1 = 0i32;
                let mut dim2 = 0i32;
                // Java: (type == VERB) || (type == TEX) && (length == 1)
                if com[line][0].ttype == ct::VERB
                    || (com[line][0].ttype == ct::TEX && com[line].len() == 1)
                {
                    let tok_type = com[line][0].ttype;
                    if tok_type == ct::VERB {
                        pop_arg = margin_depth;
                        margin_depth = 0;
                    } else {
                        new_margin = com[line][0].column;
                        while margin[margin_depth] > new_margin {
                            margin_depth = margin_depth.wrapping_sub(1);
                            pop_arg += 1;
                        }
                        dim1 = com[line][0].column - margin[margin_depth];
                    }
                    while next_par_line < n
                        && !com[next_par_line].is_empty()
                        && com[next_par_line][0].ttype == tok_type
                    {
                        next_par_line += 1;
                    }
                } else {
                    if !one_line[line]
                        && line + 1 < n
                        && !com[line + 1].is_empty()
                        && !one_line[line + 1]
                        && com[line + 1][0].column >= com[line][0].column
                    {
                        new_margin = com[line + 1][0].column;
                        next_par_line = line + 2;
                        while next_par_line < n
                            && !com[next_par_line].is_empty()
                            && !one_line[next_par_line]
                            && com[next_par_line][0].column == new_margin
                        {
                            next_par_line += 1;
                        }
                    }
                    let mut left_margin = com[line][0].column;
                    if left_margin > new_margin {
                        left_margin = new_margin;
                    }
                    while margin[margin_depth] > left_margin {
                        margin_depth = margin_depth.wrapping_sub(1);
                        pop_arg += 1;
                    }
                    dim1 = com[line][0].column - margin[margin_depth];
                    let nest = margin[margin_depth] != new_margin;
                    if nest {
                        nest_arg = "T";
                    }
                    if com[line][0].column < new_margin {
                        let mut i = 0usize;
                        while i + 1 < com[line].len() && com[line][i + 1].column <= new_margin {
                            i += 1;
                        }
                        is_label = com[line][i].column == new_margin;
                        if is_label {
                            label_item = i;
                            is_label_arg = "T";
                        }
                    }
                    if is_label {
                        dim2 = com[line][label_item].column
                            - com[line][label_item - 1].column
                            - com[line][label_item - 1].get_width();
                    } else {
                        dim2 = new_margin - com[line][0].column;
                    }
                    if nest {
                        margin_depth += 1;
                        margin[margin_depth] = new_margin;
                    }
                }
                line_type[line] = label_item as i32;
                let temp = format!(
                    "\\begin{{{}}}{{{}}}{{{}}}{{{}}}{{{}}}{{{}}}{{",
                    params::LATEX_COMMENT_PAR,
                    pop_arg,
                    nest_arg,
                    is_label_arg,
                    float_to_string(p.latex_comment_left_space(dim1), 2),
                    float_to_string(p.latex_comment_left_space(dim2), 2)
                );
                par_start[line] = if is_label { temp + "%" } else { temp + "}%" };
                line += 1;
                while line < next_par_line {
                    line_type[line] = -1;
                    line += 1;
                }
            }
        }
    } else if n != 0 {
        line_type[0] = -1;
    }

    line = 0;
    while line < n && line_type[line] == -2 {
        line += 1;
    }
    let mut end_line = n;
    while end_line > line && line_type[end_line - 1] == -2 {
        end_line -= 1;
    }
    if line == end_line || (!is_par_type(comment_type) && com[0].is_empty()) {
        if comment_type == ONE_LINE {
            writer.put_line(&format!("{}{{}}%", params::LATEX_ONE_LINE_COMMENT_COMMAND));
        }
        return;
    }

    match comment_type {
        ONE_LINE | ZERO_WIDTH => {
            let cmd = if comment_type == ONE_LINE {
                params::LATEX_ONE_LINE_COMMENT_COMMAND
            } else {
                params::LATEX_ZERO_WIDTH_COMMENT_COMMAND
            };
            let mut s = format!("{}{{", cmd);
            if !com[0].is_empty() && com[0][0].column > 0 {
                s.push_str(&format!(
                    "{}{{{}}}",
                    params::LATEX_SPACE_COMMAND,
                    float_to_string(p.latex_comment_left_space(com[0][0].column - 1), 2)
                ));
            }
            writer.put_line(&(s + "%"));
        }
        PAR => {
            let mut indent = indent_or_width;
            if indent < -1.0 {
                indent = p.latex_comment_left_space(margin[0]);
            }
            writer.put_line(&format!(
                "\\begin{{{}}}{{{}}}%",
                params::LATEX_LEFT_MULTI_LINE_COMMENT,
                float_to_string(indent, 2)
            ));
        }
        RIGHT_MULTI => {
            writer.put_line(&format!(
                "\\begin{{{}}}{{{}}}%",
                params::LATEX_RIGHT_MULTI_LINE_COMMENT,
                float_to_string(indent_or_width, 2)
            ));
        }
        _ => report_bug("The impossible has happened in FormatComments.InnerWriteComment"),
    }

    let mut cur = String::new();
    let mut open_par = false;
    let mut open_verb = false;
    let mut open_math = false;
    let mut open_label = false;
    while line < end_line {
        if line_type[line] == -2 {
            if open_par {
                close_paragraph(writer, &cur, open_math, open_verb);
                open_par = false;
                open_math = false;
                open_verb = false;
                cur.clear();
            }
            let mut blank = 0;
            while line_type[line] == -2 {
                blank += 1;
                line += 1;
            }
            line -= 1;
            writer.put_line(&format!(
                "{}{{{}}}%",
                params::LATEX_COMMENT_VSPACE_CMD,
                float_to_string(p.latex_comment_vspace(blank), 2)
            ));
        } else {
            if line_type[line] != -1 {
                if open_par {
                    close_paragraph(writer, &cur, open_math, open_verb);
                    open_math = false;
                    open_verb = false;
                    cur.clear();
                }
                writer.put_line(&par_start[line]);
                open_par = true;
                assert_msg(
                    !(open_verb || open_math),
                    "FormatComments.InnerWriteComment: Invariant (openMath \\/ openVerb) => openPar  violated",
                );
                open_label = line_type[line] > 0;
            }
            assert_msg(
                cur.is_empty(),
                "FormatComments.InnerWriteComment: Output not processed\n    when it should have been",
            );
            let mut item = 0usize;
            while item < com[line].len() {
                if open_label && item as i32 == line_type[line] {
                    if open_math {
                        cur.push('}');
                        open_math = false;
                    }
                    break_string_out(writer, &(cur.clone() + "}%"));
                    cur.clear();
                    open_label = false;
                }
                if com[line][item].ttype == ct::VERB {
                    if open_math {
                        cur.push('}');
                        open_math = false;
                    }
                    if is_par_type(comment_type) && !open_label && item == 0 {
                        assert_msg(
                            cur.is_empty(),
                            "FormatComments.InnerWriteComment: failed to write curOutput",
                        );
                        if !open_verb {
                            writer.put_line("\\begin{minipage}[t]{\\linewidth}");
                            writer.put_line("\\begin{verbatim}");
                            open_verb = true;
                            let mut w = com[line][item].column;
                            while w > 0 {
                                cur.push(' ');
                                w -= 1;
                            }
                        }
                        writer.put_line(&(cur.clone() + &com[line][0].string));
                        cur.clear();
                    } else {
                        cur.push_str(&texify(&com[line][item].string));
                    }
                } else {
                    if open_verb {
                        writer.put_line("\\end{verbatim}%");
                        writer.put_line("\\end{minipage}");
                        open_verb = false;
                    }
                    let tok = &com[line][item];
                    let ptok = cget(com, previous_ctoken(com, line, item));
                    if open_math && (!tok.is_tla || tok.ttype == ct::TEX) {
                        cur.push('}');
                        open_math = false;
                    }
                    if !is_previous_adjacent(com, line, item)
                        && !(line_type[line] >= 0 && (item == 0 || item as i32 == line_type[line]))
                    {
                        if item > 0 && ptok.column + ptok.get_width() <= tok.column - 5 {
                            cur.push_str(&format!(
                                "{}{{{}}}",
                                params::LATEX_SPACE_COMMAND,
                                float_to_string(
                                    p.latex_comment_left_space(
                                        tok.column - (ptok.column + ptok.get_width())
                                    ),
                                    2
                                )
                            ));
                        } else if tok.is_tla
                            && ptok.is_tla
                            && (tok.ttype != ct::BUILTIN
                                || sym(&tok.string).symbol_type == symbols::PREFIX
                                || sym(&tok.string).symbol_type == symbols::KEYWORD)
                            && tok.ttype != ct::RIGHT_DQUOTE
                            && (ptok.ttype != ct::BUILTIN
                                || sym(&ptok.string).symbol_type == symbols::POSTFIX
                                || sym(&ptok.string).symbol_type == symbols::KEYWORD)
                            && ptok.ttype != ct::LEFT_DQUOTE
                        {
                            cur.push_str("} \\ensuremath{");
                        } else {
                            cur.push(' ');
                        }
                    }
                    if !open_math && tok.is_tla {
                        cur.push_str("\\ensuremath{");
                        open_math = true;
                    }
                    match tok.ttype {
                        ct::BUILTIN => {
                            if tok.is_tla {
                                cur.push_str(&sym(&tok.string).tex_string);
                                let l = jlen(&tok.string);
                                if jchar(&tok.string, l - 1) == '_' && l != 1 {
                                    cur.push_str("\\_");
                                }
                            } else {
                                cur.push_str(&get_ambiguous(&tok.string));
                            }
                        }
                        ct::NUMBER => cur.push_str(&texify(&tok.string)),
                        ct::STRING => cur.push_str(&format!(
                            "{}{{{}}}",
                            params::LATEX_STRING_COMMAND,
                            texify(&tok.string)
                        )),
                        ct::PF_STEP => cur.push_str(&pf_step_string(&tok.string)),
                        ct::IDENT => cur.push_str(&texify_ident(&tok.string)),
                        ct::OTHER => cur.push_str(&texify(&tok.string)),
                        ct::REP_CHAR => {
                            let c0 = jchar(&tok.string, 0);
                            let mut out_s = get_repeat_char_command(c0).to_string();
                            if out_s.is_empty() {
                                out_s = texify(&tok.string);
                            } else {
                                out_s = format!("{}{{{}}}", out_s, tok.get_width());
                            }
                            if com[line].len() == 1 {
                                if line_type[line] == -1 {
                                    out_s = format!("{{\\par}}{}", out_s);
                                }
                                if line + 1 < line_type.len() && line_type[line + 1] == -1 {
                                    out_s.push_str("{\\par}");
                                }
                            }
                            cur.push_str(&out_s);
                        }
                        ct::LEFT_DQUOTE => {
                            cur.push_str(if tok.is_tla { "\\mbox{``}" } else { "``" })
                        }
                        ct::RIGHT_DQUOTE => {
                            cur.push_str(if tok.is_tla { "\\mbox{''}" } else { "''" })
                        }
                        ct::TEX => cur.push_str(&tok.string),
                        _ => {
                            report_bug("Bad CToken type found in FormatComments.InnerWriteComment")
                        }
                    }
                }
                item += 1;
            }
        }
        write_if_non_null(writer, &cur);
        cur.clear();
        line += 1;
    }

    if is_par_type(comment_type) && open_par {
        close_paragraph(writer, &cur, open_math, open_verb);
        cur.clear();
    } else if open_math {
        cur.push('}');
    }
    match comment_type {
        ONE_LINE | ZERO_WIDTH => break_string_out(writer, &(cur + "}%")),
        PAR => {
            write_if_non_null(writer, &cur);
            writer.put_line(&format!(
                "\\end{{{}}}%",
                params::LATEX_LEFT_MULTI_LINE_COMMENT
            ));
        }
        RIGHT_MULTI => {
            write_if_non_null(writer, &cur);
            writer.put_line(&format!(
                "\\end{{{}}}%",
                params::LATEX_RIGHT_MULTI_LINE_COMMENT
            ));
        }
        _ => report_bug("The impossible happened in FormatComments.InnerWriteComment"),
    }
}

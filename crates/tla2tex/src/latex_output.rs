//! Port of `tla2tex.LaTeXOutput`.

use crate::debug::{assert_msg, println, report_bug, report_error};
use crate::format_comments::{self as fc, write_comment};
use crate::jstr::{jindex_of_from, jlen, jsub, jsub_from, parse_int};
use crate::misc::{
    break_string_out, float_to_string, string_to_float, texify, texify_ident, texify_pcal_label,
    write_if_non_null, OutputFileWriter,
};
use crate::params::{self, Params};
use crate::symbols::{self, sym};
use crate::token::{self, at, Pos, Spec};
use crate::tokenize_comment::ComState;
use crate::tokenize_spec::TokState;

/// The mutable program state threaded through the output routines.
pub struct Ctx {
    pub p: Params,
    pub ts: TokState,
    pub cs: ComState,
}

impl Ctx {
    pub fn new(p: Params) -> Ctx {
        Ctx {
            p,
            ts: TokState::default(),
            cs: ComState::default(),
        }
    }

    fn write_comment(
        &mut self,
        w: &mut OutputFileWriter,
        vec: &[String],
        typ: i32,
        iow: f32,
        tla_mode: bool,
    ) {
        write_comment(w, vec, typ, iow, tla_mode, &mut self.cs, &self.ts, &self.p);
    }

    /// `LaTeXOutput.WriteAlignmentFile`.
    pub fn write_alignment_file(&mut self, spec: &Spec) {
        let f = self.p.latex_alignment_file.clone();
        let mut w = self.start_latex_output(&f);
        self.inner_write_alignment_file(spec, &mut w, true);
    }

    /// `LaTeXOutput.WriteTeXAlignmentFile`.
    pub fn write_tex_alignment_file(&mut self, spec: &Spec, preamble: &[String], linewidth: f32) {
        let mut w = OutputFileWriter::new(&format!("{}.tex", self.p.latex_alignment_file));
        w.put_line("\\batchmode");
        for l in preamble {
            w.put_line(l);
        }
        if linewidth >= 0.0 {
            w.put_line(&format!(
                "\\setlength{{\\textwidth}}{{{}pt}}",
                float_to_string(linewidth, 2)
            ));
        }
        w.put_line("\\begin{document}");
        w.put_line("\\makeatletter");
        w.put_line("\\chardef\\%=`\\%");
        self.inner_write_alignment_file(spec, &mut w, false);
    }

    fn inner_write_alignment_file(
        &mut self,
        spec: &Spec,
        w: &mut OutputFileWriter,
        tla_mode: bool,
    ) {
        let mut line = 0usize;
        let mut in_prolog = true;
        while in_prolog && line < spec.len() {
            if !spec[line].is_empty() && spec[line][0].ttype != token::PROLOG {
                in_prolog = false;
            } else {
                line += 1;
            }
        }
        if self.p.comment_shading {
            w.put_line("\\setboolean{shading}{true}");
        }
        let mut in_begin_module = false;
        let mut in_sub = false;
        while line < spec.len() {
            let mut out = format!("{}{{", params::LATEX_START_ALIGN_LINE);
            let mut item = 0usize;
            while item < spec[line].len() {
                let tok = &spec[line][item];
                if in_sub && !tok.subscript {
                    in_sub = false;
                    out.push('}');
                }
                if tok.is_alignment_point {
                    out.push_str(&format!(
                        "}}{}{{{}}}{{{}}}{{",
                        params::LATEX_ALIGN_POINT,
                        line,
                        item
                    ));
                }
                match tok.ttype {
                    token::BUILTIN => {
                        let s = sym(&tok.string);
                        let st = s.symbol_type;
                        if !in_sub
                            && (st == symbols::SUBSCRIPTED || tok.string == "^")
                            && item + 1 < spec[line].len()
                            && spec[line][item + 1].subscript
                        {
                            in_sub = true;
                            if st == symbols::SUBSCRIPTED {
                                out.push_str(&format!(" {}_{{", s.tex_string));
                            } else {
                                out.push_str(" ^{");
                            }
                        } else {
                            out.push(' ');
                            out.push_str(&s.tex_string);
                        }
                    }
                    token::NUMBER | token::IDENT => {
                        out.push(' ');
                        out.push_str(&texify(&tok.string));
                    }
                    token::PCAL_LABEL => {
                        out.push(' ');
                        out.push_str(&texify_pcal_label(&tok.string));
                    }
                    token::STRING => {
                        out.push_str(&format!("{}{{{}}}", params::LATEX_STRING_COMMAND, fix_string(&tok.string)));
                    }
                    token::PF_STEP => {
                        out.push_str(&pf_step_string(&tok.string));
                        if tok.needs_space() {
                            out.push_str("\\ ");
                        }
                    }
                    token::COMMENT => match tok.subtype() {
                        token::ONE_LINE => {
                            if item != 0 {
                                out.push('%');
                                write_if_non_null(w, &out);
                                out.clear();
                                let vec = vec![tok.string.clone()];
                                self.write_comment(w, &vec, fc::ONE_LINE, 0.0, tla_mode);
                            }
                        }
                        token::BEGIN_MULTI | token::NULL | token::MULTI | token::PAR => {}
                        _ => report_bug(&format!(
                            "Bad comment token subtype at position ({}, {})\n    in LaTeXOutput.WriteAlignmentFile",
                            line, item
                        )),
                    },
                    token::DASHES => {
                        if in_begin_module {
                            out.push_str(&format!("}}{}{{", params::LATEX_ALIGN_RIGHT_DASH));
                            in_begin_module = false;
                        } else if item + 1 < spec[line].len() && spec[line][item + 1].string == "MODULE" {
                            out.push_str(&format!("}}{}{{", params::LATEX_ALIGN_LEFT_DASH));
                            in_begin_module = true;
                        } else {
                            out.push_str(&format!("}}{}{{", params::LATEX_ALIGN_DASH));
                        }
                    }
                    token::END_MODULE => {
                        out.push_str(&format!("}}{}{{", params::LATEX_ALIGN_END_MODULE));
                    }
                    token::EPILOG => {}
                    _ => report_bug(&format!(
                        "Bad token type at position ({}, {})\n    in LaTeXOutput.WriteAlignmentFile",
                        line, item
                    )),
                }
                item += 1;
            }
            if in_sub {
                out.push('}');
                in_sub = false;
            }
            out.push('}');
            break_string_out(w, &out);
            line += 1;
        }
        w.put_line("\\end{document}");
        w.close();
    }

    fn start_latex_output(&self, file_name: &str) -> OutputFileWriter {
        let mut w = OutputFileWriter::new(&format!("{}.tex", self.prepend_meta_dir(file_name)));
        let p = &self.p;
        w.put_line("\\batchmode %% Suppresses most terminal output.");
        if p.latex_pt_size == 10 {
            w.put_line("\\documentclass{article}");
        } else {
            w.put_line(&format!(
                "\\documentclass[{}pt]{{article}}",
                p.latex_pt_size
            ));
        }
        if p.comment_shading {
            w.put_line("\\usepackage{color}");
            w.put_line(&format!(
                "\\definecolor{{boxshade}}{{gray}}{{{}}}",
                crate::jstr::jfloat(p.ps_gray_level)
            ));
        }
        w.put_line(&format!(
            "\\setlength{{\\textwidth}}{{{}pt}}",
            p.latex_textwidth
        ));
        w.put_line(&format!(
            "\\setlength{{\\textheight}}{{{}pt}}",
            p.latex_textheight
        ));
        if p.latex_hoffset != 0 {
            w.put_line(&format!(
                "\\addtolength{{\\hoffset}}{{{}pt}}",
                p.latex_hoffset
            ));
        }
        if p.latex_voffset != 0 {
            w.put_line(&format!(
                "\\addtolength{{\\voffset}}{{{}pt}}",
                p.latex_voffset
            ));
        }
        if p.user_style_file.is_empty() {
            for l in crate::jstr::java_lines(crate::resources::get(params::LATEX_STYLE_FILE)) {
                w.put_line(&l);
            }
        } else {
            w.put_line(&format!("\\usepackage{{{}}}", p.user_style_file));
        }
        w.put_line("\\begin{document}");
        w.put_line("\\tlatex");
        w
    }

    /// `LaTeXOutput.RunLaTeX`.
    pub fn run_latex(&self, file_name: &str) {
        let cmd = format!("{} {}.tex", self.p.latex_command, file_name);
        crate::exec::execute_command(&cmd, &self.p);
    }

    /// `LaTeXOutput.SetDimensions`.
    pub fn set_dimensions(&self, spec: &mut Spec) {
        let log = format!("{}.log", self.p.latex_alignment_file);
        let path = self.prepend_meta_dir(&log);
        let bytes = match std::fs::read(&path) {
            Ok(b) => b,
            Err(_) => report_error(&format!(
                "Could not read file {}.log\n    written by LaTeX",
                self.p.latex_alignment_file
            )),
        };
        for input in crate::jstr::java_lines(&crate::jstr::decode(&bytes)) {
            if jlen(&input) > 2 && jsub(&input, 0, 3) == "\\%{" {
                let mut start = 3usize;
                let mut after = jindex_of_from(&input, "}", start as i32);
                let line = parse_int(&jsub(&input, start, java_end(after)));
                start = after as usize + 2;
                after = jindex_of_from(&input, "}", start as i32);
                let item = parse_int(&jsub(&input, start, java_end(after)));
                start = after as usize + 2;
                after = jindex_of_from(&input, "p", start as i32);
                let dist = string_to_float(&jsub(&input, start, java_end(after)));
                let row = java_index(spec, line);
                let len = row.len();
                if item < 0 || item as usize >= len {
                    crate::error::throw_java(format!(
                        "java.lang.ArrayIndexOutOfBoundsException: Index {} out of bounds for length {}",
                        item, len
                    ));
                }
                row[item as usize].dist_from_margin = dist;
            }
        }

        let mut pos_cols: Vec<(i32, i32, i32)> = Vec::new(); // (line, item, column)
        for (l, row) in spec.iter().enumerate() {
            for (i, t) in row.iter().enumerate() {
                pos_cols.push((l as i32, i as i32, t.column));
            }
        }
        // PosAndCol.compareTo: by column, then line (a stable sort).
        pos_cols.sort_by(|a, b| a.2.cmp(&b.2).then(a.0.cmp(&b.0)));

        let p = &self.p;
        for &(pl, pi, _) in &pos_cols {
            let pc = Pos::new(pl, pi);
            assert_msg(
                at(spec, pc).pre_space == 0.0,
                "preSpace already computed when it shouldn't have been",
            );
            let (pl, pi) = (pl as usize, pi as usize);
            if !spec[pl][pi].below_align.is_nil() {
                let tok_indent = total_indent(spec, pc);
                let mut max_indent = tok_indent;
                let mut al = spec[pl][pi].below_align;
                while !al.is_nil() {
                    let f = total_indent(spec, al);
                    if f > max_indent {
                        max_indent = f;
                    }
                    al = at(spec, al).below_align;
                }
                spec[pl][pi].pre_space = max_indent - tok_indent;

                let mut extra: i32 = i32::MAX;
                if pi > 1 || (pi == 1 && spec[pl][0].ttype != token::COMMENT) {
                    let l = &spec[pl][pi - 1];
                    extra = spec[pl][pi].column - (l.column + l.get_width());
                }
                let mut al = spec[pl][pi].below_align;
                while !al.is_nil() {
                    if al.item > 1
                        || (al.item == 1 && spec[al.line as usize][0].ttype != token::COMMENT)
                    {
                        let l = &spec[al.line as usize][al.item as usize - 1];
                        let sp = at(spec, al).column - (l.column + l.get_width());
                        if sp < extra {
                            extra = sp;
                        }
                    }
                    al = at(spec, al).below_align;
                }
                if extra == i32::MAX {
                    extra = 0;
                }
                extra -= 1;
                if extra > 0 {
                    spec[pl][pi].pre_space += p.latex_left_space(extra);
                }
            }
            if spec[pl][pi].above_align.is_nil() {
                let saved = spec[pl][pi].pre_space;
                let col = spec[pl][pi].column;
                if pi == 0 {
                    spec[pl][pi].pre_space = p.latex_left_space(col);
                } else if pi == 1 && spec[pl][0].ttype == token::COMMENT {
                    spec[pl][pi].pre_space = p.latex_left_space(col) - spec[pl][0].pre_space;
                } else {
                    let l = &spec[pl][pi - 1];
                    let extra = col - (l.column + l.get_width()) - 1;
                    if extra > 0 {
                        spec[pl][pi].pre_space = p.latex_left_space(extra);
                    }
                }
                if spec[pl][pi].pre_space < saved {
                    spec[pl][pi].pre_space = saved;
                }
            } else {
                let saved = spec[pl][pi].pre_space;
                spec[pl][pi].pre_space = 0.0;
                let above = spec[pl][pi].above_align;
                let v = total_indent(spec, above) - total_indent(spec, pc)
                    + p.latex_left_space(spec[pl][pi].column - at(spec, above).column);
                spec[pl][pi].pre_space = v;
                if spec[pl][pi].pre_space < saved {
                    spec[pl][pi].pre_space = saved;
                }
                if spec[pl][pi].pre_space < 0.0 {
                    spec[pl][pi].pre_space = 0.0;
                }
            }
        }
    }

    /// `LaTeXOutput.WriteLaTeXFile`.
    pub fn write_latex_file(&mut self, spec: &Spec) {
        let f = self.p.latex_output_file.clone();
        let mut w = self.start_latex_output(&f);
        self.inner_write_latex_file(spec, &mut w, true);
        w.put_line("\\end{document}");
        w.close();
    }

    /// `LaTeXOutput.WriteTLATeXEnvironment`.
    pub fn write_tlatex_environment(&mut self, spec: &Spec, w: &mut OutputFileWriter) {
        w.put_line("\\begin{tlatex}");
        self.inner_write_latex_file(spec, w, false);
        w.put_line("\\end{tlatex}");
    }

    fn inner_write_latex_file(&mut self, spec: &Spec, w: &mut OutputFileWriter, tla_mode: bool) {
        let mut line = 0usize;
        while line < spec.len() && spec[line].is_empty() {
            line += 1;
        }
        let mut item = 0usize;
        if line < spec.len() && spec[line][item].ttype == token::PROLOG {
            let mut comment_vec: Vec<String> = Vec::new();
            let mut end_prolog = false;
            while !end_prolog && line < spec.len() {
                if spec[line].is_empty() {
                    comment_vec.push(String::new());
                    line += 1;
                } else if spec[line][0].ttype != token::PROLOG {
                    end_prolog = true;
                } else {
                    comment_vec.push(spec[line][0].string.clone());
                    if spec[line].len() > 1 {
                        item = 1;
                        end_prolog = true;
                    } else {
                        line += 1;
                    }
                }
            }
            if self.p.print_prolog {
                self.write_comment(w, &comment_vec, fc::PAR, 0.0, tla_mode);
            }
        }
        if self.p.comment_shading {
            w.put_line("\\setboolean{shading}{true}");
        }
        let mut in_begin_module = false;
        let mut done = false;
        let mut in_sub = false;
        let has_pcal = self.ts.has_pcal;
        let (pcal_start_line, pcal_end_line): (i64, i64) = if has_pcal {
            (
                self.ts.pcal_start().line as i64,
                self.ts.pcal_end().line as i64,
            )
        } else {
            (i32::MAX as i64, i32::MAX as i64 - 1)
        };
        let mut pcal_line = false;
        while line < spec.len() {
            if tla_mode && has_pcal {
                let l = line as i64;
                let next = pcal_start_line <= l && l <= pcal_end_line;
                if next && !pcal_line {
                    w.put_line("\\pcalsymbolstrue");
                    if self.p.comment_shading && !self.p.no_pluscal_shading {
                        w.put_line("\\pcalshadingtrue");
                    }
                    if self.ts.is_c_syntax {
                        w.put_line("\\csyntaxtrue");
                    } else {
                        w.put_line("\\csyntaxfalse");
                    }
                }
                if pcal_line && !next {
                    w.put_line("\\pcalshadingfalse \\pcalsymbolsfalse");
                }
                pcal_line = next;
            }
            if spec[line].is_empty() {
                let mut blank = 0;
                while line < spec.len() && spec[line].is_empty() {
                    blank += 1;
                    line += 1;
                }
                w.put_line(&format!(
                    "\\@pvspace{{{}pt}}%",
                    float_to_string(self.p.latex_vspace(blank), 2)
                ));
                continue;
            }
            // `outLine` is null after an EPILOG token (Java prints "null").
            let mut out: Option<String> = Some(String::new());
            let mut open_line = false;
            let mut issue_vspace = false;
            let first = &spec[line][0];
            if first.ttype == token::COMMENT
                && (first.subtype() == token::MULTI || first.subtype() == token::NULL)
            {
                issue_vspace = true;
                let mut i = line;
                let mut end_search = false;
                while issue_vspace && !end_search && i < spec.len() {
                    let ba = spec[i][0].below_align;
                    let batok = if ba.is_nil() {
                        None
                    } else {
                        Some(at(spec, ba))
                    };
                    match batok {
                        Some(b)
                            if b.ttype == token::COMMENT
                                && (b.subtype() == token::MULTI || b.subtype() == token::NULL) =>
                        {
                            if ba.item != 0 {
                                issue_vspace = false;
                                end_search = true;
                            } else {
                                i += 1;
                            }
                        }
                        _ => end_search = true,
                    }
                }
                if issue_vspace {
                    let count = line as i64 - spec[line][0].above_align.line as i64;
                    w.put_line(&format!(
                        "{}{{{}}}%",
                        params::LATEX_END_MULTI_LINE_VSPACE,
                        count
                    ));
                    line = i;
                    out = Some(String::new());
                    open_line = false;
                }
            }
            if !issue_vspace {
                let mut o = format!("{}{{", params::LATEX_START_LINE);
                open_line = true;
                if self.p.print_line_numbers {
                    o.push_str(&format!(
                        "\\makebox[0pt][r]{{\\scriptsize {}\\hspace{{1em}}}}",
                        line + 1
                    ));
                }
                out = Some(o);
                while !done && item < spec[line].len() {
                    assert_msg(
                        open_line,
                        "LaTeXOutput.WriteLaTeXFile: prematurely closed line",
                    );
                    let tok = spec[line][item].clone();
                    let pos = Pos::new(line as i32, item as i32);
                    let o = out.get_or_insert_with(|| "null".to_string());
                    if in_sub && !tok.subscript {
                        in_sub = false;
                        o.push('}');
                    }
                    if tok.pre_space >= string_to_float("0.01") {
                        o.push_str(&format!(
                            "{}{{{}}}",
                            params::LATEX_SPACE_COMMAND,
                            float_to_string(tok.pre_space, 2)
                        ));
                    }
                    match tok.ttype {
                        token::BUILTIN => {
                            let s = sym(&tok.string);
                            let st = s.symbol_type;
                            if !in_sub
                                && (st == symbols::SUBSCRIPTED || tok.string == "^")
                                && item + 1 < spec[line].len()
                                && spec[line][item + 1].subscript
                            {
                                in_sub = true;
                                if st == symbols::SUBSCRIPTED {
                                    o.push_str(&format!(" {}_{{", s.tex_string));
                                } else {
                                    o.push_str(" ^{");
                                }
                            } else {
                                o.push(' ');
                                o.push_str(&s.tex_string);
                            }
                        }
                        token::NUMBER => {
                            o.push(' ');
                            o.push_str(&texify(&tok.string));
                        }
                        token::IDENT => {
                            o.push(' ');
                            o.push_str(&texify_ident(&tok.string));
                        }
                        token::PCAL_LABEL => {
                            o.push(' ');
                            o.push_str(&texify_pcal_label(&tok.string));
                        }
                        token::STRING => {
                            o.push_str(&format!("{}{{{}}}", params::LATEX_STRING_COMMAND, fix_string(&tok.string)));
                        }
                        token::PF_STEP => {
                            o.push_str(&pf_step_string(&tok.string));
                            if tok.needs_space() {
                                o.push_str("\\ ");
                            }
                        }
                        token::COMMENT => match tok.subtype() {
                            token::ONE_LINE => {
                                let s = o.clone() + "}%";
                                break_string_out(w, &s);
                                let vec = vec![tok.string.clone()];
                                if item == 0 && spec[line].len() > 1 {
                                    self.write_comment(w, &vec, fc::ZERO_WIDTH, 0.0, tla_mode);
                                } else {
                                    self.write_comment(w, &vec, fc::ONE_LINE, 0.0, tla_mode);
                                }
                                out = Some(format!("{}{{", params::LATEX_CONTINUE_LINE));
                            }
                            token::BEGIN_MULTI => {
                                let comment_width = self.p.latex_textwidth as f32 - total_indent(spec, pos);
                                let mut mline: Vec<String> = Vec::new();
                                let mut next_pos = tok.below_align;
                                let mut more = true;
                                let mut ntok: Option<&token::Token> = None;
                                let mut last_line = pos.line;
                                while more && !next_pos.is_nil() {
                                    let nt = at(spec, next_pos);
                                    ntok = Some(nt);
                                    if nt.ttype == token::COMMENT && nt.subtype() == token::MULTI {
                                        mline.push(nt.string.clone());
                                        last_line = next_pos.line;
                                        next_pos = nt.below_align;
                                    } else {
                                        more = false;
                                    }
                                }
                                if !next_pos.is_nil() {
                                    let nt = ntok.unwrap_or_else(|| crate::error::npe());
                                    if nt.ttype == token::COMMENT && nt.subtype() == token::NULL {
                                        last_line = next_pos.line;
                                    }
                                }
                                let mut par_multi = true;
                                let mut cpos = pos;
                                while par_multi && cpos.line < last_line {
                                    par_multi = cpos.item == 0;
                                    cpos = at(spec, cpos).below_align;
                                }
                                par_multi = par_multi && cpos.item == 0;
                                if par_multi {
                                    out = Some(String::new());
                                    open_line = false;
                                    let ti = total_indent(spec, pos);
                                    self.write_comment(w, &mline, fc::PAR, ti, tla_mode);
                                    line = last_line as usize;
                                } else {
                                    let s = o.clone() + "}%";
                                    break_string_out(w, &s);
                                    out = Some(String::new());
                                    open_line = false;
                                    self.write_comment(w, &mline, fc::RIGHT_MULTI, comment_width, tla_mode);
                                }
                            }
                            token::NULL | token::MULTI => {}
                            token::PAR => {
                                out = Some(String::new());
                                open_line = false;
                                let mut lv: Vec<String> = Vec::new();
                                let mut spaces = String::from("  ");
                                for _ in 0..tok.column {
                                    spaces.push(' ');
                                }
                                lv.push(spaces + &tok.string);
                                while line + 1 < spec.len()
                                    && (spec[line + 1].is_empty()
                                        || (spec[line + 1][0].ttype == token::COMMENT
                                            && spec[line + 1][0].subtype() == token::PAR))
                                {
                                    if spec[line + 1].is_empty() {
                                        lv.push(String::new());
                                    } else {
                                        lv.push(spec[line + 1][0].string.clone());
                                    }
                                    line += 1;
                                }
                                self.write_comment(w, &lv, fc::PAR, -2.0, tla_mode);
                            }
                            _ => report_bug(&format!(
                                "Bad comment token subtype at position ({}, {})\n    in LaTeXOutput.WriteAlignmentFile",
                                line, item
                            )),
                        },
                        token::DASHES => {
                            if in_begin_module {
                                o.push_str(&format!("}}{}{{", params::LATEX_RIGHT_DASH));
                                in_begin_module = false;
                            } else if item + 1 < spec[line].len() && spec[line][item + 1].string == "MODULE" {
                                o.push_str(&format!("}}{}{{", params::LATEX_LEFT_DASH));
                                in_begin_module = true;
                            } else {
                                o.push_str(&format!("}}{}{{", params::LATEX_DASH));
                            }
                        }
                        token::END_MODULE => {
                            o.push_str(&format!("}}{}{{", params::LATEX_END_MODULE));
                        }
                        token::EPILOG => {
                            if item != 0 {
                                let s = o.clone() + "}%";
                                break_string_out(w, &s);
                                line += 1;
                            }
                            out = None;
                            open_line = false;
                            if self.p.print_epilog {
                                w.put_line("\\setboolean{shading}{false}");
                                let mut lv: Vec<String> = Vec::new();
                                while line < spec.len() {
                                    if spec[line].is_empty() {
                                        lv.push(String::new());
                                    } else {
                                        lv.push(spec[line][0].string.clone());
                                    }
                                    line += 1;
                                }
                                self.write_comment(w, &lv, fc::PAR, 0.0, tla_mode);
                            }
                            done = true;
                        }
                        _ => report_bug(&format!(
                            "Bad token type at position ({}, {})\n    in LaTeXOutput.WriteLaTeXFile",
                            line, item
                        )),
                    }
                    item += 1;
                }
            }
            if in_sub {
                assert_msg(
                    out.is_some(),
                    "Unclosed sub/superscript command at end of line",
                );
                out.get_or_insert_with(|| "null".into()).push('}');
                in_sub = false;
            }
            if open_line {
                let s = out.clone().unwrap_or_else(|| "null".into()) + "}%";
                break_string_out(w, &s);
            }
            item = 0;
            line += 1;
        }
    }

    /// `LaTeXOutput.prependMetaDirToFileName` (which also prints
    /// `looking for file: ...`).
    pub fn prepend_meta_dir(&self, file_name: &str) -> String {
        let mut out = file_name.to_string();
        if !self.p.meta_dir.is_empty() {
            out = format!("{}{}{}", self.p.meta_dir, std::path::MAIN_SEPARATOR, out);
        }
        println(&format!("looking for file: {}", out));
        out
    }
}

/// Java's `substring(start, after)` where `after` may be -1.
fn java_end(after: i32) -> usize {
    if after < 0 {
        crate::error::throw_java(format!(
            "java.lang.StringIndexOutOfBoundsException: begin 0, end {}, length 0",
            after
        ));
    }
    after as usize
}

fn java_index(spec: &mut Spec, line: i32) -> &mut Vec<token::Token> {
    let len = spec.len();
    if line < 0 || line as usize >= len {
        crate::error::throw_java(format!(
            "java.lang.ArrayIndexOutOfBoundsException: Index {} out of bounds for length {}",
            line, len
        ));
    }
    &mut spec[line as usize]
}

fn total_indent(spec: &Spec, pos: Pos) -> f32 {
    let mut val: f32 = 0.0;
    for item in 0..=pos.item as usize {
        val += spec[pos.line as usize][item].pre_space;
    }
    val + at(spec, pos).dist_from_margin
}

fn fix_string(input: &str) -> String {
    let mut r = String::new();
    for ch in texify(input).chars() {
        match ch {
            ' ' => r.push_str("\\ "),
            '-' => r.push_str("{-}"),
            _ => r.push(ch),
        }
    }
    r
}

/// `LaTeXOutput.PfStepString`.
pub fn pf_step_string(s: &str) -> String {
    let lap = crate::jstr::jindex_of(s, ">");
    if lap < 1 {
        crate::error::throw_java(format!(
            "java.lang.StringIndexOutOfBoundsException: begin 1, end {}, length {}",
            lap,
            jlen(s)
        ));
    }
    format!(
        "{}{{{}}}{{{}}}",
        params::LATEX_PF_STEP_NUM_COMMAND,
        jsub(s, 1, lap as usize),
        jsub_from(s, lap as usize + 1)
    )
}

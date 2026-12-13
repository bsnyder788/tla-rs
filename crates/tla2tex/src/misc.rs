//! Port of `tla2tex.Misc` and `tla2tex.OutputFileWriter`.

use std::io::Write;

use crate::debug::{assert_msg, report_error};
use crate::jstr::*;
use crate::params::MAX_OUTPUT_LINE_LENGTH;

/// `Misc.stringToFloat`.
pub fn string_to_float(s: &str) -> f32 {
    let point_pos = jindex_of(s, ".");
    if point_pos == -1 {
        assert_msg(jlen(s) > 0, "stringToFloat called with empty string");
        if jlen(s) > 18 {
            let substr = jsub(s, 0, 18);
            let mut multiplier: f32 = 1.0;
            let mut exponent: f32 = (jlen(s) - 18) as f32;
            while exponent > 0.0 {
                multiplier *= 10.0;
                exponent -= 1.0;
            }
            return parse_long(&substr) as f32 * multiplier;
        }
        return parse_long(s) as f32;
    }
    let pp = point_pos as usize;
    let mut smp = jsub(s, 0, pp) + &jsub_from(s, pp + 1);
    assert_msg(jlen(&smp) > 0, "stringToFloat called with the string \".\"");
    if jlen(&smp) > 18 {
        smp = jsub(&smp, 0, 18);
    }
    let mut divisor: i64 = 1;
    let mut exponent: i64 = jlen(&smp) as i64 - point_pos as i64;
    while exponent > 0 {
        divisor = divisor.wrapping_mul(10);
        exponent -= 1;
    }
    parse_long(&smp) as f32 / divisor as f32
}

/// `Misc.floatToString`.
pub fn float_to_string(f: f32, d: i32) -> String {
    let mut fstr = jfloat(f);
    let e_pos = fstr.find('E');
    let mut ten_to_minus_d: f32 = 1.0;
    let mut i = d;
    while i > 0 {
        ten_to_minus_d /= 10.0;
        i -= 1;
    }
    if f <= ten_to_minus_d {
        return "0".into();
    }
    if let Some(ep) = e_pos {
        let shift: i32 = fstr[ep + 1..].parse().unwrap();
        fstr.truncate(ep);
        let pt = fstr.find('.').unwrap();
        fstr = format!("{}{}", &fstr[..pt], &fstr[pt + 1..]);
        let mut pt = pt as i32 + shift;
        while pt < 0 {
            fstr = format!("0{}", fstr);
            pt += 1;
        }
        while pt as usize > fstr.len() {
            fstr.push('0');
        }
        if pt as usize != fstr.len() {
            fstr = format!("{}.{}", &fstr[..pt as usize], &fstr[pt as usize..]);
        }
    }
    let Some(pt) = fstr.find('.') else {
        return fstr;
    };
    while fstr.len() - pt > (d + 1) as usize {
        fstr.pop();
    }
    fstr
}

/// `tla2tex.OutputFileWriter`: every line is written (and flushed)
/// immediately, like Java's `FileWriter` + `flush()`.
pub struct OutputFileWriter {
    file: Option<std::fs::File>,
    name: String,
}

impl OutputFileWriter {
    pub fn new(file_name: &str) -> OutputFileWriter {
        match std::fs::File::create(file_name) {
            Ok(f) => OutputFileWriter {
                file: Some(f),
                name: file_name.to_string(),
            },
            Err(_) => report_error(&format!(
                "TLATeX cannot open output file {}.\n    Perhaps the file is write-protected",
                file_name
            )),
        }
    }

    pub fn put_line(&mut self, out: &str) {
        let ok = match &mut self.file {
            Some(f) => f
                .write_all(crate::jstr::encode_out(out).as_bytes())
                .and_then(|_| f.write_all(b"\n")),
            None => Err(std::io::Error::other("closed")),
        };
        if ok.is_err() {
            report_error(&format!(
                "Error trying to write to output file {}.\n    Perhaps there is a file-system problem.",
                self.name
            ));
        }
    }

    pub fn close(&mut self) {
        self.file = None;
    }
}

/// `Misc.WriteIfNonNull`.
pub fn write_if_non_null(writer: &mut OutputFileWriter, s: &str) {
    if !s.is_empty() {
        break_string_out(writer, s);
    }
}

/// `Misc.BreakStringOut`.
pub fn break_string_out(output: &mut OutputFileWriter, s: &str) {
    let mut rest = s.to_string();
    let mut done = false;
    let mut cut = false;
    while !done && jlen(&rest) > MAX_OUTPUT_LINE_LENGTH {
        let mut last_space =
            jlast_index_of_char_from(&rest, ' ', (MAX_OUTPUT_LINE_LENGTH - 1) as i32);
        if last_space == -1 {
            last_space = jindex_of(&rest, " ");
        }
        if last_space <= (MAX_OUTPUT_LINE_LENGTH / 4) as i32 {
            done = true;
        } else {
            cut = true;
            let ls = last_space as usize;
            let output_line = eliminate_leading_blanks(&jsub(&rest, 0, ls));
            rest = jsub_from(&rest, ls);
            if !output_line.is_empty() {
                output.put_line(&format!(" {}", output_line));
            }
        }
    }
    if cut {
        rest = eliminate_leading_blanks(&rest);
        if !rest.is_empty() {
            output.put_line(&format!(" {}", rest));
        }
    } else {
        output.put_line(&rest);
    }
}

/// `Misc.EliminateLeadingBlanks`.
pub fn eliminate_leading_blanks(s: &str) -> String {
    s.trim_start_matches(' ').to_string()
}

/// `Misc.TeXify`.
pub fn texify(s: &str) -> String {
    let mut r = String::with_capacity(s.len() + 8);
    for c in s.chars() {
        match c {
            '_' => r.push_str("\\_"),
            '{' => r.push_str("\\{"),
            '}' => r.push_str("\\}"),
            '\\' => r.push_str("\\ensuremath{\\backslash}"),
            '&' => r.push_str("\\&"),
            '%' => r.push_str("\\%"),
            '$' => r.push_str("\\$"),
            '#' => r.push_str("\\#"),
            '~' => r.push_str("\\ensuremath{\\sim}"),
            '^' => r.push_str("\\ensuremath{\\ct}"),
            '<' => r.push_str("\\ensuremath{<}"),
            '>' => r.push_str("\\ensuremath{>}"),
            '|' => r.push_str("\\ensuremath{|}"),
            _ => r.push(c),
        }
    }
    r
}

/// `Misc.TeXifyIdent`.
pub fn texify_ident(s: &str) -> String {
    let mut out = s.to_string();
    let mut next_us = jindex_of(s, "_");
    while next_us != -1 {
        let n = next_us as usize;
        if n == 0 {
            out = format!("\\{}", out);
        } else {
            out = format!("{}\\_{}", jsub(&out, 0, n), jsub_from(&out, n + 1));
        }
        next_us = jindex_of_from(&out, "_", next_us + 2);
    }
    out
}

/// `Misc.TeXifyPcalLabel`.
pub fn texify_pcal_label(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let at = |i: usize| -> char {
        match chars.get(i) {
            Some(c) => *c,
            None => crate::error::throw_java(format!(
                "java.lang.StringIndexOutOfBoundsException: Index {} out of bounds for length {}",
                i,
                chars.len()
            )),
        }
    };
    let mut out = String::new();
    let mut next = 0usize;
    // Java: (next < len && IsLetter(c)) || IsDigit(c)  -- sic
    while (next < chars.len() && is_letter(at(next))) || is_digit(at(next)) {
        let c = at(next);
        next += 1;
        if c == '_' {
            out.push('\\');
        }
        out.push(c);
    }
    let mut spaces = 0;
    while next < chars.len() && is_space(chars[next]) {
        spaces += 1;
        next += 1;
    }
    if spaces == 0 {
        out.push_str("\\@s{.5}");
    } else {
        out.push_str("\\@s{2.5}");
    }
    out.push_str("\\textrm{");
    while next < chars.len() {
        let c = chars[next];
        next += 1;
        if !is_space(c) {
            out.push(c);
        }
    }
    out.push_str(if spaces == 0 { "}\\@s{3}" } else { "}\\@s{4}" });
    out
}

const MAXLEN: usize = 48;

/// `Misc.BreakLine` (used only for debugging output).
pub fn break_line(s: &str) -> String {
    let mut line_len = 0;
    let mut new = String::new();
    for ch in s.chars() {
        if ch == '\t' {
            if line_len > MAXLEN {
                new.push_str("\n       ");
                line_len = 7;
            }
        } else {
            new.push(ch);
            line_len += 1;
        }
    }
    new
}

pub fn is_letter(c: char) -> bool {
    c.is_ascii_lowercase() || c.is_ascii_uppercase() || c == '_'
}

pub fn has_letter(s: &str) -> bool {
    s.chars().any(is_letter)
}

pub fn is_digit(c: char) -> bool {
    c.is_ascii_digit()
}

pub fn is_space(c: char) -> bool {
    c == ' ' || c == '\u{c}' || c == '\r'
}

/// `Misc.IsLowerCase`: every char in `a`..`z` (true for "").
pub fn is_lower_case(s: &str) -> bool {
    s.chars().all(|c| c.is_ascii_lowercase())
}

/// `Misc.IsUpperCase`.
pub fn is_upper_case(s: &str) -> bool {
    s.chars().all(|c| c.is_ascii_uppercase())
}

/// `Misc.IsCapitalized`.
pub fn is_capitalized(s: &str) -> bool {
    let mut it = s.chars();
    match it.next() {
        Some(c) => c.is_ascii_uppercase() && is_lower_case(it.as_str()),
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn float_strings() {
        assert_eq!(float_to_string(12.345, 2), "12.34");
        assert_eq!(float_to_string(0.005, 2), "0");
        assert_eq!(float_to_string(-3.0, 2), "0");
        assert_eq!(float_to_string(100.0, 2), "100.0");
        assert_eq!(string_to_float(".85"), 0.85);
        assert_eq!(string_to_float("123.5"), 123.5);
        assert_eq!(string_to_float("7"), 7.0);
    }

    #[test]
    fn idents() {
        assert_eq!(texify_ident("a_b_c"), "a\\_b\\_c");
        assert_eq!(texify_ident("_x"), "\\_x");
        assert_eq!(texify_ident("__x"), "\\_\\_x");
        assert_eq!(texify_pcal_label("lbl:"), "lbl\\@s{.5}\\textrm{:}\\@s{3}");
        assert_eq!(
            texify_pcal_label("l_1 :+"),
            "l\\_1\\@s{2.5}\\textrm{:+}\\@s{4}"
        );
    }
}

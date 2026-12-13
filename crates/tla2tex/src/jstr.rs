//! Java `String` / `float` semantics used throughout TLATeX.
//!
//! The Java code indexes strings by `char` position; these helpers index
//! by Unicode scalar value (identical for every BMP character, which is all
//! TLATeX can meaningfully process).  Out-of-range accesses throw the Java
//! exception Java would throw (see [`crate::error`]).

use crate::error::throw_java;

pub fn jlen(s: &str) -> usize {
    if s.is_ascii() {
        s.len()
    } else {
        s.chars().count()
    }
}

fn byte_idx(s: &str, ci: usize) -> Option<usize> {
    if s.is_ascii() {
        if ci <= s.len() {
            Some(ci)
        } else {
            None
        }
    } else if ci == 0 {
        Some(0)
    } else {
        let mut n = 0;
        for (b, _) in s.char_indices() {
            if n == ci {
                return Some(b);
            }
            n += 1;
        }
        if n == ci {
            Some(s.len())
        } else {
            None
        }
    }
}

/// `s.substring(a, b)`.
pub fn jsub(s: &str, a: usize, b: usize) -> String {
    let len = jlen(s);
    if a > b || b > len {
        throw_java(format!(
            "java.lang.StringIndexOutOfBoundsException: begin {}, end {}, length {}",
            a, b, len
        ));
    }
    let ba = byte_idx(s, a).unwrap();
    let bb = byte_idx(s, b).unwrap();
    s[ba..bb].to_string()
}

/// `s.substring(a)`.
pub fn jsub_from(s: &str, a: usize) -> String {
    let len = jlen(s);
    if a > len {
        throw_java(format!(
            "java.lang.StringIndexOutOfBoundsException: begin {}, end {}, length {}",
            a, len, len
        ));
    }
    jsub(s, a, len)
}

/// `s.charAt(i)`.
pub fn jchar(s: &str, i: usize) -> char {
    let c = if s.is_ascii() {
        s.as_bytes().get(i).map(|b| *b as char)
    } else {
        s.chars().nth(i)
    };
    match c {
        Some(c) => c,
        None => throw_java(format!(
            "java.lang.StringIndexOutOfBoundsException: Index {} out of bounds for length {}",
            i,
            jlen(s)
        )),
    }
}

fn to_char_idx(s: &str, b: usize) -> i32 {
    if s.is_ascii() {
        b as i32
    } else {
        s[..b].chars().count() as i32
    }
}

/// `s.indexOf(pat)`.
pub fn jindex_of(s: &str, pat: &str) -> i32 {
    match s.find(pat) {
        Some(b) => to_char_idx(s, b),
        None => -1,
    }
}

/// `s.indexOf(pat, from)`.
pub fn jindex_of_from(s: &str, pat: &str, from: i32) -> i32 {
    let from = from.max(0) as usize;
    let Some(bf) = byte_idx(s, from) else {
        return -1;
    };
    match s[bf..].find(pat) {
        Some(b) => to_char_idx(s, bf + b),
        None => -1,
    }
}

/// `s.lastIndexOf(pat)`.
pub fn jlast_index_of(s: &str, pat: &str) -> i32 {
    match s.rfind(pat) {
        Some(b) => to_char_idx(s, b),
        None => -1,
    }
}

/// `s.lastIndexOf(ch, from)` for a single character.
pub fn jlast_index_of_char_from(s: &str, ch: char, from: i32) -> i32 {
    if from < 0 {
        return -1;
    }
    let chars: Vec<char> = s.chars().collect();
    let mut i = (from as usize).min(chars.len().saturating_sub(1)) as i32;
    if chars.is_empty() {
        return -1;
    }
    while i >= 0 {
        if chars[i as usize] == ch {
            return i;
        }
        i -= 1;
    }
    -1
}

/// `str.trim().equals("")`, i.e. every char is `<= ' '`.
pub fn is_blank(s: &str) -> bool {
    s.chars().all(|c| c <= ' ')
}

/// Java `Float.toString(f)` (JDK 19+ shortest-decimal algorithm).
pub fn jfloat(f: f32) -> String {
    if f.is_nan() {
        return "NaN".into();
    }
    if f.is_infinite() {
        return if f > 0.0 {
            "Infinity".into()
        } else {
            "-Infinity".into()
        };
    }
    if f == 0.0 {
        return if f.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    let neg = f < 0.0;
    let a = f.abs();
    let e = format!("{:e}", a); // e.g. "1.2345e2", "1e-5"
    let (mant, exp) = e.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let mut out = String::new();
    if neg {
        out.push('-');
    }
    if (1e-3..1e7).contains(&a) {
        if exp >= 0 {
            let ip = (exp + 1) as usize;
            if digits.len() <= ip {
                out.push_str(&digits);
                for _ in digits.len()..ip {
                    out.push('0');
                }
                out.push_str(".0");
            } else {
                out.push_str(&digits[..ip]);
                out.push('.');
                out.push_str(&digits[ip..]);
            }
        } else {
            out.push_str("0.");
            for _ in 0..(-exp - 1) {
                out.push('0');
            }
            out.push_str(&digits);
        }
    } else {
        out.push_str(&digits[..1]);
        out.push('.');
        if digits.len() > 1 {
            out.push_str(&digits[1..]);
        } else {
            out.push('0');
        }
        out.push('E');
        out.push_str(&exp.to_string());
    }
    out
}

/// `Long.parseLong(s)`.
pub fn parse_long(s: &str) -> i64 {
    let ok = {
        let b = s.as_bytes();
        let start = if !b.is_empty() && (b[0] == b'-' || b[0] == b'+') {
            1
        } else {
            0
        };
        b.len() > start && b[start..].iter().all(|c| c.is_ascii_digit())
    };
    match (ok, s.parse::<i64>()) {
        (true, Ok(v)) => v,
        _ => throw_java(format!(
            "java.lang.NumberFormatException: For input string: \"{}\"",
            s
        )),
    }
}

/// `Integer.parseInt(s)`; `None` on `NumberFormatException`.
pub fn parse_int_opt(s: &str) -> Option<i32> {
    let b = s.as_bytes();
    let start = if !b.is_empty() && (b[0] == b'-' || b[0] == b'+') {
        1
    } else {
        0
    };
    if b.len() <= start || !b[start..].iter().all(|c| c.is_ascii_digit()) {
        return None;
    }
    s.parse::<i32>().ok()
}

/// `Integer.parseInt(s)`, throwing like Java.
pub fn parse_int(s: &str) -> i32 {
    match parse_int_opt(s) {
        Some(v) => v,
        None => throw_java(format!(
            "java.lang.NumberFormatException: For input string: \"{}\"",
            s
        )),
    }
}

/// `BufferedReader.readLine` splitting: lines end at `\n`, `\r` or `\r\n`;
/// a trailing terminator does not start an extra line.
pub fn java_lines(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut chars = s.chars().peekable();
    let mut pending = false;
    while let Some(c) = chars.next() {
        pending = true;
        match c {
            '\n' => {
                out.push(std::mem::take(&mut cur));
                pending = false;
            }
            '\r' => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                out.push(std::mem::take(&mut cur));
                pending = false;
            }
            _ => cur.push(c),
        }
    }
    if pending {
        out.push(cur);
    }
    out
}

/// Internally every UTF-16 code unit is one `char`, as in Java: a
/// supplementary character is stored as its two surrogates, each mapped to
/// `SURROGATE_BASE + unit` (plane 16).  Since real supplementary characters
/// never occur internally, the mapping is unambiguous.
const SURROGATE_BASE: u32 = 0x10_0000;

fn is_mapped_surrogate(c: char) -> Option<u16> {
    let v = c as u32;
    if (SURROGATE_BASE + 0xD800..=SURROGATE_BASE + 0xDFFF).contains(&v) {
        Some((v - SURROGATE_BASE) as u16)
    } else {
        None
    }
}

/// Decode file bytes the way `InputStreamReader` (UTF-8 default) does,
/// into the internal one-`char`-per-UTF-16-unit form.
pub fn decode(bytes: &[u8]) -> String {
    let s = String::from_utf8_lossy(bytes);
    if s.chars().all(|c| (c as u32) <= 0xFFFF) {
        return s.into_owned();
    }
    let mut out = String::with_capacity(s.len());
    let mut buf = [0u16; 2];
    for c in s.chars() {
        if (c as u32) <= 0xFFFF {
            out.push(c);
        } else {
            for u in c.encode_utf16(&mut buf) {
                out.push(char::from_u32(SURROGATE_BASE + *u as u32).unwrap());
            }
        }
    }
    out
}

/// Convert the internal form back for output: surrogate pairs are
/// recombined and a lone surrogate becomes `?` (what Java's UTF-8 encoder
/// writes for it).
pub fn encode_out(s: &str) -> std::borrow::Cow<'_, str> {
    if !s.chars().any(|c| is_mapped_surrogate(c).is_some()) {
        return std::borrow::Cow::Borrowed(s);
    }
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < chars.len() {
        match is_mapped_surrogate(chars[i]) {
            Some(hi) if (0xD800..0xDC00).contains(&hi) => {
                let lo = chars.get(i + 1).and_then(|c| is_mapped_surrogate(*c));
                match lo {
                    Some(lo) if (0xDC00..0xE000).contains(&lo) => {
                        let v = 0x10000 + (((hi as u32) - 0xD800) << 10) + ((lo as u32) - 0xDC00);
                        out.push(char::from_u32(v).unwrap_or('?'));
                        i += 2;
                        continue;
                    }
                    _ => out.push('?'),
                }
            }
            Some(_) => out.push('?'),
            None => out.push(chars[i]),
        }
        i += 1;
    }
    std::borrow::Cow::Owned(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floats() {
        assert_eq!(jfloat(0.85), "0.85");
        assert_eq!(jfloat(100.0), "100.0");
        assert_eq!(jfloat(1.0e7), "1.0E7");
        assert_eq!(jfloat(1.5e-5), "1.5E-5");
        assert_eq!(jfloat(0.001), "0.001");
        assert_eq!(jfloat(12.3), "12.3");
        assert_eq!(jfloat(4.1 * 3.0), "12.299999");
    }

    #[test]
    fn lines() {
        assert_eq!(java_lines("a\r\nb\rc\n"), vec!["a", "b", "c"]);
        assert_eq!(java_lines("a\n\nb"), vec!["a", "", "b"]);
        assert!(java_lines("").is_empty());
    }
}

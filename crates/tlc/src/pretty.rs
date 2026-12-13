//! `tlc2.value.Values.ppr` and `tlc2.pprint.{PrettyPrint,Parse,Format,Node}`:
//! TLC's value pretty-printer.
//!
//! The printer re-parses the `toString` form of a value and breaks it over
//! as many lines as needed to fit in `WIDTH` (80) columns. Any parse or
//! format failure (Java exceptions, all swallowed by `PrettyPrint.mypp`)
//! yields the input string unchanged.
//!
//! Like Java, all indices and lengths are in UTF-16 code units and the
//! character classes follow `java.lang.Character` (`isDigit`,
//! `isLetterOrDigit`, `isWhitespace`) for `char` code units.

use crate::value::Value;

/// `Values.WIDTH` (`-Dtlc2.value.Values.width`, default 80).
pub const WIDTH: usize = 80;

/// `Values.ppr(IValue)`.
pub fn ppr(v: &Value) -> String {
    mypp(&v.to_string(), WIDTH)
}

/// `Values.ppr(String)`.
pub fn ppr_str(s: &str) -> String {
    mypp(s, WIDTH)
}

/// `PrettyPrint.mypp`.
pub fn mypp(s: &str, width: usize) -> String {
    let p = Parser {
        s: s.encode_utf16().collect(),
    };
    let tree = match p.parse(0) {
        Ok(t) => t,
        Err(_) => return s.to_string(),
    };
    if (tree.last as i64) < p.s.len() as i64 - 1 {
        return s.to_string();
    }
    match p.format(&tree, width as i64, 0, "") {
        Ok(f) => f,
        Err(_) => s.to_string(),
    }
}

/// The failure of `PrettyPrint.pp`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PpError {
    /// A `ParseException` (message), reported as `EC.TLC_PP_PARSING_VALUE`.
    Parse(String),
    /// A `FormatException` (message), reported as `EC.TLC_PP_FORMATING_VALUE`.
    Format(String),
    /// An uncaught `StringIndexOutOfBoundsException` of `Node.value()`
    /// (`String.substring`): its message.
    Substring(String),
}

/// `PrettyPrint.pp(value, width, padding)` without the reporting: unlike
/// `mypp` the whole string need not be consumed and failures are returned.
pub fn pp(s: &str, width: i64, padding: &str) -> Result<String, PpError> {
    let p = Parser {
        s: s.encode_utf16().collect(),
    };
    let tree = p.parse(0).map_err(|e| p.pp_error(e))?;
    p.format(&tree, width, 0, padding)
        .map_err(|e| p.pp_error(e))
}

/// `PrettyPrint.main`: `tlc tlc2.pprint.PrettyPrint value width [padding]`
/// prints `width` stars, the value formatted by `pp`, and the stars again.
pub fn main_with_args(args: &[String]) -> i32 {
    let java_exc = |m: String| {
        eprintln!("Exception in thread \"main\" {}", m);
        eprintln!("\tat tlc2.pprint.PrettyPrint.main(PrettyPrint.java:57)");
        1
    };
    let Some(value) = args.first() else {
        return java_exc(
            "java.lang.ArrayIndexOutOfBoundsException: Index 0 out of bounds for length 0".into(),
        );
    };
    let Some(w) = args.get(1) else {
        return java_exc(
            "java.lang.ArrayIndexOutOfBoundsException: Index 1 out of bounds for length 1".into(),
        );
    };
    let Some(width) = java_parse_int(w) else {
        return java_exc(format!(
            "java.lang.NumberFormatException: For input string: \"{}\"",
            w
        ));
    };
    let padding = args.get(2).map(String::as_str).unwrap_or("");
    let stars = "*".repeat(width.max(0) as usize);
    crate::mp::println(&stars);
    let out = match pp(value, width as i64, padding) {
        Ok(f) => f,
        Err(PpError::Parse(m)) => {
            crate::mp::print_tlc_bug(crate::ec::TLC_PP_PARSING_VALUE, &[value.clone(), m]);
            value.clone()
        }
        Err(PpError::Format(m)) => {
            crate::mp::print_tlc_bug(crate::ec::TLC_PP_FORMATING_VALUE, &[value.clone(), m]);
            value.clone()
        }
        Err(PpError::Substring(m)) => {
            return java_exc(format!("java.lang.StringIndexOutOfBoundsException: {}", m));
        }
    };
    crate::mp::println(&out);
    crate::mp::println(&stars);
    0
}

/// `Integer.parseInt(s)` (decimal, optional sign, ASCII digits).
fn java_parse_int(s: &str) -> Option<i32> {
    let digits = s.strip_prefix(['-', '+']).unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse::<i32>().ok()
}

// ---------------------------------------------------------------------------
// Node
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Constant,
    Set,
    Sequence,
    Record,
    RecordPair,
    Function,
    FunctionPair,
    Subset,
}

struct Node {
    kind: Kind,
    first: usize,
    last: usize,
    children: Vec<Node>,
}

impl Node {
    fn new(first: usize, last: usize, kind: Kind) -> Node {
        Node {
            kind,
            first,
            last,
            children: Vec::new(),
        }
    }
    fn length(&self) -> i64 {
        self.last as i64 - self.first as i64 + 1
    }
}

// ---------------------------------------------------------------------------
// java.lang.Character predicates on UTF-16 code units
// ---------------------------------------------------------------------------

fn as_char(c: u16) -> Option<char> {
    char::from_u32(c as u32)
}

/// `Character.isDigit(char)` (general category Nd).
fn is_digit(c: u16) -> bool {
    if c < 0x80 {
        return (c as u8).is_ascii_digit();
    }
    // Approximation: Rust has no Nd-only predicate in std.
    as_char(c).is_some_and(|c| c.is_numeric())
}

/// `Character.isLetterOrDigit(char)`.
fn is_letter_or_digit(c: u16) -> bool {
    if c < 0x80 {
        return (c as u8).is_ascii_alphanumeric();
    }
    as_char(c).is_some_and(|c| c.is_alphanumeric())
}

/// `Character.isWhitespace(char)`.
fn is_whitespace(c: u16) -> bool {
    matches!(
        c,
        0x09..=0x0D
            | 0x1C..=0x20
            | 0x1680
            | 0x2000..=0x2006
            | 0x2008..=0x200A
            | 0x2028
            | 0x2029
            | 0x205F
            | 0x3000
    )
}

// ---------------------------------------------------------------------------
// Parse
// ---------------------------------------------------------------------------

/// A parse/format failure. `Oob` is a `StringIndexOutOfBoundsException` of
/// `String.charAt` not yet turned into the `ParseException` of the method
/// that made the access (`at`, `len`); the messages are only built on
/// failure.
#[derive(Debug)]
enum PErr {
    Oob(usize, usize),
    Parse(String),
    Format(String),
    Substring(String),
}

type PResult<T> = Result<T, PErr>;

const SET_OPEN: u16 = b'{' as u16;
const SET_CLOSE: u16 = b'}' as u16;
const SEQ_OPEN: u16 = b'<' as u16;
const SEQ_CLOSE: u16 = b'>' as u16;
const REC_OPEN: u16 = b'[' as u16;
const REC_CLOSE: u16 = b']' as u16;
const FUN_OPEN: u16 = b'(' as u16;
const FUN_CLOSE: u16 = b')' as u16;
const COMMA: u16 = b',' as u16;
const QUOTE: u16 = b'"' as u16;
const MINUS: u16 = b'-' as u16;

struct Parser {
    s: Vec<u16>,
}

impl Parser {
    /// `String.charAt`; out of bounds is a `StringIndexOutOfBoundsException`.
    fn at(&self, i: usize) -> PResult<u16> {
        self.s.get(i).copied().ok_or(PErr::Oob(i, self.s.len()))
    }

    fn string(&self) -> String {
        String::from_utf16_lossy(&self.s)
    }

    /// The `catch (StringIndexOutOfBoundsException e)` of a `Parse` method:
    /// "...ran off the end of the string while parsing a `what` starting at
    /// index `index` in the value `string`\n`e.getMessage()`".
    #[cold]
    fn ran_off(&self, e: PErr, what: &str, index: usize) -> PErr {
        match e {
            PErr::Oob(i, len) => PErr::Parse(format!(
                "TLC Bug: while formating output, the formatter ran off the end of the string \
                 while parsing {} starting at index {} in the value {}\nIndex {} out of bounds \
                 for length {}",
                what,
                index,
                self.string(),
                i,
                len
            )),
            e => e,
        }
    }

    #[cold]
    fn pp_error(&self, e: PErr) -> PpError {
        match e {
            PErr::Parse(m) => PpError::Parse(m),
            PErr::Format(m) => PpError::Format(m),
            PErr::Substring(m) => PpError::Substring(m),
            // Not reached: every charAt failure is caught by its method.
            PErr::Oob(i, len) => {
                PpError::Substring(format!("Index {} out of bounds for length {}", i, len))
            }
        }
    }

    /// `String.regionMatches(i, tok, 0, tok.length())`.
    fn region_matches(&self, i: usize, tok: &str) -> bool {
        let t: Vec<u16> = tok.encode_utf16().collect();
        i.checked_add(t.len()).is_some_and(|e| e <= self.s.len()) && self.s[i..i + t.len()] == t[..]
    }

    /// `Node.value()`: `string.substring(first, last+1)`, which throws (and
    /// so makes `mypp` return its input) when `last` is past the end.
    fn value(&self, n: &Node) -> PResult<String> {
        let u = self.s.get(n.first..=n.last).ok_or_else(|| {
            PErr::Substring(format!(
                "Range [{}, {}) out of bounds for length {}",
                n.first,
                n.last + 1,
                self.s.len()
            ))
        })?;
        Ok(String::from_utf16_lossy(u))
    }

    fn skip_whitespace(&self, index: usize) -> PResult<usize> {
        let mut i = index;
        loop {
            match self.s.get(i) {
                Some(&c) if is_whitespace(c) => i += 1,
                Some(_) => return Ok(i),
                None => return Err(self.skip_ws_error(index, i)),
            }
        }
    }

    #[cold]
    fn skip_ws_error(&self, index: usize, i: usize) -> PErr {
        PErr::Parse(format!(
            "TLC Bug: while formating output, the formatter ran off the end of the string \
             while skipping whitespace starting at index {} in the value {}\nIndex {} out of \
             bounds for length {}",
            index,
            self.string(),
            i,
            self.s.len()
        ))
    }

    fn parse(&self, index: usize) -> PResult<Node> {
        if self.s.is_empty() {
            return Err(PErr::Parse(
                "TLC Bug: while formating output, the formatter was called with an empty \
                 string for a value"
                    .into(),
            ));
        }
        if index > self.s.len() - 1 {
            return Err(PErr::Parse(format!(
                "TLC Bug: while formating output, the formatter was called with a string {} \
                 for a value and an index {} out of bounds",
                self.string(),
                index
            )));
        }
        let index = self.skip_whitespace(index)?;
        let c = self.at(index)?;
        if c == SET_OPEN {
            return self.parse_list(index, Kind::Set, 1, SET_CLOSE, false);
        }
        if c == SEQ_OPEN {
            return self.parse_list(index, Kind::Sequence, 2, SEQ_CLOSE, true);
        }
        if c == REC_OPEN {
            return self.parse_record(index);
        }
        if c == FUN_OPEN {
            return self.parse_function(index);
        }
        if self.region_matches(index, "SUBSET") {
            return self.parse_subset(index);
        }
        self.parse_constant(index)
    }

    /// `parseSet` / `parseSequence`.
    fn parse_list(
        &self,
        index: usize,
        kind: Kind,
        open_len: usize,
        close: u16,
        two_char_close: bool,
    ) -> PResult<Node> {
        let what = if kind == Kind::Set {
            "a set"
        } else {
            "a sequence"
        };
        self.parse_list0(index, kind, open_len, close, two_char_close)
            .map_err(|e| self.ran_off(e, what, index))
    }

    fn parse_list0(
        &self,
        index: usize,
        kind: Kind,
        open_len: usize,
        close: u16,
        two_char_close: bool,
    ) -> PResult<Node> {
        let mut node = Node::new(index, 0, kind);
        let mut last = index + open_len;
        last = self.skip_whitespace(last)?;
        while self.at(last)? != close {
            let elt = self.parse(last)?;
            last = elt.last + 1;
            node.children.push(elt);
            last = self.skip_whitespace(last)?;
            if self.at(last)? == COMMA {
                last += 1;
            }
            last = self.skip_whitespace(last)?;
        }
        if two_char_close {
            last += 1;
        }
        node.last = last;
        Ok(node)
    }

    fn parse_record(&self, index: usize) -> PResult<Node> {
        self.parse_record0(index)
            .map_err(|e| self.ran_off(e, "a record", index))
    }

    fn parse_record0(&self, index: usize) -> PResult<Node> {
        let mut node = Node::new(index, 0, Kind::Record);
        let mut last = self.skip_whitespace(index + 1)?;
        while self.at(last)? != REC_CLOSE {
            let elt = self.parse_pair(last, Kind::RecordPair, "|->")?;
            last = elt.last + 1;
            node.children.push(elt);
            last = self.skip_whitespace(last)?;
            if self.at(last)? == COMMA {
                last += 1;
            }
            last = self.skip_whitespace(last)?;
        }
        node.last = last;
        Ok(node)
    }

    fn parse_function(&self, index: usize) -> PResult<Node> {
        self.parse_function0(index)
            .map_err(|e| self.ran_off(e, "a function", index))
    }

    fn parse_function0(&self, index: usize) -> PResult<Node> {
        let mut node = Node::new(index, 0, Kind::Function);
        let mut last = self.skip_whitespace(index + 1)?;
        while self.at(last)? != FUN_CLOSE {
            let pair = self.parse_pair(last, Kind::FunctionPair, ":>")?;
            last = pair.last + 1;
            node.children.push(pair);
            last = self.skip_whitespace(last)?;
            if self.region_matches(last, "@@") {
                last += 2;
            }
            last = self.skip_whitespace(last)?;
        }
        node.last = last;
        Ok(node)
    }

    /// `parseRecordPair` / `parseFunctionPair`.
    fn parse_pair(&self, index: usize, kind: Kind, div: &str) -> PResult<Node> {
        let mut node = Node::new(index, 0, kind);
        let a = self.parse(index)?;
        let mut last = self.skip_whitespace(a.last + 1)?;
        if !self.region_matches(last, div) {
            return Err(PErr::Parse(if kind == Kind::RecordPair {
                format!(
                    "TLC Bug: while formating output, the formatter couldn't find the token {} \
                     while parsing a record field/value pair starting at index {} in value {}",
                    div,
                    index,
                    self.string()
                )
            } else {
                format!(
                    "TLC Bug: while formating output, the formatter couldn't find token {} \
                     while parsing a function arg/value pair starting at index {} in value {}",
                    div,
                    index,
                    self.string()
                )
            }));
        }
        last = self.skip_whitespace(last + div.len())?;
        let b = self.parse(last)?;
        node.last = b.last;
        node.children.push(a);
        node.children.push(b);
        Ok(node)
    }

    fn parse_subset(&self, index: usize) -> PResult<Node> {
        let mut node = Node::new(index, 0, Kind::Subset);
        let last = self.skip_whitespace(index + 6)?;
        let elt = self.parse(last)?;
        node.last = elt.last;
        node.children.push(elt);
        Ok(node)
    }

    fn parse_constant(&self, index: usize) -> PResult<Node> {
        self.parse_constant0(index)
            .map_err(|e| self.ran_off(e, "a constant", index))
    }

    fn parse_constant0(&self, index: usize) -> PResult<Node> {
        let first = self.skip_whitespace(index)?;
        let mut last = first;
        let len = self.s.len();

        if self.at(first)? == QUOTE {
            // No escape handling, exactly as in Java.
            loop {
                last += 1;
                if self.at(last)? == QUOTE {
                    break;
                }
            }
            return Ok(Node::new(first, last, Kind::Constant));
        }

        if is_digit(self.at(last)?) {
            if let Some(n) = self.parse_interval(index) {
                return Ok(n);
            }
        }

        if self.at(last)? == MINUS {
            last += 1;
            while is_digit(self.at(last)?) {
                last += 1;
                if last == len {
                    break;
                }
            }
            last -= 1;
            return Ok(Node::new(first, last, Kind::Constant));
        }

        if is_letter_or_digit(self.at(last)?) {
            while is_letter_or_digit(self.at(last)?) {
                last += 1;
                if last == len {
                    break;
                }
            }
            last -= 1;
            return Ok(Node::new(first, last, Kind::Constant));
        }

        Err(PErr::Parse(format!(
            "TLC Bug: while formating output, the formatter discovered an illegal character \
             while parsing a constant starting at index {} in the value {}",
            first,
            self.string()
        )))
    }

    fn parse_interval(&self, index: usize) -> Option<Node> {
        let first = index;
        let mut last = first;
        let len = self.s.len();
        if !is_digit(self.at(last).ok()?) {
            return None;
        }
        while last < len && is_digit(self.s[last]) {
            last += 1;
        }
        if !self.region_matches(last, "..") {
            return None;
        }
        last += 2;
        if !is_digit(self.at(last).ok()?) {
            return None;
        }
        while is_digit(self.at(last).ok()?) {
            last += 1;
            if last == len {
                break;
            }
        }
        last -= 1;
        Some(Node::new(first, last, Kind::Constant))
    }

    // -----------------------------------------------------------------------
    // Format
    // -----------------------------------------------------------------------

    fn format(&self, v: &Node, width: i64, trailer: i64, leftpad: &str) -> PResult<String> {
        if v.length() <= width - trailer {
            return self.value(v);
        }
        match v.kind {
            Kind::Constant => self.value(v),
            Kind::Set => self.format_simple(v, width, trailer, leftpad, "{ ", " }", "  ", ","),
            Kind::Sequence => {
                self.format_simple(v, width, trailer, leftpad, "<< ", " >>", "   ", ",")
            }
            Kind::Function => self.format_pairs_value(
                v, width, trailer, leftpad, "( ", " )", "  ", " @@", " :>", "    ",
            ),
            Kind::Record => self.format_pairs_value(
                v, width, trailer, leftpad, "[ ", " ]", "  ", ",", " |->", "    ",
            ),
            Kind::Subset => {
                self.format_simple(v, width, trailer, leftpad, "SUBSET ", " ", " ", ",")
            }
            Kind::RecordPair | Kind::FunctionPair => Err(PErr::Format(format!(
                "TLC Bug: while formating output, the formatter called with an expression of \
                 type {} while formatting {} and this should never happen",
                if v.kind == Kind::RecordPair { 5 } else { 7 },
                self.value(v)?
            ))),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn format_simple(
        &self,
        list: &Node,
        width: i64,
        trailer: i64,
        leftpad: &str,
        open: &str,
        close: &str,
        pad: &str,
        sep: &str,
    ) -> PResult<String> {
        let width = width - open.len().max(pad.len()) as i64;
        let trailer = trailer + close.len() as i64;
        let leftpad = format!("{leftpad}{pad}");
        let mut pp = String::from(open);
        let n = list.children.len();
        for (i, value) in list.children.iter().enumerate() {
            if i + 1 < n {
                pp += &self.format(value, width, sep.len() as i64, &leftpad)?;
                pp += sep;
                pp += "\n";
                pp += &leftpad;
            } else {
                pp += &self.format(value, width, trailer, &leftpad)?;
            }
        }
        pp += close;
        Ok(pp)
    }

    #[allow(clippy::too_many_arguments)]
    fn format_pairs_value(
        &self,
        list: &Node,
        width: i64,
        trailer: i64,
        leftpad: &str,
        open: &str,
        close: &str,
        pad: &str,
        sep: &str,
        div: &str,
        divpad: &str,
    ) -> PResult<String> {
        let width = width - open.len().max(pad.len()) as i64;
        let trailer = trailer + close.len() as i64;
        let leftpad = format!("{leftpad}{pad}");
        let ld = format!("{leftpad}{divpad}");
        let (seplen, divlen, dplen) = (sep.len() as i64, div.len() as i64, divpad.len() as i64);
        let mut pp = String::from(open);
        let n = list.children.len();
        for (i, pair) in list.children.iter().enumerate() {
            let arg = &pair.children[0];
            let val = &pair.children[1];
            if i + 1 < n {
                if arg.length() + divlen + 1 + val.length() + seplen <= width {
                    pp += &format!(
                        "{}{div} {}{sep}\n{leftpad}",
                        self.value(arg)?,
                        self.value(val)?
                    );
                    continue;
                }
                let a = if arg.length() + divlen <= width {
                    self.value(arg)?
                } else {
                    self.format(arg, width, trailer + divlen, &leftpad)?
                };
                let b = self.format(val, width - dplen, seplen, &ld)?;
                pp += &format!("{a}{div}\n{ld}{b}{sep}\n{leftpad}");
                continue;
            }
            if arg.length() + divlen + 1 + val.length() <= width - trailer {
                pp += &format!("{}{div} {}", self.value(arg)?, self.value(val)?);
                continue;
            }
            let a = if arg.length() + divlen <= width {
                self.value(arg)?
            } else {
                self.format(arg, width, trailer + divlen, &leftpad)?
            };
            let b = self.format(val, width - dplen, trailer, &ld)?;
            pp += &format!("{a}{div}\n{ld}{b}");
        }
        pp += close;
        Ok(pp)
    }
}

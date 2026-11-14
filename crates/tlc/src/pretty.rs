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
        Err(()) => return s.to_string(),
    };
    if (tree.last as i64) < p.s.len() as i64 - 1 {
        return s.to_string();
    }
    match p.format(&tree, width as i64, 0, "") {
        Ok(f) => f,
        Err(()) => s.to_string(),
    }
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

type PResult<T> = Result<T, ()>;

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
        self.s.get(i).copied().ok_or(())
    }

    /// `String.regionMatches(i, tok, 0, tok.length())`.
    fn region_matches(&self, i: usize, tok: &str) -> bool {
        let t: Vec<u16> = tok.encode_utf16().collect();
        i.checked_add(t.len()).is_some_and(|e| e <= self.s.len()) && self.s[i..i + t.len()] == t[..]
    }

    /// `Node.value()`: `string.substring(first, last+1)`, which throws (and
    /// so makes `mypp` return its input) when `last` is past the end.
    fn value(&self, n: &Node) -> PResult<String> {
        let u = self.s.get(n.first..=n.last).ok_or(())?;
        Ok(String::from_utf16_lossy(u))
    }

    fn skip_whitespace(&self, mut i: usize) -> PResult<usize> {
        while is_whitespace(self.at(i)?) {
            i += 1;
        }
        Ok(i)
    }

    fn parse(&self, index: usize) -> PResult<Node> {
        if self.s.is_empty() || index > self.s.len() - 1 {
            return Err(());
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
            return Err(());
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

        Err(())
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
            Kind::RecordPair | Kind::FunctionPair => Err(()),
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

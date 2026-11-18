//! Port of `tla2sany.st.Location`: a region of a module (begin and end line
//! and column) with its textual form `line 3, col 1 to line 3, col 4 of
//! module M`, parsing of that form (also as found in TLC's output) and the
//! `includes` / ordering relations.

use crate::intern::{intern, IStr};
use regex::Regex;
use std::cmp::Ordering;
use std::sync::OnceLock;

/// `tla2sany.st.Location`
#[derive(Clone, Copy, Debug)]
pub struct Location {
    /// The module (`UniqueString`); `None` for a location without one.
    pub name: Option<IStr>,
    pub b_line: i32,
    pub b_column: i32,
    pub e_line: i32,
    pub e_column: i32,
}

const UNKNOWN: &str = "--unknown--";
const UNKNOWN_LOCATION: &str = "Unknown location";
const NATURAL: &str = "([0-9]+)";
const MODULE_ID: &str = "([A-Za-z_0-9]+)";

fn patterns() -> &'static [Regex; 4] {
    static P: OnceLock<[Regex; 4]> = OnceLock::new();
    P.get_or_init(|| {
        let (n, m) = (NATURAL, MODULE_ID);
        let mk = |s: String| Regex::new(&s).expect("location pattern");
        [
            // LOCATION_MATCHER
            mk(format!(
                "line {n}, col {n} to line {n}, col {n} of module {m}"
            )),
            // LOCATION_MATCHER2
            mk(format!("In module {m}")),
            // LOCATION_MATCHER3 (locations in states)
            mk(format!(
                "<[A-Za-z_0-9]+ line {n}, col {n} to line {n}, col {n} of module {m}>"
            )),
            // LOCATION_MATCHER4
            mk(format!(
                "Line {n}, column {n} to line {n}, column {n} in {m}"
            )),
        ]
    })
}

/// `Matcher.matches()`: the pattern matches the whole input.
fn matches_whole<'a>(re: &Regex, s: &'a str) -> Option<regex::Captures<'a>> {
    re.captures(s).filter(|c| {
        c.get(0)
            .is_some_and(|m| m.start() == 0 && m.end() == s.len())
    })
}

impl Location {
    /// `new Location(fName, bl, bc, el, ec)`
    pub fn with_module(name: &str, bl: i32, bc: i32, el: i32, ec: i32) -> Location {
        Location {
            name: Some(intern(name)),
            b_line: bl,
            b_column: bc,
            e_line: el,
            e_column: ec,
        }
    }

    /// `new Location(bl, bc, el, ec)` (no module).
    pub fn new(bl: i32, bc: i32, el: i32, ec: i32) -> Location {
        Location {
            name: None,
            b_line: bl,
            b_column: bc,
            e_line: el,
            e_column: ec,
        }
    }

    /// `Location.nullLoc`
    pub fn null_loc() -> Location {
        Location::with_module(UNKNOWN, 0, 0, 0, 0)
    }

    /// `Location.moduleLocation(name)`
    pub fn module_location(name: &str) -> Location {
        Location::with_module(name, 0, 0, 0, 0)
    }

    fn is_null_loc(&self) -> bool {
        *self == Location::null_loc()
    }

    /// `Location.parseLocation`: the location a string in `toString()`'s form
    /// (or one of TLC's) denotes, `nullLoc` if none.
    pub fn parse_location(s: &str) -> Location {
        if s.is_empty() || s == UNKNOWN_LOCATION {
            return Location::null_loc();
        }
        let p = patterns();
        if let Some(c) = matches_whole(&p[1], s) {
            return Location::module_location(&c[1]);
        }
        let full = |c: regex::Captures| -> Location {
            let n = |i: usize| c[i].parse::<i32>().ok();
            match (n(1), n(2), n(3), n(4)) {
                (Some(bl), Some(bc), Some(el), Some(ec)) => {
                    Location::with_module(&c[5], bl, bc, el, ec)
                }
                _ => Location::null_loc(),
            }
        };
        if let Some(c) = matches_whole(&p[0], s) {
            return full(c);
        }
        let t = s.trim();
        if let Some(c) = matches_whole(&p[2], t) {
            return full(c);
        }
        if let Some(c) = matches_whole(&p[3], t) {
            return full(c);
        }
        Location::null_loc()
    }

    /// `Location.getParsedLocations`: every location found in `input`, per
    /// pattern in turn.
    pub fn get_parsed_locations(input: &str) -> Vec<Location> {
        let mut out = vec![];
        for re in patterns() {
            for m in re.find_iter(input) {
                let l = Location::parse_location(m.as_str());
                if !l.is_null_loc() {
                    out.push(l);
                }
            }
        }
        out
    }

    /// `source()`: the module's name.
    pub fn source(&self) -> Option<&'static str> {
        self.name.map(|n| n.as_str())
    }

    /// `includes(other)`: `other` lies within this location (same module).
    pub fn includes(&self, other: &Location) -> bool {
        if self.name != other.name {
            return false;
        }
        if self.b_line > other.b_line {
            return false;
        }
        if self.b_line == other.b_line && self.b_column > other.b_column {
            return false;
        }
        if self.e_line < other.e_line {
            return false;
        }
        if self.e_line == other.e_line && self.e_column < other.e_column {
            return false;
        }
        true
    }
}

impl PartialEq for Location {
    /// `equals`: same lines, columns and module.
    fn eq(&self, o: &Location) -> bool {
        self.b_line == o.b_line
            && self.b_column == o.b_column
            && self.e_line == o.e_line
            && self.e_column == o.e_column
            && self.source() == o.source()
    }
}

impl Eq for Location {}

impl PartialOrd for Location {
    fn partial_cmp(&self, other: &Location) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Location {
    /// `compareTo`: by module (`UniqueString` order), begin line, begin
    /// column, end line, end column.
    fn cmp(&self, o: &Location) -> Ordering {
        if self == o {
            return Ordering::Equal;
        }
        let tok = |l: &Location| l.name.map(|n| n.tok());
        match tok(self).cmp(&tok(o)) {
            Ordering::Equal => {}
            c => return c,
        }
        let c = self
            .b_line
            .cmp(&o.b_line)
            .then(self.b_column.cmp(&o.b_column))
            .then(self.e_line.cmp(&o.e_line));
        if c != Ordering::Equal {
            return c;
        }
        if self.e_column < o.e_column {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }
}

impl std::fmt::Display for Location {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let coords = format!(
            "line {}, col {} to line {}, col {} of module ",
            self.b_line, self.b_column, self.e_line, self.e_column
        );
        match self.source() {
            _ if self.is_null_loc() => f.write_str(UNKNOWN_LOCATION),
            None => write!(f, "{}null", coords),
            Some(n)
                if self.b_column == 0
                    && self.e_column == 0
                    && self.b_line == 0
                    && self.e_line == 0 =>
            {
                write!(f, "In module {}", n)
            }
            Some(n) => write!(f, "{}{}", coords, n),
        }
    }
}

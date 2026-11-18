//! The values Java's tests read from TLC (`TLCStateInfo.state.getVals()`,
//! `AbstractChecker.getAllValue(i)`): the port reads them back from TLC's
//! printed form (a `TLC_STATE_PRINT2` record's state, a register's value).
//! TLC prints values normalized (sets sorted, functions with sorted
//! domains), so structural equality of the parsed values is `IValue.equals`
//! for the values these tests compare (integers, Booleans, strings, tuples,
//! sets, records, functions, model values).

/// A TLC value (Java: `IValue`); `Null` is Java's `null` (an unset register,
/// a variable the state does not have).
#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Null,
    Int(i64),
    Bool(bool),
    Str(String),
    Tuple(Vec<Val>),
    Set(Vec<Val>),
    Record(Vec<(String, Val)>),
    Fcn(Vec<(Val, Val)>),
    Model(String),
    /// A value this parser does not structure (e.g. `SUBSET (1..20)`): its
    /// printed form.
    Other(String),
}

impl Val {
    /// The value printed as `s` (TLC's `Value.toString()` / `Values.ppr`).
    pub fn parse(s: &str) -> Val {
        let toks = match tokenize(s) {
            Some(t) => t,
            None => return Val::Other(s.trim().to_string()),
        };
        let mut p = Parser { t: toks, i: 0 };
        match p.value() {
            Some(v) if p.i == p.t.len() => v,
            _ => Val::Other(s.trim().to_string()),
        }
    }

    /// `((IntValue) v).val` (panics like Java's ClassCastException).
    #[track_caller]
    pub fn int_val(&self) -> i64 {
        match self {
            Val::Int(i) => *i,
            v => panic!("ClassCastException: {:?} is not an IntValue", v),
        }
    }

    /// `((TupleValue) v).elems`
    #[track_caller]
    pub fn elems(&self) -> Vec<Val> {
        match self {
            Val::Tuple(e) => e.clone(),
            v => panic!("ClassCastException: {:?} is not a TupleValue", v),
        }
    }

    /// `v instanceof IntValue`
    pub fn is_int(&self) -> bool {
        matches!(self, Val::Int(_))
    }
}

impl From<&tlc::value::Value> for Val {
    fn from(v: &tlc::value::Value) -> Val {
        Val::parse(&v.to_string())
    }
}

/// `TLCState.getVals()`: the variables of a state and their values.
#[derive(Clone, Debug, PartialEq)]
pub struct StateVals(pub Vec<(String, Val)>);

impl StateVals {
    /// `getVals().get(UniqueString.uniqueStringOf(name))` (`Null` if absent).
    pub fn get(&self, name: &str) -> Val {
        self.0
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone())
            .unwrap_or(Val::Null)
    }
    /// `getVals().size()`
    pub fn size(&self) -> usize {
        self.0.len()
    }
}

/// `((TLCStateInfo) objs[0]).state.getVals()` of a `TLC_STATE_PRINT2`
/// record (Rust: `[ordinal, info, state]`): the state is printed as
/// `/\ x = 1\n/\ y = 2` (or `x = 1` for a single variable).
#[track_caller]
pub fn state_vals(rec: &[String]) -> StateVals {
    let text = rec.get(2).map(|s| s.as_str()).unwrap_or("").trim();
    let mut out = vec![];
    let chunks: Vec<String> = if let Some(rest) = text.strip_prefix("/\\ ") {
        let mut v = vec![];
        let mut cur = String::new();
        for line in rest.split('\n') {
            if let Some(l) = line.strip_prefix("/\\ ") {
                v.push(std::mem::take(&mut cur));
                cur.push_str(l);
            } else {
                if !cur.is_empty() || !v.is_empty() {
                    cur.push('\n');
                }
                cur.push_str(line);
            }
        }
        v.push(cur);
        v
    } else if text.is_empty() {
        vec![]
    } else {
        vec![text.to_string()]
    };
    for c in chunks {
        let (name, val) = c
            .split_once(" = ")
            .unwrap_or_else(|| panic!("not a variable assignment: {:?}", c));
        out.push((name.trim().to_string(), Val::parse(val)));
    }
    StateVals(out)
}

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Sym(&'static str),
    Int(i64),
    Str(String),
    Id(String),
}

const SYMS: &[&str] = &[
    "<<", ">>", "|->", ":>", "@@", "{", "}", "[", "]", "(", ")", ",",
];

fn tokenize(s: &str) -> Option<Vec<Tok>> {
    let c: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut out = vec![];
    'outer: while i < c.len() {
        if c[i].is_whitespace() {
            i += 1;
            continue;
        }
        for sym in SYMS {
            let n = sym.chars().count();
            if i + n <= c.len() && c[i..i + n].iter().collect::<String>() == *sym {
                out.push(Tok::Sym(sym));
                i += n;
                continue 'outer;
            }
        }
        if c[i] == '"' {
            let mut v = String::new();
            i += 1;
            loop {
                let ch = *c.get(i)?;
                i += 1;
                match ch {
                    '"' => break,
                    '\\' => {
                        let e = *c.get(i)?;
                        i += 1;
                        v.push(match e {
                            'n' => '\n',
                            't' => '\t',
                            'r' => '\r',
                            'f' => '\x0c',
                            x => x,
                        });
                    }
                    x => v.push(x),
                }
            }
            out.push(Tok::Str(v));
            continue;
        }
        if c[i].is_ascii_digit()
            || (c[i] == '-' && c.get(i + 1).is_some_and(|d| d.is_ascii_digit()))
        {
            let st = i;
            i += 1;
            while i < c.len() && c[i].is_ascii_digit() {
                i += 1;
            }
            out.push(Tok::Int(c[st..i].iter().collect::<String>().parse().ok()?));
            continue;
        }
        if c[i].is_alphanumeric() || c[i] == '_' {
            let st = i;
            while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_') {
                i += 1;
            }
            out.push(Tok::Id(c[st..i].iter().collect()));
            continue;
        }
        return None;
    }
    Some(out)
}

struct Parser {
    t: Vec<Tok>,
    i: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Tok> {
        self.t.get(self.i)
    }
    fn eat(&mut self, s: &str) -> bool {
        if matches!(self.peek(), Some(Tok::Sym(x)) if *x == s) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn list(&mut self, close: &str) -> Option<Vec<Val>> {
        let mut v = vec![];
        if self.eat(close) {
            return Some(v);
        }
        loop {
            v.push(self.value()?);
            if self.eat(close) {
                return Some(v);
            }
            if !self.eat(",") {
                return None;
            }
        }
    }
    fn value(&mut self) -> Option<Val> {
        let t = self.peek()?.clone();
        self.i += 1;
        match t {
            Tok::Int(n) => Some(Val::Int(n)),
            Tok::Str(s) => Some(Val::Str(s)),
            Tok::Id(id) => Some(match id.as_str() {
                "TRUE" => Val::Bool(true),
                "FALSE" => Val::Bool(false),
                _ => Val::Model(id),
            }),
            Tok::Sym("<<") => Some(Val::Tuple(self.list(">>")?)),
            Tok::Sym("{") => Some(Val::Set(self.list("}")?)),
            Tok::Sym("[") => {
                let mut fields = vec![];
                loop {
                    let name = match self.peek()?.clone() {
                        Tok::Id(n) => n,
                        _ => return None,
                    };
                    self.i += 1;
                    if !self.eat("|->") {
                        return None;
                    }
                    fields.push((name, self.value()?));
                    if self.eat("]") {
                        return Some(Val::Record(fields));
                    }
                    if !self.eat(",") {
                        return None;
                    }
                }
            }
            Tok::Sym("(") => {
                let mut pairs = vec![];
                loop {
                    let k = self.value()?;
                    if !self.eat(":>") {
                        return None;
                    }
                    pairs.push((k, self.value()?));
                    if self.eat(")") {
                        return Some(Val::Fcn(pairs));
                    }
                    if !self.eat("@@") {
                        return None;
                    }
                }
            }
            _ => None,
        }
    }
}

//! Port of `tlc2.module.Json` (the Java overrides of the standard module
//! `Json`): `ToJson`, `ToJsonArray`, `ToJsonObject`, `JsonSerialize`,
//! `JsonDeserialize`, `ndJsonSerialize` and `ndJsonDeserialize`.
//!
//! Java builds a Gson `JsonElement` tree and prints it with
//! `JsonElement.toString()`, and parses with Gson's lenient `JsonParser`. This
//! module reproduces both: the compact Gson output (incl. its string
//! escaping) and a port of Gson's `JsonReader` state machine (lenient
//! literals, comments, error messages with line/column/path).
//!
//! Errors: Java's `IOException`s and Gson's runtime exceptions are not
//! `EvalException`s, so `MethodValue` wraps them (we return plain
//! [`EvalError::new`]); the argument checks of `(nd)JsonSerialize` throw
//! `EvalException`s, which pass through.

use crate::varc::VArc;
use crate::ec;
use crate::value::*;

/// A Gson `JsonElement`.
#[derive(Debug, Clone)]
pub enum Json {
    Null,
    Bool(bool),
    /// A JSON number; its literal text (Gson `LazilyParsedNumber`).
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    /// Insertion-ordered (`LinkedTreeMap`); `add` of an existing key replaces
    /// the value in place.
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn obj_add(fields: &mut Vec<(String, Json)>, k: String, v: Json) {
        match fields.iter_mut().find(|(n, _)| *n == k) {
            Some(slot) => slot.1 = v,
            None => fields.push((k, v)),
        }
    }

    /// `JsonElement.toString()` (compact `JsonWriter`, not HTML-safe).
    fn write(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Num(n) => out.push_str(n),
            Json::Str(s) => write_string(s, out),
            Json::Arr(a) => {
                out.push('[');
                for (i, e) in a.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    e.write(out);
                }
                out.push(']');
            }
            Json::Obj(o) => {
                out.push('{');
                for (i, (k, v)) in o.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_string(k, out);
                    out.push(':');
                    v.write(out);
                }
                out.push('}');
            }
        }
    }

    fn to_string(&self) -> String {
        let mut s = String::new();
        self.write(&mut s);
        s
    }

    /// `Gson.toJson` with the default (HTML-safe) `JsonWriter` that lsp4j's
    /// message handler uses: `<`, `>`, `&`, `=` and `'` are escaped as
    /// `\u003c` & co.
    pub fn to_html_safe_string(&self) -> String {
        let s = self.to_string();
        let mut out = String::with_capacity(s.len());
        // Only string contents can contain these characters.
        for c in s.chars() {
            match c {
                '<' => out.push_str("\\u003c"),
                '>' => out.push_str("\\u003e"),
                '&' => out.push_str("\\u0026"),
                '=' => out.push_str("\\u003d"),
                '\'' => out.push_str("\\u0027"),
                c => out.push(c),
            }
        }
        out
    }

    /// The member `k` of an object.
    pub fn get(&self, k: &str) -> Option<&Json> {
        match self {
            Json::Obj(o) => o.iter().find(|(n, _)| n == k).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Num(n) => n
                .parse::<i64>()
                .ok()
                .or_else(|| n.parse::<f64>().ok().map(|f| f as i64)),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(a) => Some(a),
            _ => None,
        }
    }

    pub fn is_null(&self) -> bool {
        matches!(self, Json::Null)
    }

    pub fn int(i: i64) -> Json {
        Json::Num(i.to_string())
    }

    pub fn str(s: impl Into<String>) -> Json {
        Json::Str(s.into())
    }

    /// Parse a JSON document (Gson's lenient `JsonParser`).
    pub fn parse(s: &str) -> Result<Json, String> {
        parse_document(s).map_err(|e| e.msg.to_string())
    }
}

/// `JsonWriter.string` with `htmlSafe == false`.
fn write_string(s: &str, out: &mut String) {
    use std::fmt::Write;
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            '\u{2028}' => out.push_str("\\u2028"),
            '\u{2029}' => out.push_str("\\u2029"),
            c => out.push(c),
        }
    }
    out.push('"');
}

// ------------------------------------------------------------ TLA+ -> JSON

/// Java `IOException` (wrapped by `MethodValue`).
fn io_err(msg: impl Into<String>) -> EvalError {
    EvalError::new(msg)
}

fn unsupported(v: &Value) -> EvalError {
    io_err(format!(
        "Cannot convert value: unsupported value type {}",
        v.java_class_name()
    ))
}

/// A `FcnRcdValue` (explicit function): its domain and values.
fn fcn_parts(v: &Value) -> VResult<(Vec<Value>, Vec<Value>)> {
    Ok(v.to_fcn_parts()?.unwrap_or_default())
}

/// `Json.isValidSequence`: all domain elements are the integers 1..n.
fn is_valid_sequence(domain: &[Value]) -> bool {
    domain
        .iter()
        .enumerate()
        .all(|(i, d)| matches!(d, Value::Int(n) if *n as i64 == i as i64 + 1))
}

/// `Json.getNode`.
fn node(v: &Value) -> VResult<Json> {
    Ok(match v {
        Value::Record(_) => record_object(v)?,
        Value::Tuple(t) => Json::Arr(t.iter().map(node).collect::<VResult<_>>()?),
        Value::Str(s) => Json::Str(s.as_str().to_string()),
        Value::Model(m) => Json::Str(m.name.as_str().to_string()),
        Value::Int(i) => Json::Num(i.to_string()),
        Value::Bool(b) => Json::Bool(*b),
        Value::Fcn(_) | Value::FcnLambda(_) => fcn_object(v)?,
        _ if v.is_enumerable() => set_array(v)?,
        _ => return Err(unsupported(v)),
    })
}

/// `Json.getObjectNode(IValue)`.
fn object_node(v: &Value) -> VResult<Json> {
    match v {
        Value::Record(_) => record_object(v),
        // getObjectNode(TupleValue): keys are the 0-based indices.
        Value::Tuple(t) => {
            let mut o = vec![];
            for (i, e) in t.iter().enumerate() {
                Json::obj_add(&mut o, i.to_string(), node(e)?);
            }
            Ok(Json::Obj(o))
        }
        Value::Fcn(_) | Value::FcnLambda(_) => fcn_object(v),
        _ => Err(unsupported(v)),
    }
}

/// `Json.getArrayNode(IValue)`.
fn array_node(v: &Value) -> VResult<Json> {
    match v {
        Value::Tuple(t) => Ok(Json::Arr(t.iter().map(node).collect::<VResult<_>>()?)),
        // A FcnRcdValue with string domain (never a sequence): an object.
        Value::Record(r) if r.fcn => record_object(v),
        Value::Fcn(_) | Value::FcnLambda(_) => {
            // getArrayNode(FcnRcdValue) falls back to an object.
            fcn_object(v)
        }
        _ if v.is_enumerable() => set_array(v),
        _ => Err(unsupported(v)),
    }
}

/// `getObjectNode(RecordValue)`: fields in the record's current order
/// (Java's `snapshot()`; the same order the record prints in).
fn record_object(v: &Value) -> VResult<Json> {
    let Value::Record(r) = v else { unreachable!() };
    let normalized = print_normalized();
    let mut o = vec![];
    for i in 0..r.names.len() {
        let j = if normalized { r.at(i) } else { i };
        Json::obj_add(&mut o, r.names[j].as_str().to_string(), node(&r.values[j])?);
    }
    Ok(Json::Obj(o))
}

/// `getObjectNode(FcnRcdValue)` / `getArrayNode(FcnRcdValue)`: a sequence
/// (domain 1..n) becomes an array, anything else an object whose keys are
/// the domain elements' strings (`StringValue.val` or `Value.toString()`).
fn fcn_object(v: &Value) -> VResult<Json> {
    let (d, vals) = fcn_parts(v)?;
    if is_valid_sequence(&d) {
        return Ok(Json::Arr(vals.iter().map(node).collect::<VResult<_>>()?));
    }
    let mut o = vec![];
    for (k, x) in d.iter().zip(vals.iter()) {
        let key = match k {
            Value::Str(s) => s.as_str().to_string(),
            k => k.to_string(),
        };
        Json::obj_add(&mut o, key, node(x)?);
    }
    Ok(Json::Obj(o))
}

/// `getArrayNode(SetEnumValue)` (after `toSetEnum()`): normalized elements.
fn set_array(v: &Value) -> VResult<Json> {
    let elems = v.to_set_vec()?;
    Ok(Json::Arr(elems.iter().map(node).collect::<VResult<_>>()?))
}

/// `Json.toJson`.
pub fn to_json(v: &Value) -> VResult<Value> {
    Ok(Value::str(&node(v)?.to_string()))
}

/// `Json.toJsonArray`.
pub fn to_json_array(v: &Value) -> VResult<Value> {
    Ok(Value::str(&array_node(v)?.to_string()))
}

/// `Json.toJsonObject`.
pub fn to_json_object(v: &Value) -> VResult<Value> {
    Ok(Value::str(&object_node(v)?.to_string()))
}

// ------------------------------------------------------------- files

/// A `StringValue` parameter of the Java method (MethodHandle cast).
fn path_arg(v: &Value) -> VResult<String> {
    match v {
        Value::Str(s) => Ok(s.as_str().to_string()),
        _ => Err(EvalError::new(format!(
            "Cannot cast {} to tlc2.value.impl.StringValue",
            v.java_class_name()
        ))),
    }
}

/// Message of the `java.io.FileNotFoundException` (or other `IOException`)
/// Java raises when opening `path`.
pub(crate) fn file_err(path: &str, e: &std::io::Error) -> EvalError {
    use std::io::ErrorKind::*;
    let why = match e.kind() {
        NotFound => "No such file or directory".to_string(),
        PermissionDenied => "Permission denied".to_string(),
        IsADirectory => "Is a directory".to_string(),
        _ => {
            let s = e.to_string();
            match s.find(" (os error") {
                Some(i) => s[..i].to_string(),
                None => s,
            }
        }
    };
    io_err(format!("{} ({})", path, why))
}

/// `new File(path).getParentFile().mkdirs()`, then write `content`.
fn write_file(path: &str, content: &str) -> VResult<()> {
    if let Some(parent) = std::path::Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(parent);
        }
    }
    std::fs::write(path, content).map_err(|e| file_err(path, &e))
}

fn read_file(path: &str) -> VResult<String> {
    let bytes = std::fs::read(path).map_err(|e| file_err(path, &e))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// `Json.ndSerialize`.
pub fn nd_serialize(path: &Value, v: &Value) -> VResult<Value> {
    let path = path_arg(path)?;
    let Some(elems) = v.as_seq()? else {
        return Err(EvalError::code(
            ec::TLC_MODULE_ARGUMENT_ERROR,
            vec![
                "second".into(),
                "ndJsonSerialize".into(),
                "sequence".into(),
                ppr(v),
            ],
        ));
    };
    let mut out = String::new();
    // Java writes element by element; a conversion error leaves the file
    // with the lines written so far.
    let mut err = None;
    for e in elems.iter() {
        match node(e) {
            Ok(j) => {
                j.write(&mut out);
                out.push('\n');
            }
            Err(e) => {
                err = Some(e);
                break;
            }
        }
    }
    write_file(&path, &out)?;
    match err {
        Some(e) => Err(e),
        None => Ok(TRUE),
    }
}

/// `Json.serialize`.
pub fn serialize(path: &Value, v: &Value) -> VResult<Value> {
    let path = path_arg(path)?;
    if v.as_seq()?.is_none() && v.to_rcd()?.is_none() {
        return Err(EvalError::code(
            ec::TLC_MODULE_ARGUMENT_ERROR,
            vec![
                "second".into(),
                "JsonSerialize".into(),
                "sequence or record".into(),
                ppr(v),
            ],
        ));
    }
    // The writer is opened (truncating the file) before the conversion.
    let r = node(v);
    write_file(
        &path,
        &r.as_ref().map(|j| j.to_string()).unwrap_or_default(),
    )?;
    r.map(|_| TRUE)
}

/// `Json.deserialize`: one (lenient) JSON document.
pub fn deserialize(path: &Value) -> VResult<Value> {
    let path = path_arg(path)?;
    let text = read_file(&path)?;
    let j = parse_document(&text)?;
    value_of(&j)
}

/// `Json.ndDeserialize`: one JSON value per non-blank line.
pub fn nd_deserialize(path: &Value) -> VResult<Value> {
    let path = path_arg(path)?;
    let text = read_file(&path)?;
    let mut vals = vec![];
    for line in java_lines(&text) {
        let line = java_trim(line);
        if !line.is_empty() {
            vals.push(value_of(&parse_document(line)?)?);
        }
    }
    Ok(Value::tuple(vals))
}

/// `BufferedReader.readLine` splitting (`\n`, `\r`, `\r\n`).
fn java_lines(s: &str) -> Vec<&str> {
    let mut out = vec![];
    let b = s.as_bytes();
    let (mut start, mut i) = (0, 0);
    while i < b.len() {
        match b[i] {
            b'\n' => {
                out.push(&s[start..i]);
                i += 1;
                start = i;
            }
            b'\r' => {
                out.push(&s[start..i]);
                i += 1;
                if i < b.len() && b[i] == b'\n' {
                    i += 1;
                }
                start = i;
            }
            _ => i += 1,
        }
    }
    if start < b.len() {
        out.push(&s[start..]);
    }
    out
}

/// `String.trim()`: strips chars <= ' '.
fn java_trim(s: &str) -> &str {
    s.trim_matches(|c: char| c <= ' ')
}

/// `Json.getValue`.
fn value_of(j: &Json) -> VResult<Value> {
    Ok(match j {
        Json::Arr(a) => Value::tuple(a.iter().map(value_of).collect::<VResult<_>>()?),
        Json::Obj(o) => {
            let mut names = Vec::with_capacity(o.len());
            let mut vals = Vec::with_capacity(o.len());
            for (k, v) in o {
                names.push(intern(k));
                vals.push(value_of(v)?);
            }
            Value::Record(VArc::new(Record::new(names, vals)))
        }
        Json::Num(lit) => match parse_java_int(lit) {
            Some(i) => Value::Int(i),
            None => {
                return Err(io_err(format!(
                    "Cannot convert value: expected a 32-bit integer JSON number, but found {}",
                    lit
                )))
            }
        },
        Json::Bool(b) => Value::Bool(*b),
        Json::Str(s) => Value::str(s),
        Json::Null => return Err(io_err("Cannot convert value: unsupported JSON value null")),
    })
}

/// `Integer.parseInt`.
fn parse_java_int(s: &str) -> Option<i32> {
    let digits = s.strip_prefix(['-', '+']).unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse::<i32>().ok()
}

// ------------------------------------------------------------- parsing
//
// A port of Gson's `JsonReader` (2.14) as driven by `JsonParser.parseReader`:
// the element is read in LENIENT mode, then the reader (back in its default
// LEGACY_STRICT mode) must be at the end of the document.

const MALFORMED: &str = "com.google.gson.stream.MalformedJsonException: ";
const SEE: &str =
    "\nSee https://github.com/google/gson/blob/main/Troubleshooting.md#malformed-json";
const NESTING_LIMIT: usize = 255;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Scope {
    EmptyArray,
    NonemptyArray,
    EmptyObject,
    DanglingName,
    NonemptyObject,
    EmptyDocument,
    NonemptyDocument,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Peeked {
    BeginObject,
    EndObject,
    BeginArray,
    EndArray,
    True,
    False,
    Null,
    SingleQuoted,
    DoubleQuoted,
    Unquoted,
    SingleQuotedName,
    DoubleQuotedName,
    UnquotedName,
    /// A number; its literal text is in `Reader::number`.
    Number,
    EndDocument,
}

enum PErr {
    /// `MalformedJsonException` (message incl. location).
    Malformed(String),
    /// `EOFException`.
    Eof(String),
}

struct Reader {
    buf: Vec<char>,
    pos: usize,
    line: usize,
    line_start: usize,
    lenient: bool,
    stack: Vec<Scope>,
    path_names: Vec<Option<String>>,
    path_indices: Vec<usize>,
    peeked: Option<Peeked>,
    number: String,
}

impl Reader {
    fn new(s: &str) -> Reader {
        Reader {
            buf: s.chars().collect(),
            pos: 0,
            line: 0,
            line_start: 0,
            lenient: true,
            stack: vec![Scope::EmptyDocument],
            path_names: vec![None],
            path_indices: vec![0],
            peeked: None,
            number: String::new(),
        }
    }

    fn path(&self) -> String {
        let mut s = String::from("$");
        for (i, sc) in self.stack.iter().enumerate() {
            match sc {
                Scope::EmptyArray | Scope::NonemptyArray => {
                    s.push('[');
                    s.push_str(&self.path_indices[i].to_string());
                    s.push(']');
                }
                Scope::EmptyObject | Scope::DanglingName | Scope::NonemptyObject => {
                    s.push('.');
                    if let Some(n) = &self.path_names[i] {
                        s.push_str(n);
                    }
                }
                _ => {}
            }
        }
        s
    }

    fn location(&self) -> String {
        format!(
            " at line {} column {} path {}",
            self.line + 1,
            self.pos - self.line_start + 1,
            self.path()
        )
    }

    fn syntax_error(&self, msg: &str) -> PErr {
        PErr::Malformed(format!("{}{}{}", msg, self.location(), SEE))
    }

    fn check_lenient(&self) -> Result<(), PErr> {
        if self.lenient {
            Ok(())
        } else {
            Err(self.syntax_error(
                "Use JsonReader.setStrictness(Strictness.LENIENT) to accept malformed JSON",
            ))
        }
    }

    fn push(&mut self, s: Scope) -> Result<(), PErr> {
        if self.stack.len() - 1 >= NESTING_LIMIT {
            return Err(PErr::Malformed(format!(
                "Nesting limit {} reached{}",
                NESTING_LIMIT,
                self.location()
            )));
        }
        self.stack.push(s);
        self.path_names.push(None);
        self.path_indices.push(0);
        Ok(())
    }

    fn top(&mut self) -> &mut Scope {
        self.stack.last_mut().unwrap()
    }

    fn at(&self, i: usize) -> Option<char> {
        self.buf.get(i).copied()
    }

    /// `JsonReader.isLiteral`.
    fn is_literal(&self, c: char) -> Result<bool, PErr> {
        Ok(match c {
            '/' | '\\' | ';' | '#' | '=' => {
                self.check_lenient()?;
                false
            }
            '{' | '}' | '[' | ']' | ':' | ',' | ' ' | '\t' | '\u{c}' | '\r' | '\n' => false,
            _ => true,
        })
    }

    /// `JsonReader.nextNonWhitespace`: the next significant char (consumed),
    /// or None at the end of input (an error if `throw_on_eof`).
    fn next_non_ws(&mut self, throw_on_eof: bool) -> Result<Option<char>, PErr> {
        loop {
            let Some(c) = self.at(self.pos) else {
                if throw_on_eof {
                    return Err(PErr::Eof(format!("End of input{}", self.location())));
                }
                return Ok(None);
            };
            self.pos += 1;
            match c {
                '\n' => {
                    self.line += 1;
                    self.line_start = self.pos;
                }
                ' ' | '\r' | '\t' => {}
                '/' => {
                    let Some(n) = self.at(self.pos) else {
                        return Ok(Some(c));
                    };
                    self.check_lenient()?;
                    match n {
                        '*' => {
                            self.pos += 1;
                            if !self.skip_to("*/") {
                                return Err(self.syntax_error("Unterminated comment"));
                            }
                            self.pos += 2;
                        }
                        '/' => {
                            self.pos += 1;
                            self.skip_to_eol();
                        }
                        _ => return Ok(Some(c)),
                    }
                }
                '#' => {
                    self.check_lenient()?;
                    self.skip_to_eol();
                }
                _ => return Ok(Some(c)),
            }
        }
    }

    fn skip_to_eol(&mut self) {
        while let Some(c) = self.at(self.pos) {
            self.pos += 1;
            if c == '\n' {
                self.line += 1;
                self.line_start = self.pos;
                break;
            } else if c == '\r' {
                break;
            }
        }
    }

    /// Advance to the start of `to` (true) or the end of input (false).
    fn skip_to(&mut self, to: &str) -> bool {
        let t: Vec<char> = to.chars().collect();
        while self.pos + t.len() <= self.buf.len() {
            if self.buf[self.pos] == '\n' {
                self.line += 1;
                self.line_start = self.pos + 1;
            } else if self.buf[self.pos..self.pos + t.len()] == t[..] {
                return true;
            }
            self.pos += 1;
        }
        false
    }

    fn peek(&mut self) -> Result<Peeked, PErr> {
        match self.peeked {
            Some(p) => Ok(p),
            None => {
                let p = self.do_peek()?;
                self.peeked = Some(p);
                Ok(p)
            }
        }
    }

    fn do_peek(&mut self) -> Result<Peeked, PErr> {
        let peek_stack = *self.top();
        match peek_stack {
            Scope::EmptyArray => *self.top() = Scope::NonemptyArray,
            Scope::NonemptyArray => match self.next_non_ws(true)? {
                Some(']') => return Ok(Peeked::EndArray),
                Some(';') => self.check_lenient()?,
                Some(',') => {}
                _ => return Err(self.syntax_error("Unterminated array")),
            },
            Scope::EmptyObject | Scope::NonemptyObject => {
                *self.top() = Scope::DanglingName;
                if peek_stack == Scope::NonemptyObject {
                    match self.next_non_ws(true)? {
                        Some('}') => return Ok(Peeked::EndObject),
                        Some(';') => self.check_lenient()?,
                        Some(',') => {}
                        _ => return Err(self.syntax_error("Unterminated object")),
                    }
                }
                let c = self.next_non_ws(true)?.unwrap();
                return match c {
                    '"' => Ok(Peeked::DoubleQuotedName),
                    '\'' => {
                        self.check_lenient()?;
                        Ok(Peeked::SingleQuotedName)
                    }
                    '}' if peek_stack != Scope::NonemptyObject => Ok(Peeked::EndObject),
                    '}' => Err(self.syntax_error("Expected name")),
                    _ => {
                        self.check_lenient()?;
                        self.pos -= 1;
                        if self.is_literal(c)? {
                            Ok(Peeked::UnquotedName)
                        } else {
                            Err(self.syntax_error("Expected name"))
                        }
                    }
                };
            }
            Scope::DanglingName => {
                *self.top() = Scope::NonemptyObject;
                match self.next_non_ws(true)? {
                    Some(':') => {}
                    Some('=') => {
                        self.check_lenient()?;
                        if self.at(self.pos) == Some('>') {
                            self.pos += 1;
                        }
                    }
                    _ => return Err(self.syntax_error("Expected ':'")),
                }
            }
            Scope::EmptyDocument => {
                if self.lenient {
                    // consumeNonExecutePrefix: skip `)]}'\n`.
                    let _ = self.next_non_ws(true)?;
                    self.pos -= 1;
                    let pre: Vec<char> = ")]}'\n".chars().collect();
                    if self.pos + pre.len() <= self.buf.len()
                        && self.buf[self.pos..self.pos + pre.len()] == pre[..]
                    {
                        self.pos += pre.len();
                    }
                }
                *self.top() = Scope::NonemptyDocument;
            }
            Scope::NonemptyDocument => match self.next_non_ws(false)? {
                None => return Ok(Peeked::EndDocument),
                Some(_) => {
                    self.check_lenient()?;
                    self.pos -= 1;
                }
            },
        }
        let c = self.next_non_ws(true)?.unwrap();
        let in_array = matches!(peek_stack, Scope::EmptyArray | Scope::NonemptyArray);
        match c {
            ']' if peek_stack == Scope::EmptyArray => return Ok(Peeked::EndArray),
            ']' | ';' | ',' => {
                // In a lenient array, a missing value is an implicit null.
                if in_array {
                    self.check_lenient()?;
                    self.pos -= 1;
                    return Ok(Peeked::Null);
                }
                return Err(self.syntax_error("Unexpected value"));
            }
            '\'' => {
                self.check_lenient()?;
                return Ok(Peeked::SingleQuoted);
            }
            '"' => return Ok(Peeked::DoubleQuoted),
            '[' => return Ok(Peeked::BeginArray),
            '{' => return Ok(Peeked::BeginObject),
            _ => self.pos -= 1,
        }
        if let Some(p) = self.peek_keyword()? {
            return Ok(p);
        }
        if self.peek_number()? {
            return Ok(Peeked::Number);
        }
        let c = self.at(self.pos).unwrap_or('\0');
        if !self.is_literal(c)? {
            return Err(self.syntax_error("Expected value"));
        }
        self.check_lenient()?;
        Ok(Peeked::Unquoted)
    }

    fn peek_keyword(&mut self) -> Result<Option<Peeked>, PErr> {
        let (kw, up, p) = match self.at(self.pos) {
            Some('t') | Some('T') => ("true", "TRUE", Peeked::True),
            Some('f') | Some('F') => ("false", "FALSE", Peeked::False),
            Some('n') | Some('N') => ("null", "NULL", Peeked::Null),
            _ => return Ok(None),
        };
        let (kw, up): (Vec<char>, Vec<char>) = (kw.chars().collect(), up.chars().collect());
        for i in 0..kw.len() {
            match self.at(self.pos + i) {
                Some(c) if c == kw[i] || c == up[i] => {}
                _ => return Ok(None),
            }
        }
        if let Some(c) = self.at(self.pos + kw.len()) {
            if self.is_literal(c)? {
                return Ok(None);
            }
        }
        self.pos += kw.len();
        Ok(Some(p))
    }

    /// `JsonReader.peekNumber`: true (and the literal in `self.number`) if
    /// the next token is a JSON number.
    fn peek_number(&mut self) -> Result<bool, PErr> {
        #[derive(PartialEq, Clone, Copy)]
        enum N {
            None,
            Sign,
            Digit,
            Decimal,
            FractionDigit,
            ExpE,
            ExpSign,
            ExpDigit,
        }
        let mut last = N::None;
        let mut i = 0;
        let mut leading_zero = false;
        loop {
            let Some(c) = self.at(self.pos + i) else {
                break;
            };
            match c {
                '-' => {
                    if last == N::None {
                        last = N::Sign;
                    } else if last == N::ExpE {
                        last = N::ExpSign;
                    } else {
                        return Ok(false);
                    }
                }
                '+' => {
                    if last == N::ExpE {
                        last = N::ExpSign;
                    } else {
                        return Ok(false);
                    }
                }
                'e' | 'E' => {
                    if last == N::Digit || last == N::FractionDigit {
                        last = N::ExpE;
                    } else {
                        return Ok(false);
                    }
                }
                '.' => {
                    if last == N::Digit {
                        last = N::Decimal;
                    } else {
                        return Ok(false);
                    }
                }
                _ => {
                    if !c.is_ascii_digit() {
                        if !self.is_literal(c)? {
                            break;
                        }
                        return Ok(false);
                    }
                    match last {
                        N::Sign | N::None => {
                            last = N::Digit;
                            leading_zero = c == '0';
                        }
                        N::Digit => {
                            // A leading '0' prefix is not allowed (octal).
                            if leading_zero {
                                return Ok(false);
                            }
                        }
                        N::Decimal => last = N::FractionDigit,
                        N::ExpE | N::ExpSign => last = N::ExpDigit,
                        _ => {}
                    }
                }
            }
            i += 1;
        }
        if matches!(last, N::Digit | N::FractionDigit | N::ExpDigit) {
            self.number = self.buf[self.pos..self.pos + i].iter().collect();
            self.pos += i;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    /// `nextQuotedValue` (the opening quote is consumed).
    fn quoted(&mut self, q: char) -> Result<String, PErr> {
        let mut s = String::new();
        loop {
            let Some(c) = self.at(self.pos) else {
                return Err(self.syntax_error("Unterminated string"));
            };
            self.pos += 1;
            if c == q {
                return Ok(s);
            } else if c == '\\' {
                s.push(self.escape()?);
            } else {
                if c == '\n' {
                    self.line += 1;
                    self.line_start = self.pos;
                }
                s.push(c);
            }
        }
    }

    /// The value of a `\uDC00`..`\uDFFF` escape at the current position.
    fn low_surrogate_escape(&self) -> Option<u32> {
        if self.at(self.pos) != Some('\\') || self.at(self.pos + 1) != Some('u') {
            return None;
        }
        if self.pos + 6 > self.buf.len() {
            return None;
        }
        let hex: String = self.buf[self.pos + 2..self.pos + 6].iter().collect();
        if hex.starts_with(['+', '-']) {
            return None;
        }
        u32::from_str_radix(&hex, 16)
            .ok()
            .filter(|n| (0xDC00..0xE000).contains(n))
    }

    /// `readEscapeCharacter` (the backslash is consumed).
    fn escape(&mut self) -> Result<char, PErr> {
        let Some(c) = self.at(self.pos) else {
            return Err(self.syntax_error("Unterminated escape sequence"));
        };
        self.pos += 1;
        Ok(match c {
            'u' => {
                if self.pos + 4 > self.buf.len() {
                    return Err(self.syntax_error("Unterminated escape sequence"));
                }
                let hex: String = self.buf[self.pos..self.pos + 4].iter().collect();
                let Ok(n) = u32::from_str_radix(&hex, 16) else {
                    return Err(self.syntax_error(&format!("Malformed Unicode escape \\u{}", hex)));
                };
                if hex.starts_with(['+', '-']) {
                    return Err(self.syntax_error(&format!("Malformed Unicode escape \\u{}", hex)));
                }
                self.pos += 4;
                if (0xD800..0xDC00).contains(&n) {
                    // A high surrogate escape followed by a low surrogate
                    // escape: one character (Java's UTF-16 string holds the
                    // pair).
                    if let Some(lo) = self.low_surrogate_escape() {
                        self.pos += 6;
                        return Ok(
                            char::from_u32(0x10000 + ((n - 0xD800) << 10) + (lo - 0xDC00)).unwrap(),
                        );
                    }
                }
                // An unpaired surrogate cannot be represented in a Rust
                // string. Java keeps it, and its UTF-8 encoders (console,
                // files) write it as `?`.
                char::from_u32(n).unwrap_or('?')
            }
            't' => '\t',
            'b' => '\u{8}',
            'n' => '\n',
            'r' => '\r',
            'f' => '\u{c}',
            '\n' => {
                self.line += 1;
                self.line_start = self.pos;
                '\n'
            }
            '\'' | '"' | '\\' | '/' => c,
            _ => return Err(self.syntax_error("Invalid escape sequence")),
        })
    }

    /// `nextUnquotedValue`.
    fn unquoted(&mut self) -> Result<String, PErr> {
        let start = self.pos;
        while let Some(c) = self.at(self.pos) {
            if !self.is_literal(c)? {
                break;
            }
            self.pos += 1;
        }
        Ok(self.buf[start..self.pos].iter().collect())
    }

    fn next_name(&mut self) -> Result<String, PErr> {
        let p = self.peek()?;
        let name = match p {
            Peeked::UnquotedName => self.unquoted()?,
            Peeked::SingleQuotedName => self.quoted('\'')?,
            Peeked::DoubleQuotedName => self.quoted('"')?,
            _ => return Err(self.unexpected("a name", p)),
        };
        self.peeked = None;
        *self.path_names.last_mut().unwrap() = Some(name.clone());
        Ok(name)
    }

    fn unexpected(&self, what: &str, p: Peeked) -> PErr {
        // IllegalStateException in Gson; not reachable from the element reader.
        PErr::Malformed(format!(
            "Expected {} but was {:?}{}",
            what,
            p,
            self.location()
        ))
    }

    fn consumed_value(&mut self) {
        self.peeked = None;
        *self.path_indices.last_mut().unwrap() += 1;
    }

    /// A terminal value (`JsonElementTypeAdapter.readTerminal`).
    fn terminal(&mut self, p: Peeked) -> Result<Json, PErr> {
        let j = match p {
            Peeked::True => Json::Bool(true),
            Peeked::False => Json::Bool(false),
            Peeked::Null => Json::Null,
            Peeked::Number => Json::Num(std::mem::take(&mut self.number)),
            Peeked::Unquoted => Json::Str(self.unquoted()?),
            Peeked::SingleQuoted => Json::Str(self.quoted('\'')?),
            Peeked::DoubleQuoted => Json::Str(self.quoted('"')?),
            _ => return Err(self.unexpected("a value", p)),
        };
        self.consumed_value();
        Ok(j)
    }

    fn has_next(&mut self) -> Result<bool, PErr> {
        let p = self.peek()?;
        Ok(!matches!(
            p,
            Peeked::EndObject | Peeked::EndArray | Peeked::EndDocument
        ))
    }

    /// Read one element (`JsonElementTypeAdapter.read`), recursively.
    fn element(&mut self) -> Result<Json, PErr> {
        let p = self.peek()?;
        match p {
            Peeked::BeginArray => {
                self.push(Scope::EmptyArray)?;
                self.peeked = None;
                let mut a = vec![];
                while self.has_next()? {
                    a.push(self.element()?);
                }
                // endArray
                self.peeked = None;
                self.stack.pop();
                self.path_names.pop();
                self.path_indices.pop();
                *self.path_indices.last_mut().unwrap() += 1;
                Ok(Json::Arr(a))
            }
            Peeked::BeginObject => {
                self.push(Scope::EmptyObject)?;
                self.peeked = None;
                let mut o = vec![];
                while self.has_next()? {
                    let name = self.next_name()?;
                    let v = self.element()?;
                    Json::obj_add(&mut o, name, v);
                }
                // endObject
                self.peeked = None;
                self.stack.pop();
                self.path_names.pop();
                self.path_indices.pop();
                *self.path_indices.last_mut().unwrap() += 1;
                Ok(Json::Obj(o))
            }
            _ => self.terminal(p),
        }
    }
}

/// `JsonParser.parseString` / `parseReader(Reader)`; errors as the message
/// of the Gson exception TLC reports.
fn parse_document(s: &str) -> VResult<Json> {
    let mut r = Reader::new(s);
    let res = (|| -> Result<Json, PErr> {
        // Streams.parse: an empty document is JsonNull.
        match r.peek() {
            Err(PErr::Eof(_)) => return Ok(Json::Null),
            Err(e) => return Err(e),
            Ok(_) => {}
        }
        let j = r.element()?;
        r.lenient = false;
        if !matches!(j, Json::Null) && r.peek()? != Peeked::EndDocument {
            return Err(PErr::Malformed(String::new()));
        }
        Ok(j)
    })();
    res.map_err(|e| match e {
        PErr::Malformed(m) if m.is_empty() => io_err("Did not consume the entire document."),
        PErr::Malformed(m) => io_err(format!("{}{}", MALFORMED, m)),
        PErr::Eof(m) => io_err(format!("java.io.EOFException: {}", m)),
    })
}

// ------------------------------------------------------------ Warshall

/// `TransitiveClosure.Warshall` (legacy override of a user module named
/// `TransitiveClosure`).
pub fn warshall(rel: &Value) -> VResult<Value> {
    if !rel.is_enumerable() {
        return Err(EvalError::code(
            ec::TLC_MODULE_APPLYING_TO_WRONG_VALUE,
            vec![
                "TransitiveClosure".into(),
                "an enumerable set".into(),
                ppr(rel),
            ],
        ));
    }
    let mut elems: Vec<Value> = vec![];
    let find = |v: &Value, elems: &mut Vec<Value>| -> VResult<usize> {
        for (i, e) in elems.iter().enumerate() {
            if e.equals(v).unwrap_or(false) {
                return Ok(i);
            }
        }
        elems.push(v.clone());
        Ok(elems.len() - 1)
    };
    let mut edges = vec![];
    for e in rel.elements()? {
        let pair = match e.as_seq()? {
            Some(t) if t.len() == 2 => t,
            _ => {
                return Err(EvalError::code(
                    ec::TLC_MODULE_TRANSITIVE_CLOSURE,
                    vec![ppr(&e)],
                ))
            }
        };
        let a = find(&pair[0], &mut elems)?;
        let b = find(&pair[1], &mut elems)?;
        edges.push((a, b));
    }
    let n = elems.len();
    let mut m = vec![vec![false; n]; n];
    for (a, b) in edges {
        m[a][b] = true;
    }
    for y in 0..n {
        for x in 0..n {
            if m[x][y] {
                for z in 0..n {
                    if m[y][z] {
                        m[x][z] = true;
                    }
                }
            }
        }
    }
    let mut out = vec![];
    // newElems = new ValueVec()
    let lim = crate::value::vv_limit(crate::value::VV_DEFAULT);
    for i in 0..n {
        for j in 0..n {
            if m[i][j] {
                let t = Value::tuple(vec![elems[i].clone(), elems[j].clone()]);
                crate::value::vv_push(&mut out, t, lim)?;
            }
        }
    }
    Value::set_from(out)
}

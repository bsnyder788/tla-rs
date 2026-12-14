//! Port of `tlc2.value.ValueOutputStream` / `tlc2.value.ValueInputStream`:
//! TLC's binary value serialization (`.vos` files, the disk state queue,
//! checkpoints and `IOUtils`' `IOSerialize`/`IODeserialize`).
//!
//! The uncompressed byte stream is Java's (big-endian `BufferedDataOutputStream`
//! encoding, the same type codes, length conventions and back references to
//! previously written values). Differences that cannot be reproduced:
//! - Java dedupes values by object identity (`HandleTable.put`). Rust values
//!   have no identity beyond shared `Arc`s, so composite values are deduped
//!   by `Arc` pointer and strings by their interned token (Java: by
//!   `StringValue` object), which can produce fewer back references.
//! - A model value is written as its index in `ModelValue.mvs`; the port keeps
//!   that table here ([`model_value_index`]) and numbers model values in the
//!   order they are created (Java's `ModelValue.index`).
//! - `UniqueString.getVarLoc()` is written as -1 (the port does not attach
//!   variable locations to interned strings).
//! - With compression (`TLCGlobals.useGZIP`), the output is a valid gzip
//!   stream, but not zlib's exact deflate encoding (Java's
//!   `GZIPOutputStream`): it uses a single fixed-Huffman block with greedy
//!   LZ77 matching. Reading accepts any gzip stream.

use crate::value::{intern, Fcn, FcnDomain, IStr, LazySet, Record, Value};
use crate::varc::VArc;
use std::collections::HashMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use tla_front::intern::IStrData;

// ----------------------------------------------------------- ValueConstants

pub const BOOLVALUE: u8 = 0;
pub const INTVALUE: u8 = 1;
pub const REALVALUE: u8 = 2;
pub const STRINGVALUE: u8 = 3;
pub const RECORDVALUE: u8 = 4;
pub const SETENUMVALUE: u8 = 5;
pub const SETPREDVALUE: u8 = 6;
pub const TUPLEVALUE: u8 = 7;
pub const FCNLAMBDAVALUE: u8 = 8;
pub const FCNRCDVALUE: u8 = 9;
pub const OPLAMBDAVALUE: u8 = 10;
pub const OPRCDVALUE: u8 = 11;
pub const METHODVALUE: u8 = 12;
pub const SETOFFCNSVALUE: u8 = 13;
pub const SETOFRCDSVALUE: u8 = 14;
pub const SETOFTUPLESVALUE: u8 = 15;
pub const SUBSETVALUE: u8 = 16;
pub const SETDIFFVALUE: u8 = 17;
pub const SETCAPVALUE: u8 = 18;
pub const SETCUPVALUE: u8 = 19;
pub const UNIONVALUE: u8 = 20;
pub const MODELVALUE: u8 = 21;
pub const USERVALUE: u8 = 22;
pub const INTERVALVALUE: u8 = 23;
pub const UNDEFVALUE: u8 = 24;
pub const LAZYVALUE: u8 = 25;
pub const DUMMYVALUE: u8 = 26;

// --------------------------------------------------------------- globals

static USE_GZIP: AtomicBool = AtomicBool::new(false);

/// `TLCGlobals.useGZIP` (the default compression of value streams).
pub fn use_gzip() -> bool {
    USE_GZIP.load(Ordering::Relaxed)
}

/// Sets `TLCGlobals.useGZIP`.
pub fn set_use_gzip(b: bool) {
    USE_GZIP.store(b, Ordering::Relaxed);
}

/// `ModelValue.mvs`: the model values by index.
static MVS: Mutex<Vec<Value>> = Mutex::new(Vec::new());

/// The index of a model value in `ModelValue.mvs` (registering it if new).
pub fn model_value_index(mv: &Value) -> i16 {
    let Value::Model(m) = mv else {
        panic!("not a model value")
    };
    let mut t = MVS.lock().unwrap();
    for (i, v) in t.iter().enumerate() {
        if let Value::Model(x) = v {
            if x.name == m.name {
                return i as i16;
            }
        }
    }
    t.push(mv.clone());
    (t.len() - 1) as i16
}

/// `new ModelValue(str)`: register a newly created model value (its index
/// is the number of model values created before it).
pub(crate) fn register_model_value(mv: Value) {
    MVS.lock().unwrap().push(mv);
}

/// The number of model values created (`ModelValue.count`).
pub(crate) fn model_value_count() -> usize {
    MVS.lock().unwrap().len()
}

/// Whether a model value named `name` was created.
pub(crate) fn model_value_named(name: &str) -> bool {
    MVS.lock()
        .unwrap()
        .iter()
        .any(|v| matches!(v, Value::Model(m) if m.name.as_str() == name))
}

fn model_value_at(idx: i16) -> io::Result<Value> {
    MVS.lock()
        .unwrap()
        .get(idx as usize)
        .cloned()
        .ok_or_else(|| io::Error::other(format!("no model value with index {}", idx)))
}

/// The strings written by this process, by token (`UniqueString` objects
/// that `ValueInputStream.read()` can map back to).
static WRITTEN: Mutex<Option<HashMap<u32, IStr>>> = Mutex::new(None);

fn note_written(s: IStr) {
    let mut g = WRITTEN.lock().unwrap();
    g.get_or_insert_with(HashMap::new).insert(s.tok(), s);
}

/// `new UniqueString(str, tok, loc)`: a string with the given token that is
/// not entered into the intern table (`ValueInputStream.read()` trusts the
/// writer's tokens). Equality and order use the token, the text is the one
/// read.
fn unique_string_with_tok(s: String, tok: i32) -> IStr {
    if let Some(m) = WRITTEN.lock().unwrap().as_ref() {
        if let Some(i) = m.get(&(tok as u32)) {
            if i.as_str() == s {
                return *i;
            }
        }
    }
    static CACHE: Mutex<Option<HashMap<(i32, String), IStr>>> = Mutex::new(None);
    let mut c = CACHE.lock().unwrap();
    let c = c.get_or_insert_with(HashMap::new);
    *c.entry((tok, s.clone())).or_insert_with(|| {
        let leaked: &'static str = Box::leak(s.into_boxed_str());
        IStr(Box::leak(Box::new(IStrData {
            tok: tok as u32,
            s: leaked,
        })))
    })
}

/// Whether `elems` is strictly ascending under this process's value order.
/// A comparison error keeps the writer's claim (the elements were comparable
/// when the writer normalized them).
fn strictly_sorted(elems: &[Value]) -> bool {
    elems.windows(2).all(|w| {
        !matches!(
            w[0].cmp_tlc(&w[1]),
            Ok(std::cmp::Ordering::Equal | std::cmp::Ordering::Greater)
        )
    })
}

/// Java chars of a string: `String.getBytes(int, int, byte[], int)` keeps
/// the low byte of each UTF-16 unit.
pub(crate) fn java_low_bytes(s: &str) -> Vec<u8> {
    s.encode_utf16().map(|c| c as u8).collect()
}

/// `BufferedDataInputStream.readString(n)`: each byte becomes the char
/// `(char) byte`, i.e. sign-extended.
pub(crate) fn java_chars_of_bytes(b: &[u8]) -> String {
    let units: Vec<u16> = b.iter().map(|&x| x as i8 as i16 as u16).collect();
    String::from_utf16_lossy(&units)
}

// ------------------------------------------------------- ValueOutputStream

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    /// A `StringValue` (by interned token).
    Str(usize),
    /// A record field name (`UniqueString`).
    Name(usize),
    /// A composite value (by `Arc` pointer).
    Ptr(usize),
}

/// `tlc2.value.ValueOutputStream`.
pub struct ValueOutputStream {
    buf: Vec<u8>,
    path: Option<PathBuf>,
    compress: bool,
    handles: HashMap<Key, i32>,
    size: i32,
    /// Values whose pointers are handle keys, kept alive while writing.
    keep: Vec<Value>,
    closed: bool,
    /// Distributed TLC's wire format (see [`ValueOutputStream::wire`]).
    wire: bool,
}

impl ValueOutputStream {
    /// `new ValueOutputStream(file)` (compressed iff `TLCGlobals.useGZIP`).
    pub fn new(path: impl AsRef<Path>) -> io::Result<ValueOutputStream> {
        Self::with_compress(path, use_gzip())
    }

    /// `new ValueOutputStream(file, compress)`.
    pub fn with_compress(path: impl AsRef<Path>, compress: bool) -> io::Result<ValueOutputStream> {
        // FileOutputStream creates (truncates) the file right away.
        std::fs::write(path.as_ref(), [])?;
        let mut s = Self::in_memory(compress);
        s.path = Some(path.as_ref().to_path_buf());
        Ok(s)
    }

    /// A stream whose bytes are returned by [`into_bytes`](Self::into_bytes).
    pub fn in_memory(compress: bool) -> ValueOutputStream {
        ValueOutputStream {
            buf: Vec::new(),
            path: None,
            compress,
            handles: HashMap::new(),
            size: 0,
            keep: Vec::new(),
            closed: false,
            wire: false,
        }
    }

    /// An in-memory stream in distributed TLC's wire format: `.vos`, except
    /// that strings are written as UTF-8 (`.vos` keeps the low byte of each
    /// UTF-16 unit) and model values by name (not by their creation index),
    /// so that a [`ValueInputStream::wire`] in another process reads them
    /// back unchanged.
    pub fn wire() -> ValueOutputStream {
        let mut s = Self::in_memory(false);
        s.wire = true;
        s
    }

    pub fn write_short(&mut self, x: i16) {
        self.buf.extend_from_slice(&x.to_be_bytes());
    }

    pub fn write_int(&mut self, x: i32) {
        self.buf.extend_from_slice(&x.to_be_bytes());
    }

    pub fn write_long(&mut self, x: i64) {
        self.buf.extend_from_slice(&x.to_be_bytes());
    }

    pub fn write_byte(&mut self, b: u8) {
        self.buf.push(b);
    }

    pub fn write_boolean(&mut self, b: bool) {
        self.buf.push(b as u8);
    }

    /// Precondition: x is a non-negative short.
    pub fn write_short_nat(&mut self, x: i16) {
        if x > 0x7f {
            self.write_short(x.wrapping_neg());
        } else {
            self.write_byte(x as u8);
        }
    }

    /// Precondition: x is a non-negative int.
    pub fn write_nat(&mut self, x: i32) {
        if x > 0x7fff {
            self.write_int(x.wrapping_neg());
        } else {
            self.write_short(x as i16);
        }
    }

    /// Precondition: x is a non-negative long.
    pub fn write_long_nat(&mut self, x: i64) {
        if x <= 0x7fffffff {
            self.write_int(x as i32);
        } else {
            self.write_long(x.wrapping_neg());
        }
    }

    /// `getOutputStream()`: the raw (uncompressed) byte sink.
    pub fn get_output_stream(&mut self) -> &mut Vec<u8> {
        &mut self.buf
    }

    /// `put(obj)`: the handle of an already written object, or -1 (and the
    /// object is registered under the next handle).
    fn put(&mut self, k: Key) -> i32 {
        if let Some(&i) = self.handles.get(&k) {
            return i;
        }
        self.handles.insert(k, self.size);
        self.size += 1;
        -1
    }

    /// `UniqueString.write(dos)`.
    fn write_unique_string(&mut self, s: IStr) {
        if self.wire {
            self.write_int(s.tok() as i32);
            self.write_int(-1);
            self.write_int(s.as_str().len() as i32);
            self.buf.extend_from_slice(s.as_str().as_bytes());
            return;
        }
        note_written(s);
        let bytes = java_low_bytes(s.as_str());
        self.write_int(s.tok() as i32);
        self.write_int(-1);
        self.write_int(bytes.len() as i32);
        self.buf.extend_from_slice(&bytes);
    }

    /// `value.write(vos)`.
    pub fn write_value(&mut self, v: &Value) -> io::Result<()> {
        match v {
            Value::Bool(b) => {
                self.write_byte(BOOLVALUE);
                self.write_boolean(*b);
            }
            Value::Int(i) => {
                self.write_byte(INTVALUE);
                self.write_int(*i);
            }
            Value::Str(s) => {
                let index = self.put(Key::Str(s.0 as *const IStrData as usize));
                if index == -1 {
                    self.write_byte(STRINGVALUE);
                    self.write_unique_string(*s);
                } else {
                    self.write_byte(DUMMYVALUE);
                    self.write_nat(index);
                }
            }
            Value::Model(m) if self.wire => {
                self.write_byte(MODELVALUE);
                self.write_unique_string(m.name);
            }
            Value::Model(_) => {
                self.write_byte(MODELVALUE);
                self.write_short(model_value_index(v));
            }
            Value::Interval(lo, hi) => {
                self.write_byte(INTERVALVALUE);
                self.write_int(*lo);
                self.write_int(*hi);
            }
            Value::Record(r) => {
                let index = self.put(Key::Ptr(VArc::as_ptr(r) as usize));
                if index != -1 {
                    return self.dummy(index);
                }
                self.keep.push(v.clone());
                self.write_byte(RECORDVALUE);
                let len = r.names.len() as i32;
                self.write_int(if r.is_normalized() { len } else { -len });
                for (n, x) in r.names.iter().zip(r.values.iter()) {
                    let index1 = self.put(Key::Name(n.0 as *const IStrData as usize));
                    if index1 == -1 {
                        self.write_byte(STRINGVALUE);
                        self.write_unique_string(*n);
                    } else {
                        self.write_byte(DUMMYVALUE);
                        self.write_nat(index1);
                    }
                    self.write_value(x)?;
                }
            }
            Value::Tuple(t) => {
                let index = self.put(Key::Ptr(VArc::as_ptr(t) as usize));
                if index != -1 {
                    return self.dummy(index);
                }
                self.keep.push(v.clone());
                self.write_byte(TUPLEVALUE);
                self.write_nat(t.len() as i32);
                for x in t.iter() {
                    self.write_value(x)?;
                }
            }
            Value::Set(s) => {
                let index = self.put(Key::Ptr(VArc::as_ptr(s) as usize));
                if index != -1 {
                    return self.dummy(index);
                }
                self.keep.push(v.clone());
                self.write_set(s, true)?;
            }
            Value::Fcn(f) => {
                let index = self.put(Key::Ptr(VArc::as_ptr(f) as usize));
                if index != -1 {
                    return self.dummy(index);
                }
                self.keep.push(v.clone());
                self.write_byte(FCNRCDVALUE);
                self.write_nat(f.values.len() as i32);
                match &f.domain {
                    FcnDomain::Interval(lo, hi) => {
                        self.write_byte(0);
                        self.write_int(*lo);
                        self.write_int(*hi);
                        for x in &f.values {
                            self.write_value(x)?;
                        }
                    }
                    FcnDomain::Values(d) => {
                        self.write_byte(1);
                        for (k, x) in d.iter().zip(f.values.iter()) {
                            self.write_value(k)?;
                            self.write_value(x)?;
                        }
                    }
                }
            }
            Value::Lazy(l) => {
                if let LazySet::Unnorm(elems) = &**l {
                    let index = self.put(Key::Ptr(crate::value::LazyVal::as_ptr(l) as usize));
                    if index != -1 {
                        return self.dummy(index);
                    }
                    self.keep.push(v.clone());
                    return self.write_set(elems, false);
                }
                // Distributed TLC sends states with Java serialization, which
                // keeps SubsetValue, SetOfFcnsValue, ... (and KSubsetValue)
                // as they are (only SetPredValue and FcnLambdaValue convert
                // themselves in writeObject).
                if self.wire && self.write_wire_lazy(v, l)? {
                    return Ok(());
                }
                // SetPredValue, SubsetValue, KSubsetValue (a SubsetValue),
                // ...: convertAndCache().write(vos) (the infinite sets cannot
                // be pickled).
                let picklable = !matches!(
                    &**l,
                    LazySet::Nat
                        | LazySet::Int
                        | LazySet::Real
                        | LazySet::StringSet
                        | LazySet::Seq(_)
                        | LazySet::Any
                );
                if !picklable {
                    return Err(cannot_pickle(v));
                }
                let key = Key::Ptr(crate::value::LazyVal::as_ptr(l) as usize);
                if let Some(&i) = self.handles.get(&key) {
                    return self.dummy(i);
                }
                let set = v
                    .convert_and_cache()
                    .map_err(|e| io::Error::other(e.into_msg()))?;
                let set = Value::Set(set);
                let index = self.size;
                self.keep.push(v.clone());
                self.write_value(&set)?;
                self.handles.insert(key, index);
            }
            Value::FcnLambda(f) => {
                // FcnLambdaValue.write: toFcnRcd().write(vos).
                let key = Key::Ptr(Arc::as_ptr(f) as *const () as usize);
                if let Some(&i) = self.handles.get(&key) {
                    return self.dummy(i);
                }
                self.keep.push(v.clone());
                let index = self.size;
                if let Some((keys, values)) = crate::value::unnormalized_fcn_parts(v) {
                    // An unnormalized FcnRcdValue.
                    self.put(key);
                    self.write_byte(FCNRCDVALUE);
                    self.write_nat(values.len() as i32);
                    self.write_byte(2);
                    for (k, x) in keys.iter().zip(values.iter()) {
                        self.write_value(k)?;
                        self.write_value(x)?;
                    }
                    return Ok(());
                }
                let fcn = v
                    .to_explicit_fcn()
                    .map_err(|e| io::Error::other(e.into_msg()))?;
                self.write_value(&fcn)?;
                self.handles.insert(key, index);
            }
            Value::Op(_) => return Err(cannot_pickle(v)),
        }
        Ok(())
    }

    fn write_set(&mut self, elems: &[Value], is_norm: bool) -> io::Result<()> {
        self.write_byte(SETENUMVALUE);
        let len = elems.len() as i32;
        self.write_int(if is_norm { len } else { -len });
        for x in elems {
            self.write_value(x)?;
        }
        Ok(())
    }

    fn dummy(&mut self, index: i32) -> io::Result<()> {
        self.write_byte(DUMMYVALUE);
        self.write_nat(index);
        Ok(())
    }

    /// Wire format only: a lazy set in its structural form (the tags of the
    /// Java classes, which `.vos` itself never writes), followed by whether
    /// it has been converted (Java serialization sends the `pset`/`fcnSet`/...
    /// cache with it). False if `l` is sent enumerated.
    fn write_wire_lazy(&mut self, v: &Value, l: &LazySet) -> io::Result<bool> {
        match l {
            LazySet::SetOfFcns(d, r) => {
                self.write_byte(SETOFFCNSVALUE);
                self.write_value(d)?;
                self.write_value(r)?;
            }
            LazySet::SetOfRcds(names, sets) => {
                self.write_byte(SETOFRCDSVALUE);
                self.write_int(names.len() as i32);
                for (n, v) in names.iter().zip(sets.iter()) {
                    self.write_unique_string(*n);
                    self.write_value(v)?;
                }
            }
            LazySet::SetOfTuples(sets) => {
                self.write_byte(SETOFTUPLESVALUE);
                self.write_int(sets.len() as i32);
                for v in sets {
                    self.write_value(v)?;
                }
            }
            LazySet::Subset(v) => {
                self.write_byte(SUBSETVALUE);
                self.write_value(v)?;
            }
            LazySet::Union(v) => {
                self.write_byte(UNIONVALUE);
                self.write_value(v)?;
            }
            LazySet::Cup(a, b) | LazySet::Cap(a, b) | LazySet::Diff(a, b) => {
                self.write_byte(match l {
                    LazySet::Cup(..) => SETCUPVALUE,
                    LazySet::Cap(..) => SETCAPVALUE,
                    _ => SETDIFFVALUE,
                });
                self.write_value(a)?;
                self.write_value(b)?;
            }
            LazySet::KSubset(k, v) => {
                self.write_byte(USERVALUE);
                self.write_int(*k);
                self.write_value(v)?;
            }
            _ => return Ok(false),
        }
        self.write_boolean(v.is_converted());
        Ok(true)
    }

    /// The bytes of the stream (compressed if requested).
    pub fn into_bytes(mut self) -> Vec<u8> {
        self.closed = true;
        let raw = std::mem::take(&mut self.buf);
        if self.compress {
            gzip::compress(&raw)
        } else {
            raw
        }
    }

    /// `close()`: flushes the stream to its file.
    pub fn close(mut self) -> io::Result<()> {
        self.flush_to_file()
    }

    fn flush_to_file(&mut self) -> io::Result<()> {
        if self.closed {
            return Ok(());
        }
        self.closed = true;
        let raw = std::mem::take(&mut self.buf);
        let bytes = if self.compress {
            gzip::compress(&raw)
        } else {
            raw
        };
        if let Some(p) = &self.path {
            std::fs::write(p, bytes)?;
        }
        Ok(())
    }
}

impl Drop for ValueOutputStream {
    fn drop(&mut self) {
        let _ = self.flush_to_file();
    }
}

fn cannot_pickle(v: &Value) -> io::Error {
    io::Error::other(format!(
        "ValueOutputStream: Can not pickle the value\n{}",
        crate::value::ppr(v)
    ))
}

// -------------------------------------------------------- ValueInputStream

#[derive(Clone)]
enum Handle {
    None,
    Val(Value),
    Name(IStr),
}

/// `tlc2.value.ValueInputStream`.
pub struct ValueInputStream {
    data: Vec<u8>,
    pos: usize,
    handles: Vec<Handle>,
    /// Distributed TLC's wire format (see [`ValueOutputStream::wire`]).
    wire: bool,
}

fn eof() -> io::Error {
    io::Error::new(io::ErrorKind::UnexpectedEof, "EOF")
}

impl ValueInputStream {
    /// `new ValueInputStream(file)` (compressed iff `TLCGlobals.useGZIP`).
    pub fn new(path: impl AsRef<Path>) -> io::Result<ValueInputStream> {
        Self::with_compress(path, use_gzip())
    }

    /// `new ValueInputStream(file, compressed)`.
    pub fn with_compress(path: impl AsRef<Path>, compressed: bool) -> io::Result<ValueInputStream> {
        let raw = std::fs::read(path)?;
        Self::from_bytes(raw, compressed)
    }

    /// A stream over the given (possibly gzip-compressed) bytes.
    pub fn from_bytes(raw: Vec<u8>, compressed: bool) -> io::Result<ValueInputStream> {
        let data = if compressed {
            gzip::decompress(&raw)?
        } else {
            raw
        };
        Ok(ValueInputStream {
            data,
            pos: 0,
            handles: Vec::new(),
            wire: false,
        })
    }

    /// A stream over bytes written by [`ValueOutputStream::wire`] (strings
    /// and model values are interned in this process).
    pub fn wire(data: Vec<u8>) -> ValueInputStream {
        ValueInputStream {
            data,
            pos: 0,
            handles: Vec::new(),
            wire: true,
        }
    }

    /// True iff all bytes were read.
    pub fn at_end(&self) -> bool {
        self.pos >= self.data.len()
    }

    fn take(&mut self, n: usize) -> io::Result<&[u8]> {
        if self.pos + n > self.data.len() {
            return Err(eof());
        }
        let s = &self.data[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    pub fn read_byte(&mut self) -> io::Result<i8> {
        Ok(self.take(1)?[0] as i8)
    }

    pub fn read_boolean(&mut self) -> io::Result<bool> {
        Ok(self.read_byte()? != 0)
    }

    pub fn read_short(&mut self) -> io::Result<i16> {
        let b = self.take(2)?;
        Ok(i16::from_be_bytes([b[0], b[1]]))
    }

    pub fn read_int(&mut self) -> io::Result<i32> {
        let b = self.take(4)?;
        Ok(i32::from_be_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub fn read_long(&mut self) -> io::Result<i64> {
        let b = self.take(8)?;
        let mut a = [0u8; 8];
        a.copy_from_slice(b);
        Ok(i64::from_be_bytes(a))
    }

    pub fn read_nat(&mut self) -> io::Result<i32> {
        let res = self.read_short()? as i32;
        if res >= 0 {
            return Ok(res);
        }
        let res = (res << 16) | (self.read_short()? as i32 & 0xFFFF);
        Ok(res.wrapping_neg())
    }

    pub fn read_short_nat(&mut self) -> io::Result<i16> {
        let res = self.read_byte()? as i16;
        if res >= 0 {
            return Ok(res);
        }
        Ok(((res << 8) | (self.read_byte()? as i16 & 0xFF)).wrapping_neg())
    }

    pub fn read_long_nat(&mut self) -> io::Result<i64> {
        let res = self.read_int()? as i64;
        if res >= 0 {
            return Ok(res);
        }
        let res = (res << 32) | (self.read_int()? as i64 & 0xFFFFFFFF);
        Ok(res.wrapping_neg())
    }

    /// `close()`.
    pub fn close(self) {}

    fn get_index(&mut self) -> usize {
        self.handles.push(Handle::None);
        self.handles.len() - 1
    }

    fn assign(&mut self, h: Handle, idx: usize) {
        self.handles[idx] = h;
    }

    fn handle(&self, idx: i32) -> io::Result<Handle> {
        self.handles
            .get(idx as usize)
            .cloned()
            .ok_or_else(|| io::Error::other(format!("bad value handle {}", idx)))
    }

    /// `UniqueString.read` (`external == false`) / `readExternal`.
    fn read_unique_string(&mut self, external: bool) -> io::Result<IStr> {
        let tok = self.read_int()?;
        let _loc = self.read_int()?;
        let slen = self.read_int()?;
        if slen < 0 {
            return Err(io::Error::other("negative string length"));
        }
        if self.wire {
            let b = self.take(slen as usize)?;
            let s = std::str::from_utf8(b).map_err(io::Error::other)?;
            return Ok(intern(s));
        }
        let b = self.take(slen as usize)?.to_vec();
        let s = java_chars_of_bytes(&b);
        Ok(if external {
            intern(&s)
        } else {
            unique_string_with_tok(s, tok)
        })
    }

    /// `read()`: a value written by this process (strings keep the
    /// writer's intern tokens).
    pub fn read(&mut self) -> io::Result<Value> {
        self.read_value(false)
    }

    /// `readExternal()`: a value from an external source (strings are
    /// re-interned).
    pub fn read_external(&mut self) -> io::Result<Value> {
        self.read_value(true)
    }

    /// Strings (and model values) read now carry this process's intern
    /// tokens rather than the writer's, so an order the writer recorded as
    /// normalized may not be sorted any more.
    #[inline]
    fn retokenized(&self, ext: bool) -> bool {
        ext || self.wire
    }

    fn read_value(&mut self, ext: bool) -> io::Result<Value> {
        let kind = self.read_byte()? as u8;
        match kind {
            BOOLVALUE => Ok(Value::Bool(self.read_boolean()?)),
            INTVALUE => Ok(Value::Int(self.read_int()?)),
            STRINGVALUE => {
                let s = self.read_unique_string(ext)?;
                let res = Value::Str(s);
                let index = self.get_index();
                self.assign(Handle::Val(res.clone()), index);
                Ok(res)
            }
            MODELVALUE if self.wire => {
                let name = self.read_unique_string(true)?;
                Ok(Value::model(name.as_str()))
            }
            MODELVALUE => model_value_at(self.read_short()?),
            INTERVALVALUE => {
                let lo = self.read_int()?;
                let hi = self.read_int()?;
                Ok(Value::Interval(lo, hi))
            }
            RECORDVALUE => {
                let index = self.get_index();
                let len = self.read_int()?.unsigned_abs() as usize;
                let mut names = Vec::with_capacity(len);
                let mut vals = Vec::with_capacity(len);
                for _ in 0..len {
                    let kind1 = self.read_byte()? as u8;
                    if kind1 == DUMMYVALUE {
                        let index1 = self.read_nat()?;
                        match self.handle(index1)? {
                            Handle::Name(n) => names.push(n),
                            Handle::Val(Value::Str(n)) => names.push(n),
                            _ => return Err(io::Error::other("bad field name handle")),
                        }
                    } else {
                        let index1 = self.get_index();
                        let n = self.read_unique_string(ext)?;
                        self.assign(Handle::Name(n), index1);
                        names.push(n);
                    }
                    vals.push(self.read_value(ext)?);
                }
                let res = Value::Record(VArc::new(Record::new(names, vals)));
                self.assign(Handle::Val(res.clone()), index);
                Ok(res)
            }
            FCNRCDVALUE => {
                let index = self.get_index();
                let len = self.read_nat()? as usize;
                let info = self.read_byte()?;
                let res = if info == 0 {
                    let lo = self.read_int()?;
                    let hi = self.read_int()?;
                    let mut vals = Vec::with_capacity(len);
                    for _ in 0..len {
                        vals.push(self.read_value(ext)?);
                    }
                    Value::Fcn(VArc::new(Fcn {
                        domain: FcnDomain::Interval(lo, hi),
                        values: vals,
                    }))
                } else {
                    let mut dom = Vec::with_capacity(len);
                    let mut vals = Vec::with_capacity(len);
                    for _ in 0..len {
                        dom.push(self.read_value(ext)?);
                        vals.push(self.read_value(ext)?);
                    }
                    if info == 1 && (!self.retokenized(ext) || strictly_sorted(&dom)) {
                        Value::Fcn(VArc::new(Fcn {
                            domain: FcnDomain::Values(VArc::new(dom)),
                            values: vals,
                        }))
                    } else {
                        Value::fcn_unnormalized(dom, vals)
                    }
                };
                self.assign(Handle::Val(res.clone()), index);
                Ok(res)
            }
            SETENUMVALUE => {
                let index = self.get_index();
                let n = self.read_int()?;
                let len = n.unsigned_abs() as usize;
                let mut elems = Vec::with_capacity(len);
                for _ in 0..len {
                    elems.push(self.read_value(ext)?);
                }
                // `SetEnumValue.createFromExternal` trusts the writer's isNorm,
                // but re-interned strings (and model values) order by this
                // process's tokens, so the writer's order need not be sorted
                // here. A `Value::Set` must be sorted (merge-based \cap, \cup,
                // \, member, fingerprints rely on it), hence re-check.
                let norm = n >= 0 && (!self.retokenized(ext) || strictly_sorted(&elems));
                let res = Value::set_enum(elems, norm);
                self.assign(Handle::Val(res.clone()), index);
                Ok(res)
            }
            TUPLEVALUE => {
                let index = self.get_index();
                let len = self.read_nat()? as usize;
                let mut elems = Vec::with_capacity(len);
                for _ in 0..len {
                    elems.push(self.read_value(ext)?);
                }
                let res = Value::tuple(elems);
                self.assign(Handle::Val(res.clone()), index);
                Ok(res)
            }
            SETOFFCNSVALUE | SUBSETVALUE | UNIONVALUE | SETCUPVALUE | SETCAPVALUE
            | SETDIFFVALUE | SETOFTUPLESVALUE | SETOFRCDSVALUE | USERVALUE
                if self.wire =>
            {
                let l = match kind {
                    SETOFFCNSVALUE => {
                        LazySet::SetOfFcns(self.read_value(ext)?, self.read_value(ext)?)
                    }
                    SUBSETVALUE => LazySet::Subset(self.read_value(ext)?),
                    UNIONVALUE => LazySet::Union(self.read_value(ext)?),
                    SETCUPVALUE => LazySet::Cup(self.read_value(ext)?, self.read_value(ext)?),
                    SETCAPVALUE => LazySet::Cap(self.read_value(ext)?, self.read_value(ext)?),
                    SETDIFFVALUE => LazySet::Diff(self.read_value(ext)?, self.read_value(ext)?),
                    SETOFTUPLESVALUE => {
                        let n = self.read_int()?.max(0) as usize;
                        let mut sets = Vec::with_capacity(n);
                        for _ in 0..n {
                            sets.push(self.read_value(ext)?);
                        }
                        LazySet::SetOfTuples(sets)
                    }
                    SETOFRCDSVALUE => {
                        let n = self.read_int()?.max(0) as usize;
                        let mut names = Vec::with_capacity(n);
                        let mut sets = Vec::with_capacity(n);
                        for _ in 0..n {
                            names.push(self.read_unique_string(true)?);
                            sets.push(self.read_value(ext)?);
                        }
                        LazySet::SetOfRcds(names, sets)
                    }
                    _ => {
                        let k = self.read_int()?;
                        LazySet::KSubset(k, self.read_value(ext)?)
                    }
                };
                let v = Value::lazy(l);
                if self.read_boolean()? {
                    // It arrives with its cache, like a deserialized
                    // SubsetValue with its `pset`.
                    let _ = v.convert_and_cache();
                }
                Ok(v)
            }
            DUMMYVALUE => {
                let idx = self.read_nat()?;
                match self.handle(idx)? {
                    Handle::Val(v) => Ok(v),
                    Handle::Name(n) => Ok(Value::Str(n)),
                    Handle::None => Err(io::Error::other("unassigned value handle")),
                }
            }
            _ => Err(io::Error::other(format!(
                "ValueInputStream: Can not unpickle a value of kind {}",
                kind as i8
            ))),
        }
    }
}

impl Value {
    /// `value.write(vos)`.
    pub fn write(&self, vos: &mut ValueOutputStream) -> io::Result<()> {
        vos.write_value(self)
    }
}

// ------------------------------------------------------------------ gzip

/// Minimal gzip (RFC 1952) / deflate (RFC 1951) codec.
pub mod gzip {
    use std::io;

    fn crc32(data: &[u8]) -> u32 {
        static TABLE: std::sync::OnceLock<[u32; 256]> = std::sync::OnceLock::new();
        let t = TABLE.get_or_init(|| {
            let mut t = [0u32; 256];
            for (i, e) in t.iter_mut().enumerate() {
                let mut c = i as u32;
                for _ in 0..8 {
                    c = if c & 1 != 0 {
                        0xEDB88320 ^ (c >> 1)
                    } else {
                        c >> 1
                    };
                }
                *e = c;
            }
            t
        });
        let mut c = !0u32;
        for &b in data {
            c = t[((c ^ b as u32) & 0xff) as usize] ^ (c >> 8);
        }
        !c
    }

    const LEN_BASE: [u16; 29] = [
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
        131, 163, 195, 227, 258,
    ];
    const LEN_EXTRA: [u8; 29] = [
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
    ];
    const DIST_BASE: [u16; 30] = [
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
        2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
    ];
    const DIST_EXTRA: [u8; 30] = [
        0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12,
        13, 13,
    ];

    struct BitWriter {
        out: Vec<u8>,
        acc: u64,
        n: u32,
    }

    impl BitWriter {
        fn bits(&mut self, v: u32, n: u32) {
            self.acc |= (v as u64) << self.n;
            self.n += n;
            while self.n >= 8 {
                self.out.push(self.acc as u8);
                self.acc >>= 8;
                self.n -= 8;
            }
        }
        /// A Huffman code (MSB first).
        fn code(&mut self, code: u32, len: u32) {
            let mut r = 0;
            for i in 0..len {
                r |= ((code >> i) & 1) << (len - 1 - i);
            }
            self.bits(r, len);
        }
        fn finish(mut self) -> Vec<u8> {
            if self.n > 0 {
                self.out.push(self.acc as u8);
            }
            self.out
        }
    }

    fn fixed_lit(w: &mut BitWriter, sym: u32) {
        match sym {
            0..=143 => w.code(0x30 + sym, 8),
            144..=255 => w.code(0x190 + sym - 144, 9),
            256..=279 => w.code(sym - 256, 7),
            _ => w.code(0xC0 + sym - 280, 8),
        }
    }

    /// Deflate `data` as one final fixed-Huffman block (greedy LZ77).
    pub fn deflate(data: &[u8]) -> Vec<u8> {
        let mut w = BitWriter {
            out: Vec::new(),
            acc: 0,
            n: 0,
        };
        w.bits(1, 1); // BFINAL
        w.bits(1, 2); // BTYPE = fixed
        const WINDOW: usize = 32768;
        let mut head: std::collections::HashMap<[u8; 3], usize> = std::collections::HashMap::new();
        let mut prev: Vec<usize> = vec![usize::MAX; data.len()];
        let mut i = 0;
        let insert = |head: &mut std::collections::HashMap<[u8; 3], usize>,
                      prev: &mut Vec<usize>,
                      j: usize| {
            if j + 3 <= data.len() {
                let k = [data[j], data[j + 1], data[j + 2]];
                if let Some(&p) = head.get(&k) {
                    prev[j] = p;
                }
                head.insert(k, j);
            }
        };
        while i < data.len() {
            let mut best_len = 0;
            let mut best_dist = 0;
            if i + 3 <= data.len() {
                let k = [data[i], data[i + 1], data[i + 2]];
                let mut cand = head.get(&k).copied();
                let mut chain = 0;
                while let Some(p) = cand {
                    if i - p > WINDOW || chain > 64 {
                        break;
                    }
                    let max = (data.len() - i).min(258);
                    let mut l = 0;
                    while l < max && data[p + l] == data[i + l] {
                        l += 1;
                    }
                    if l > best_len {
                        best_len = l;
                        best_dist = i - p;
                        if l == max {
                            break;
                        }
                    }
                    chain += 1;
                    cand = if prev[p] == usize::MAX {
                        None
                    } else {
                        Some(prev[p])
                    };
                }
            }
            if best_len >= 3 {
                let li = LEN_BASE
                    .iter()
                    .rposition(|&b| b as usize <= best_len)
                    .unwrap();
                fixed_lit(&mut w, 257 + li as u32);
                w.bits(
                    (best_len - LEN_BASE[li] as usize) as u32,
                    LEN_EXTRA[li] as u32,
                );
                let di = DIST_BASE
                    .iter()
                    .rposition(|&b| b as usize <= best_dist)
                    .unwrap();
                w.code(di as u32, 5);
                w.bits(
                    (best_dist - DIST_BASE[di] as usize) as u32,
                    DIST_EXTRA[di] as u32,
                );
                for j in i..i + best_len {
                    insert(&mut head, &mut prev, j);
                }
                i += best_len;
            } else {
                fixed_lit(&mut w, data[i] as u32);
                insert(&mut head, &mut prev, i);
                i += 1;
            }
        }
        fixed_lit(&mut w, 256);
        w.finish()
    }

    /// `GZIPOutputStream`: a gzip member with Java's header.
    pub fn compress(data: &[u8]) -> Vec<u8> {
        let mut out = vec![0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 0xff];
        out.extend(deflate(data));
        out.extend_from_slice(&crc32(data).to_le_bytes());
        out.extend_from_slice(&(data.len() as u32).to_le_bytes());
        out
    }

    struct BitReader<'a> {
        data: &'a [u8],
        pos: usize,
        acc: u64,
        n: u32,
    }

    fn bad(msg: &str) -> io::Error {
        io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
    }

    impl BitReader<'_> {
        fn bits(&mut self, n: u32) -> io::Result<u32> {
            while self.n < n {
                let b = *self
                    .data
                    .get(self.pos)
                    .ok_or_else(|| bad("truncated deflate stream"))?;
                self.pos += 1;
                self.acc |= (b as u64) << self.n;
                self.n += 8;
            }
            let v = (self.acc & ((1u64 << n) - 1)) as u32;
            self.acc >>= n;
            self.n -= n;
            Ok(v)
        }
        fn align(&mut self) {
            let r = self.n % 8;
            self.acc >>= r;
            self.n -= r;
        }
    }

    /// Canonical Huffman decoding table: (counts per length, symbols).
    struct Huff {
        counts: [u16; 16],
        symbols: Vec<u16>,
    }

    impl Huff {
        fn new(lengths: &[u8]) -> Huff {
            let mut counts = [0u16; 16];
            for &l in lengths {
                counts[l as usize] += 1;
            }
            counts[0] = 0;
            let mut offs = [0u16; 16];
            for i in 1..16 {
                offs[i] = offs[i - 1] + counts[i - 1];
            }
            let mut symbols = vec![0u16; lengths.len()];
            for (s, &l) in lengths.iter().enumerate() {
                if l != 0 {
                    symbols[offs[l as usize] as usize] = s as u16;
                    offs[l as usize] += 1;
                }
            }
            Huff { counts, symbols }
        }
        fn decode(&self, r: &mut BitReader) -> io::Result<u16> {
            let (mut code, mut first, mut index) = (0i32, 0i32, 0i32);
            for len in 1..16 {
                code |= r.bits(1)? as i32;
                let count = self.counts[len] as i32;
                if code - count < first {
                    return Ok(self.symbols[(index + (code - first)) as usize]);
                }
                index += count;
                first += count;
                first <<= 1;
                code <<= 1;
            }
            Err(bad("invalid Huffman code"))
        }
    }

    /// Inflate a raw deflate stream; returns the data and the bytes consumed.
    pub fn inflate(data: &[u8]) -> io::Result<(Vec<u8>, usize)> {
        let mut r = BitReader {
            data,
            pos: 0,
            acc: 0,
            n: 0,
        };
        let mut out: Vec<u8> = Vec::new();
        loop {
            let last = r.bits(1)?;
            let typ = r.bits(2)?;
            match typ {
                0 => {
                    r.align();
                    let len = r.bits(16)?;
                    let nlen = r.bits(16)?;
                    if len != !nlen & 0xffff {
                        return Err(bad("bad stored block length"));
                    }
                    for _ in 0..len {
                        out.push(r.bits(8)? as u8);
                    }
                }
                1 | 2 => {
                    let (lit, dist) = if typ == 1 {
                        let mut l = [0u8; 288];
                        for (i, x) in l.iter_mut().enumerate() {
                            *x = match i {
                                0..=143 => 8,
                                144..=255 => 9,
                                256..=279 => 7,
                                _ => 8,
                            };
                        }
                        (Huff::new(&l), Huff::new(&[5u8; 30]))
                    } else {
                        let hlit = r.bits(5)? as usize + 257;
                        let hdist = r.bits(5)? as usize + 1;
                        let hclen = r.bits(4)? as usize + 4;
                        const ORDER: [usize; 19] = [
                            16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
                        ];
                        let mut cl = [0u8; 19];
                        for &o in ORDER.iter().take(hclen) {
                            cl[o] = r.bits(3)? as u8;
                        }
                        let clh = Huff::new(&cl);
                        let mut lengths = Vec::with_capacity(hlit + hdist);
                        while lengths.len() < hlit + hdist {
                            let sym = clh.decode(&mut r)?;
                            match sym {
                                0..=15 => lengths.push(sym as u8),
                                16 => {
                                    let p = *lengths.last().ok_or_else(|| bad("bad repeat"))?;
                                    for _ in 0..3 + r.bits(2)? {
                                        lengths.push(p);
                                    }
                                }
                                17 => {
                                    for _ in 0..3 + r.bits(3)? {
                                        lengths.push(0);
                                    }
                                }
                                _ => {
                                    for _ in 0..11 + r.bits(7)? {
                                        lengths.push(0);
                                    }
                                }
                            }
                        }
                        if lengths.len() > hlit + hdist {
                            return Err(bad("too many code lengths"));
                        }
                        (Huff::new(&lengths[..hlit]), Huff::new(&lengths[hlit..]))
                    };
                    loop {
                        let sym = lit.decode(&mut r)? as usize;
                        if sym < 256 {
                            out.push(sym as u8);
                        } else if sym == 256 {
                            break;
                        } else {
                            let li = sym - 257;
                            if li >= 29 {
                                return Err(bad("bad length code"));
                            }
                            let len =
                                LEN_BASE[li] as usize + r.bits(LEN_EXTRA[li] as u32)? as usize;
                            let di = dist.decode(&mut r)? as usize;
                            if di >= 30 {
                                return Err(bad("bad distance code"));
                            }
                            let d =
                                DIST_BASE[di] as usize + r.bits(DIST_EXTRA[di] as u32)? as usize;
                            if d > out.len() {
                                return Err(bad("distance too far back"));
                            }
                            let start = out.len() - d;
                            for k in 0..len {
                                out.push(out[start + k]);
                            }
                        }
                    }
                }
                _ => return Err(bad("invalid deflate block type")),
            }
            if last == 1 {
                break;
            }
        }
        r.align();
        // Bytes consumed: whole bytes read minus those still buffered.
        let consumed = r.pos - (r.n / 8) as usize;
        Ok((out, consumed))
    }

    /// `GZIPInputStream`: all members of a gzip stream.
    pub fn decompress(data: &[u8]) -> io::Result<Vec<u8>> {
        let mut out = Vec::new();
        let mut p = 0;
        loop {
            let h = data
                .get(p..p + 10)
                .ok_or_else(|| bad("Not in GZIP format"))?;
            if h[0] != 0x1f || h[1] != 0x8b {
                return Err(bad("Not in GZIP format"));
            }
            if h[2] != 8 {
                return Err(bad("Unsupported compression method"));
            }
            let flg = h[3];
            p += 10;
            if flg & 4 != 0 {
                let xlen = *data.get(p).ok_or_else(|| bad("truncated"))? as usize
                    | (*data.get(p + 1).ok_or_else(|| bad("truncated"))? as usize) << 8;
                p += 2 + xlen;
            }
            for bit in [8u8, 16] {
                if flg & bit != 0 {
                    while *data.get(p).ok_or_else(|| bad("truncated"))? != 0 {
                        p += 1;
                    }
                    p += 1;
                }
            }
            if flg & 2 != 0 {
                p += 2;
            }
            let (member, used) = inflate(data.get(p..).ok_or_else(|| bad("truncated"))?)?;
            p += used;
            let t = data
                .get(p..p + 8)
                .ok_or_else(|| bad("Unexpected end of ZLIB input stream"))?;
            let crc = u32::from_le_bytes([t[0], t[1], t[2], t[3]]);
            if crc != crc32(&member) {
                return Err(bad("Corrupt GZIP trailer"));
            }
            p += 8;
            out.extend(member);
            if p + 10 > data.len() || data[p] != 0x1f || data[p + 1] != 0x8b {
                break;
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// `SETENUMVALUE` with the writer's isNorm flag set, listing `first`
    /// then `second` (writer tokens 2 and 1: sorted for the writer).
    pub(crate) fn norm_string_set_bytes(first: &str, second: &str) -> Vec<u8> {
        let mut b = vec![SETENUMVALUE];
        b.extend(2i32.to_be_bytes());
        for (tok, s) in [(2i32, first), (1i32, second)] {
            b.push(STRINGVALUE);
            b.extend(tok.to_be_bytes());
            b.extend((-1i32).to_be_bytes());
            b.extend((s.len() as i32).to_be_bytes());
            b.extend(s.as_bytes());
        }
        b
    }

    /// `readExternal` re-interns strings, so a set the writer normalized
    /// under its own tokens is not trusted to be sorted here.
    #[test]
    fn external_string_set_with_stale_order_is_renormalized() {
        let lo = Value::Str(intern("vos_stale_order_lo"));
        let hi = Value::Str(intern("vos_stale_order_hi"));
        let bytes = norm_string_set_bytes("vos_stale_order_hi", "vos_stale_order_lo");
        let v = ValueInputStream::from_bytes(bytes, false)
            .unwrap()
            .read_external()
            .unwrap();
        assert!(!matches!(v, Value::Set(_)), "stale order trusted: {:?}", v);
        assert!(v.member(&lo).unwrap() && v.member(&hi).unwrap());
        let local = Value::set_from(vec![hi.clone(), lo.clone()]).unwrap();
        assert!(v.equals(&local).unwrap());
        // An order that is still sorted keeps the writer's flag.
        let bytes = norm_string_set_bytes("vos_stale_order_lo", "vos_stale_order_hi");
        let v = ValueInputStream::from_bytes(bytes, false)
            .unwrap()
            .read_external()
            .unwrap();
        assert!(matches!(v, Value::Set(_)));
        assert!(v.equals(&local).unwrap());
    }

    /// Same for a function whose domain the writer recorded as normalized.
    #[test]
    fn external_string_fcn_domain_with_stale_order_is_renormalized() {
        let lo = Value::Str(intern("vos_stale_fcn_lo"));
        let hi = Value::Str(intern("vos_stale_fcn_hi"));
        let mut b = vec![FCNRCDVALUE];
        b.extend(2i16.to_be_bytes()); // writeNat(len)
        b.push(1); // info: normalized domain
        for (tok, s, x) in [
            (2i32, "vos_stale_fcn_hi", 20),
            (1i32, "vos_stale_fcn_lo", 10),
        ] {
            b.push(STRINGVALUE);
            b.extend(tok.to_be_bytes());
            b.extend((-1i32).to_be_bytes());
            b.extend((s.len() as i32).to_be_bytes());
            b.extend(s.as_bytes());
            b.push(INTVALUE);
            b.extend((x as i32).to_be_bytes());
        }
        let f = ValueInputStream::from_bytes(b, false)
            .unwrap()
            .read_external()
            .unwrap();
        assert!(!matches!(f, Value::Fcn(_)), "stale domain trusted");
        assert!(f.apply(&lo).unwrap().equals(&Value::Int(10)).unwrap());
        assert!(f.apply(&hi).unwrap().equals(&Value::Int(20)).unwrap());
    }

    /// Java: `TLCGlobals.useGZIP = true; out.writeNat(Integer.MAX_VALUE);
    /// out.writeNat(0)` (bytes produced by tla2tools.jar).
    #[test]
    fn gzip_matches_java_for_small_streams() {
        let mut out = ValueOutputStream::in_memory(true);
        out.write_nat(i32::MAX);
        out.write_nat(0);
        let java: [u8; 26] = [
            0x1f, 0x8b, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0x6b, 0x60, 0x60, 0x60,
            0x64, 0x60, 0x00, 0x00, 0x4c, 0xdf, 0xb0, 0xae, 0x06, 0x00, 0x00, 0x00,
        ];
        assert_eq!(out.into_bytes(), java.to_vec());
    }

    #[test]
    fn gzip_round_trip() {
        let mut data = Vec::new();
        for i in 0..20000u32 {
            data.extend_from_slice(&(i % 251).to_be_bytes());
            data.extend_from_slice(b"abcabcabc");
        }
        let z = gzip::compress(&data);
        assert!(z.len() < data.len());
        assert_eq!(gzip::decompress(&z).unwrap(), data);
    }

    /// The layout of `<<r, r, s, 1..3, TRUE, {2, 1}>>` with
    /// `r = [b |-> 1, a |-> s]` (unnormalized) and `s = "a"`, as written by
    /// Java (modulo the intern tokens).
    #[test]
    fn value_layout_matches_java() {
        let (a, b) = (intern("a"), intern("b"));
        let s = Value::Str(a);
        let r = Value::Record(VArc::new(Record::new(
            vec![b, a],
            vec![Value::Int(1), s.clone()],
        )));
        let t = Value::tuple(vec![
            r.clone(),
            r,
            s,
            Value::Interval(1, 3),
            Value::Bool(true),
            Value::set_enum(vec![Value::Int(2), Value::Int(1)], false),
        ]);
        let mut out = ValueOutputStream::in_memory(false);
        t.write(&mut out).unwrap();
        let bytes = out.into_bytes();
        let tok = |s: IStr| (s.tok() as i32).to_be_bytes();
        let mut java: Vec<u8> = vec![TUPLEVALUE, 0, 6, RECORDVALUE, 0xff, 0xff, 0xff, 0xfe];
        java.push(STRINGVALUE);
        java.extend(tok(b));
        java.extend([
            0xff, 0xff, 0xff, 0xff, 0, 0, 0, 1, b'b', INTVALUE, 0, 0, 0, 1,
        ]);
        java.push(STRINGVALUE);
        java.extend(tok(a));
        java.extend([0xff, 0xff, 0xff, 0xff, 0, 0, 0, 1, b'a']);
        java.push(STRINGVALUE);
        java.extend(tok(a));
        java.extend([0xff, 0xff, 0xff, 0xff, 0, 0, 0, 1, b'a']);
        java.extend([DUMMYVALUE, 0, 1, DUMMYVALUE, 0, 4]);
        java.extend([INTERVALVALUE, 0, 0, 0, 1, 0, 0, 0, 3, BOOLVALUE, 1]);
        java.extend([SETENUMVALUE, 0xff, 0xff, 0xff, 0xfe, INTVALUE, 0, 0, 0, 2]);
        java.extend([INTVALUE, 0, 0, 0, 1]);
        assert_eq!(bytes, java);
        let mut input = ValueInputStream::from_bytes(bytes, false).unwrap();
        let back = input.read().unwrap();
        assert!(back.equals(&t).unwrap());
        assert_eq!(back.to_string(), t.to_string());
    }
}

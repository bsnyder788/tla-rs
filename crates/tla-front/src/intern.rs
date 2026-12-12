//! Global string interning, a port of `util.UniqueString`.
//!
//! TLC orders strings (and model values, record fields) by the order in which
//! they were first interned, *not* lexicographically, and a model value's
//! fingerprint is its token. The port interns the strings Java interns in
//! the same order, so that every string gets Java's token: the
//! configuration's model values and strings, the tables of strings Java's
//! class initializers intern ([`crate::intern_java`]), the token images in
//! SANY's tree-building order ([`crate::st::intern_tokens`]), the semantic
//! phase's strings (`crate::intern_string_literals`), and TLC's (see
//! docs/PORTING.md, "UniqueString tokens").

use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock, RwLock};

#[derive(Debug)]
pub struct IStrData {
    pub tok: u32,
    pub s: &'static str,
}

/// An interned string. Equality and ordering use the intern token.
#[derive(Clone, Copy)]
pub struct IStr(pub &'static IStrData);

impl IStr {
    #[inline]
    pub fn tok(self) -> u32 {
        self.0.tok
    }
    #[inline]
    pub fn as_str(self) -> &'static str {
        self.0.s
    }
}

impl PartialEq for IStr {
    /// Each string is interned once (one `IStrData`, one token), so equal strings are the
    /// same object: comparing the pointers needs no access to the data (whose token,
    /// for a string in a large set, is likely not in the cache).
    #[inline]
    fn eq(&self, o: &Self) -> bool {
        std::ptr::eq(self.0, o.0)
    }
}
impl Eq for IStr {}
impl PartialOrd for IStr {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for IStr {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        self.0.tok.cmp(&o.0.tok)
    }
}
impl std::hash::Hash for IStr {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.tok.hash(h)
    }
}
impl std::fmt::Debug for IStr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}#{}", self.0.s, self.0.tok)
    }
}
impl std::fmt::Display for IStr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0.s)
    }
}

struct Table {
    map: HashMap<&'static str, &'static IStrData>,
    next: u32,
}

fn table() -> &'static RwLock<Table> {
    static T: OnceLock<RwLock<Table>> = OnceLock::new();
    T.get_or_init(|| {
        // InternTable.create: `new UniqueString(str, ++tokenCnt)`, i.e. the
        // first token is 1.
        RwLock::new(Table {
            map: HashMap::new(),
            next: 1,
        })
    })
}

/// `UniqueString.setSource(InternRMI)`: where the tokens of new strings come
/// from. Distributed TLC's workers obtain them from the server so that every
/// process orders (and fingerprints) strings and model values identically.
pub type InternSource = Box<dyn Fn(&str) -> u32 + Send + Sync>;

static SOURCE: RwLock<Option<InternSource>> = RwLock::new(None);

/// Install (or remove) the source of the tokens of strings interned from now
/// on (`UniqueString.setSource`). Must be called before anything is interned.
pub fn set_source(src: Option<InternSource>) {
    *SOURCE.write().unwrap() = src;
}

/// Number of interned strings (including the port's private ones).
pub fn count() -> usize {
    table().read().unwrap().map.len()
}

pub fn intern(s: &str) -> IStr {
    if let Some(d) = table().read().unwrap().map.get(s) {
        if LOG_ALL.load(Relaxed) {
            log_hit(d);
        }
        return IStr(d);
    }
    let mut t = table().write().unwrap();
    if let Some(d) = t.map.get(s) {
        if LOG_ALL.load(Relaxed) {
            log_hit(d);
        }
        return IStr(d);
    }
    let tok = match SOURCE.read().unwrap().as_ref() {
        Some(src) => {
            let tok = src(s);
            t.next = t.next.max(tok + 1);
            tok
        }
        None => {
            t.next += 1;
            t.next - 1
        }
    };
    let leaked: &'static str = Box::leak(s.to_string().into_boxed_str());
    let d: &'static IStrData = Box::leak(Box::new(IStrData { tok, s: leaked }));
    t.map.insert(leaked, d);
    log_intern(tok, leaked);
    IStr(d)
}

/// Intern a string of the port's own (an internal sentinel) without using a
/// token of Java's sequence: its token counts down from `u32::MAX`, and it
/// is not logged.
pub fn intern_private(s: &str) -> IStr {
    let mut t = table().write().unwrap();
    if let Some(d) = t.map.get(s) {
        return IStr(d);
    }
    static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(u32::MAX);
    debug_assert!(NEXT.load(Relaxed) > PRIVATE_TOKENS);
    let tok = NEXT.fetch_sub(1, Relaxed);
    let leaked: &'static str = Box::leak(s.to_string().into_boxed_str());
    let d: &'static IStrData = Box::leak(Box::new(IStrData { tok, s: leaked }));
    t.map.insert(leaked, d);
    IStr(d)
}

/// Intern each string of `list` in order (a table of strings a Java class
/// initializer interns, see [`crate::intern_java`]).
pub fn intern_all(list: &[&str]) {
    for s in list {
        intern(s);
    }
}

/// `TLA_INTERN_ALL` is set: also log the lookups of strings already interned.
static LOG_ALL: AtomicBool = AtomicBool::new(false);

fn log_file() -> &'static Option<Mutex<std::fs::File>> {
    static LOG: OnceLock<Option<Mutex<std::fs::File>>> = OnceLock::new();
    LOG.get_or_init(|| {
        let path = std::env::var_os("TLA_INTERN_LOG")?;
        let f = std::fs::File::create(path).ok().map(Mutex::new);
        if f.is_some() && std::env::var_os("TLA_INTERN_ALL").is_some() {
            LOG_ALL.store(true, Relaxed);
        }
        f
    })
}

fn log_line(pre: &str, tok: u32, s: &str) {
    use std::io::Write;
    if let Some(f) = log_file() {
        let esc = s
            .replace('\\', "\\\\")
            .replace('\n', "\\n")
            .replace('\t', "\\t")
            .replace('\r', "\\r");
        let _ = writeln!(f.lock().unwrap(), "{pre}{tok}\t{esc}");
    }
}

/// `TLA_INTERN_LOG=<file>`: write every newly interned string with its token
/// (`token<TAB>string`, with `\`, newline, tab and CR escaped), the format of
/// the instrumented Java `InternTable` of `scripts/intern_tokens.py`, for
/// comparing the token assignment with Java's. With `TLA_INTERN_ALL` set, the
/// lookups of strings already interned are logged too (`=token<TAB>string`).
#[cold]
fn log_intern(tok: u32, s: &str) {
    if std::env::var("TLA_INTERN_BT")
        .map(|b| b == s)
        .unwrap_or(false)
    {
        eprintln!("{}", std::backtrace::Backtrace::force_capture());
    }
    log_line("", tok, s);
}

#[cold]
#[inline(never)]
fn log_hit(d: &IStrData) {
    log_line("=", d.tok, d.s);
}

/// Open the `TLA_INTERN_LOG` file now, so that `TLA_INTERN_ALL` takes effect
/// before the first string is interned.
pub fn init_log() {
    let _ = log_file();
}

/// The tokens of [`intern_private`] strings.
const PRIVATE_TOKENS: u32 = 1 << 31;

/// `InternTable.beginChkpt`: the token counter (`tokenCnt`) and every
/// interned string with its token (not the port's private ones), in the
/// order of Java's hash table (see [`java_table_order`]).
pub fn snapshot() -> (u32, Vec<(u32, &'static str)>) {
    let t = table().read().unwrap();
    let mut v: Vec<(u32, &'static str)> = t
        .map
        .values()
        .filter(|d| d.tok < PRIVATE_TOKENS)
        .map(|d| (d.tok, d.s))
        .collect();
    v.sort_unstable_by_key(|e| e.0);
    (t.next - 1, java_table_order(v))
}

/// `java.lang.String.hashCode` (over UTF-16 code units).
fn java_hash(s: &str) -> i32 {
    s.encode_utf16()
        .fold(0i32, |h, c| h.wrapping_mul(31).wrapping_add(c as i32))
}

/// The entries of Java's `InternTable` (open addressing with linear probing,
/// initially 1024 slots, grown to `2n + 1` slots when half full) in slot
/// order, the order `beginChkpt` writes them, for strings inserted in token
/// order. (Java grows the table when a lookup finds it half full: assumed
/// to have happened after the last insertion.)
fn java_table_order(entries: Vec<(u32, &'static str)>) -> Vec<(u32, &'static str)> {
    fn put(table: &mut [Option<(u32, &'static str)>], e: (u32, &'static str)) {
        let len = table.len();
        let mut loc = ((java_hash(e.1) & 0x7FFF_FFFF) as usize) % len;
        while table[loc].is_some() {
            loc = (loc + 1) % len;
        }
        table[loc] = Some(e);
    }
    fn grow(table: Vec<Option<(u32, &'static str)>>) -> Vec<Option<(u32, &'static str)>> {
        let mut new = vec![None; (2 * table.len() + 1).min(i32::MAX as usize)];
        for e in table.into_iter().flatten() {
            put(&mut new, e);
        }
        new
    }
    let mut table: Vec<Option<(u32, &'static str)>> = vec![None; 1024];
    let mut count = 0;
    for e in entries {
        if count >= table.len() / 2 {
            table = grow(table);
        }
        put(&mut table, e);
        count += 1;
    }
    if count >= table.len() / 2 {
        table = grow(table);
    }
    table.into_iter().flatten().collect()
}

/// `InternTable.recover`: enter the strings of a checkpoint with their
/// tokens and continue numbering after `token_cnt`. Java recovers the table
/// before anything else is interned; strings that are already interned keep
/// their token, and a token that is already taken by another string is not
/// reused (the string then gets a fresh token when it is next interned).
pub fn recover(token_cnt: u32, entries: &[(u32, String)]) {
    let mut t = table().write().unwrap();
    let mut used: std::collections::HashSet<u32> = t.map.values().map(|d| d.tok).collect();
    for (tok, s) in entries {
        if t.map.contains_key(s.as_str()) || *tok == 0 || used.contains(tok) {
            continue;
        }
        let leaked: &'static str = Box::leak(s.clone().into_boxed_str());
        let d: &'static IStrData = Box::leak(Box::new(IStrData {
            tok: *tok,
            s: leaked,
        }));
        used.insert(*tok);
        t.map.insert(leaked, d);
    }
    let max_used = used.iter().copied().max().unwrap_or(0);
    t.next = t.next.max(token_cnt.max(max_used) + 1);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Java's `vars.chkpt` of a checkpoint (checked in for the checkpoint
    /// tests of crates/tlc) lists the strings in the order of its hash
    /// table: [`java_table_order`] puts them in the same order.
    #[test]
    fn java_table_order_matches_vars_chkpt() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../tlc/tests/expected/checkpoint/java-diehard/vars.chkpt");
        let b = std::fs::read(&path).unwrap();
        let int = |i: usize| i32::from_be_bytes(b[i..i + 4].try_into().unwrap());
        let mut raw: Vec<(u32, &[u8])> = vec![];
        let mut i = 4;
        while i < b.len() {
            let len = int(i + 8) as usize;
            raw.push((int(i) as u32, &b[i + 12..i + 12 + len]));
            i += 12 + len;
        }
        assert!(raw.len() > 400);
        // `UniqueString.write` writes the low byte of each char. The
        // non-ASCII strings are operators of Java's tables, interned in the
        // tables' order: the k-th (by token) string with some low bytes is
        // the k-th table string with those low bytes (ASCII ones included).
        use crate::intern_java::*;
        let mut known: Vec<&'static str> = vec![];
        for s in [SANY_INIT, PARSER_INIT, ST_CONSTANTS, GENERATOR_INIT]
            .iter()
            .flat_map(|t| t.iter())
        {
            if !known.contains(s) {
                known.push(s);
            }
        }
        let low = |s: &str| s.encode_utf16().map(|c| c as u8).collect::<Vec<u8>>();
        let mut by_tok = raw.clone();
        by_tok.sort_unstable_by_key(|e| e.0);
        let mut real: HashMap<u32, &'static str> = HashMap::new();
        for (tok, bytes) in by_tok {
            let s: &'static str = match known.iter().position(|k| low(k) == bytes) {
                Some(p) => known.remove(p),
                None => Box::leak(
                    bytes
                        .iter()
                        .map(|&c| c as char)
                        .collect::<String>()
                        .into_boxed_str(),
                ),
            };
            real.insert(tok, s);
        }
        let entries: Vec<(u32, &'static str)> = raw.iter().map(|(t, _)| (*t, real[t])).collect();
        let mut sorted = entries.clone();
        sorted.sort_unstable_by_key(|e| e.0);
        assert_eq!(java_table_order(sorted), entries);
    }
}

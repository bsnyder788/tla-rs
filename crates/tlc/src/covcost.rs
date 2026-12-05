//! Secondary ("cost") counts of values (`-coverage`): a port of the
//! `Value.cm` cost models of `tlc2.value.impl`.
//!
//! TLC values remember the cost model (`CostModel`, a node of the coverage
//! tree) of the expression that created them, and their enumerators,
//! conversions (`toSetEnum`, `toFcnRcd`, ...) and normalizations add to its
//! secondary count. Rust values carry no cost model: a thread-local side
//! table maps a value's allocation to its cost model and to the state of
//! TLC's per-value caches that decide which enumerator TLC uses
//! (`SetOfFcnsValue.fcnSet`, `UnionValue.realSet`, `SetEnumValue.isNorm`,
//! `FcnLambdaValue.fcnRcd`). The functions below replay TLC's enumerations,
//! comparisons and conversions on Rust values only to count; they never
//! decide a result.
//!
//! Everything here is only reached with coverage enabled.

use crate::varc::VArc;
use crate::coverage::{self as cov, NONE};
use crate::value::{LazySet, VResult, Value};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Clone, Copy, Default)]
struct Flags {
    /// `fcnSet` / `realSet` / `pset` (lazy sets), `fcnRcd` (FcnLambdaValue).
    cached: bool,
    /// `SetEnumValue.isNorm` of an unnormalized set (`LazySet::Unnorm`).
    normalized: bool,
}

struct Info {
    /// Keeps the allocation alive, so that its address is not reused.
    keep: Value,
    cm: u32,
    flags: Flags,
    /// The value TLC keeps instead of this one (a lazy set that a state
    /// stores as is, where the state here holds its enumeration).
    java: Option<Value>,
}

struct Table {
    map: HashMap<usize, Info>,
    limit: usize,
}

const MIN_LIMIT: usize = 4096;

thread_local! {
    static T: RefCell<Table> = RefCell::new(Table { map: HashMap::new(), limit: MIN_LIMIT });
}

fn key(v: &Value) -> Option<usize> {
    Some(match v {
        Value::Set(a) | Value::Tuple(a) => VArc::as_ptr(a) as *const u8 as usize,
        Value::Lazy(l) => crate::value::LazyVal::as_ptr(l) as *const u8 as usize,
        Value::Record(r) => VArc::as_ptr(r) as *const u8 as usize,
        Value::Fcn(f) => VArc::as_ptr(f) as *const u8 as usize,
        Value::FcnLambda(f) => Arc::as_ptr(f) as *const u8 as usize,
        _ => return None,
    })
}

fn strong(v: &Value) -> usize {
    match v {
        Value::Set(a) | Value::Tuple(a) => VArc::strong_count(a),
        Value::Lazy(l) => crate::value::LazyVal::strong_count(l),
        Value::Record(r) => VArc::strong_count(r),
        Value::Fcn(f) => VArc::strong_count(f),
        Value::FcnLambda(f) => Arc::strong_count(f),
        _ => 0,
    }
}

fn with_entry<R>(v: &Value, f: impl FnOnce(&mut Info) -> R) -> Option<R> {
    let k = key(v)?;
    T.with(|t| {
        let mut t = t.borrow_mut();
        if !t.map.contains_key(&k) && t.map.len() >= t.limit {
            // Forget the values nothing else refers to any more.
            t.map.retain(|_, i| strong(&i.keep) > 1);
            t.limit = (t.map.len() * 2).max(MIN_LIMIT);
        }
        let e = t.map.entry(k).or_insert_with(|| Info {
            keep: v.clone(),
            cm: NONE,
            flags: Flags::default(),
            java: None,
        });
        Some(f(e))
    })
}

fn get<R>(v: &Value, f: impl FnOnce(&Info) -> R) -> Option<R> {
    let k = key(v)?;
    T.with(|t| t.borrow().map.get(&k).map(f))
}

/// `new XValue(..., cm)`: `v` was created by the expression whose wrapper is
/// `cm` (the first registration wins: a value keeps its cost model).
pub fn register(v: &Value, cm: u32) {
    if cm == NONE || key(v).is_none() {
        return;
    }
    with_entry(v, |i| {
        if i.cm == NONE {
            i.cm = cm;
        }
    });
}

/// `Value.getCostModel()`.
pub fn cm_of(v: &Value) -> u32 {
    get(v, |i| i.cm).unwrap_or(NONE)
}

fn flags(v: &Value) -> Flags {
    get(v, |i| i.flags).unwrap_or_default()
}

fn cached(v: &Value) -> bool {
    flags(v).cached
}

fn set_cached(v: &Value) {
    with_entry(v, |i| i.flags.cached = true);
}

/// Forget all values (`Value.cm` of values that TLC creates anew).
pub fn clear() {
    T.with(|t| {
        let mut t = t.borrow_mut();
        t.map.clear();
        t.limit = MIN_LIMIT;
    });
}

fn charge(cm: u32, n: u64) {
    cov::inc_secondary(cm, n);
}

fn lazy(v: &Value) -> Option<&LazySet> {
    match v {
        Value::Lazy(l) => Some(l),
        _ => None,
    }
}

/// A lazy set that caches its enumeration (`fcnSet`, `rcdSet`, `tupleSet`,
/// `realSet`) and counts its enumerations.
fn is_cached_kind(v: &Value) -> bool {
    matches!(
        lazy(v),
        Some(
            LazySet::SetOfFcns(..)
                | LazySet::SetOfRcds(..)
                | LazySet::SetOfTuples(_)
                | LazySet::Union(_)
        )
    )
}

/// The value TLC has for `v` (see `Info::java`).
fn java(v: &Value) -> Value {
    get(v, |i| i.java.clone())
        .flatten()
        .unwrap_or_else(|| v.clone())
}

// ------------------------------------------------------------ enumerators

/// A placeholder for the elements of enumerations whose elements only
/// matter by their number (functions of `[S -> T]`).
const ANY: Value = Value::Bool(true);

/// A TLC `ValueEnumeration` of a value, counting like TLC's.
pub struct JEnum {
    kind: JK,
}

enum JK {
    /// `SetEnumValue.Enumerator` (and `IntervalValue.Enumerator`): one count
    /// per `nextElement`.
    Elems {
        vals: VArc<Vec<Value>>,
        idx: usize,
        cm: u32,
    },
    /// Like `Elems` for elements that are not needed.
    Count { n: u64, idx: u64, cm: u32 },
    /// `SetOfFcnsValue.DomIVEnumerator` / `Enumerator`,
    /// `SetOfRcdsValue.Enumerator`, `SetOfTuplesValue.Enumerator`.
    Fcns {
        cm: u32,
        enums: Vec<JEnum>,
        zero: bool,
        done: bool,
    },
    /// `UnionValue.Enumerator`.
    Union {
        cm: u32,
        outer: Box<JEnum>,
        inner: Option<Box<JEnum>>,
        has: bool,
    },
    /// Any other enumeration (not counted).
    Plain { vals: Vec<Value>, idx: usize },
}

impl JEnum {
    /// `((Enumerable) v).elements()`.
    pub fn new(v: &Value) -> VResult<JEnum> {
        let kind = match v {
            Value::Set(a) => JK::Elems {
                vals: a.clone(),
                idx: 0,
                cm: cm_of(v),
            },
            Value::Interval(..) => JK::Count {
                n: v.set_size()? as u64,
                idx: 0,
                cm: NONE,
            },
            Value::Lazy(l) => match &**l {
                LazySet::Unnorm(_) => {
                    normalize(v)?;
                    JK::Elems {
                        vals: v.to_set_vec()?,
                        idx: 0,
                        cm: cm_of(v),
                    }
                }
                LazySet::SetOfFcns(d, r) => return fcns_enum(v, d, r),
                LazySet::SetOfRcds(_, comps) | LazySet::SetOfTuples(comps) => {
                    return prod_enum(v, comps)
                }
                LazySet::Union(s) => {
                    let cm = cm_of(v);
                    if cached(v) {
                        JK::Count {
                            n: v.set_size()? as u64,
                            idx: 0,
                            cm,
                        }
                    } else {
                        let mut outer = JEnum::new(s)?;
                        let (inner, has) = match outer.next()? {
                            Some(es) => (Some(Box::new(JEnum::new(&es)?)), true),
                            None => (None, false),
                        };
                        JK::Union {
                            cm,
                            outer: Box::new(outer),
                            inner,
                            has,
                        }
                    }
                }
                _ => JK::Plain {
                    vals: v.elements()?,
                    idx: 0,
                },
            },
            _ => JK::Plain {
                vals: vec![],
                idx: 0,
            },
        };
        Ok(JEnum { kind })
    }

    /// `elements(Ordering.NORMALIZED)`: `toSetEnum().normalize().elements()`.
    pub fn normalized(v: &Value) -> VResult<JEnum> {
        match v {
            Value::Lazy(_) if is_cached_kind(v) => {
                to_set_enum(v)?;
                Ok(JEnum {
                    kind: JK::Count {
                        n: v.set_size()? as u64,
                        idx: 0,
                        cm: cm_of(v),
                    },
                })
            }
            _ => JEnum::new(v),
        }
    }

    /// `nextElement()`.
    pub fn next(&mut self) -> VResult<Option<Value>> {
        match &mut self.kind {
            JK::Elems { vals, idx, cm } => {
                charge(*cm, 1);
                if *idx < vals.len() {
                    *idx += 1;
                    Ok(Some(vals[*idx - 1].clone()))
                } else {
                    Ok(None)
                }
            }
            JK::Count { n, idx, cm } => {
                charge(*cm, 1);
                if *idx < *n {
                    *idx += 1;
                    Ok(Some(ANY))
                } else {
                    Ok(None)
                }
            }
            JK::Fcns {
                cm,
                enums,
                zero,
                done,
            } => {
                if *done {
                    return Ok(None);
                }
                if *zero {
                    charge(*cm, 1);
                    *done = true;
                    return Ok(Some(ANY));
                }
                charge(*cm, enums.len() as u64);
                for i in (0..enums.len()).rev() {
                    if enums[i].next()?.is_some() {
                        break;
                    }
                    if i == 0 {
                        *done = true;
                        break;
                    }
                    enums[i].reset();
                    enums[i].next()?;
                }
                Ok(Some(ANY))
            }
            JK::Union { .. } => self.union_next(),
            JK::Plain { vals, idx } => {
                if *idx < vals.len() {
                    *idx += 1;
                    Ok(Some(vals[*idx - 1].clone()))
                } else {
                    Ok(None)
                }
            }
        }
    }

    fn union_next(&mut self) -> VResult<Option<Value>> {
        let JK::Union {
            cm,
            outer,
            inner,
            has,
        } = &mut self.kind
        else {
            return Ok(None);
        };
        if !*has {
            return Ok(None);
        }
        let cm = *cm;
        let mut val = match inner {
            Some(e) => e.next()?,
            None => None,
        };
        if val.is_none() {
            match outer.next()? {
                None => {
                    *has = false;
                    return Ok(None);
                }
                Some(es) => {
                    *inner = Some(Box::new(JEnum::new(&es)?));
                    val = self.union_next()?;
                }
            }
        }
        charge(cm, 1);
        Ok(val)
    }

    /// `reset()`.
    pub fn reset(&mut self) {
        match &mut self.kind {
            JK::Elems { idx, .. } | JK::Plain { idx, .. } => *idx = 0,
            JK::Count { idx, .. } => *idx = 0,
            JK::Fcns { enums, done, .. } => {
                if !enums.is_empty() {
                    for e in enums.iter_mut() {
                        e.reset();
                        let _ = e.next();
                    }
                    *done = false;
                }
            }
            JK::Union {
                outer, inner, has, ..
            } => {
                outer.reset();
                match outer.next() {
                    Ok(Some(es)) => {
                        *inner = JEnum::new(&es).ok().map(Box::new);
                        *has = true;
                    }
                    _ => {
                        *inner = None;
                        *has = false;
                    }
                }
            }
        }
    }

    /// Enumerate to the end; the number of elements.
    pub fn drain(&mut self) -> VResult<u64> {
        let mut n = 0;
        while self.next()?.is_some() {
            n += 1;
        }
        Ok(n)
    }
}

/// `SetOfRcdsValue.elements()` / `SetOfTuplesValue.elements()`.
fn prod_enum(v: &Value, comps: &[Value]) -> VResult<JEnum> {
    let cm = cm_of(v);
    if cached(v) {
        return Ok(JEnum {
            kind: JK::Count {
                n: v.set_size()? as u64,
                idx: 0,
                cm,
            },
        });
    }
    if v.is_empty_set()? {
        return Ok(JEnum {
            kind: JK::Count {
                n: 0,
                idx: 0,
                cm: NONE,
            },
        });
    }
    let mut enums = Vec::with_capacity(comps.len());
    let mut done = false;
    for c in comps {
        let mut e = JEnum::new(c)?;
        let first = e.next()?;
        enums.push(e);
        if first.is_none() {
            enums.clear();
            done = true;
            break;
        }
    }
    Ok(JEnum {
        kind: JK::Fcns {
            cm,
            enums,
            zero: false,
            done,
        },
    })
}

/// `SetOfFcnsValue.elements()`.
fn fcns_enum(v: &Value, d: &Value, r: &Value) -> VResult<JEnum> {
    let cm = cm_of(v);
    if cached(v) {
        // fcnSet.elements()
        return Ok(JEnum {
            kind: JK::Count {
                n: v.set_size()? as u64,
                idx: 0,
                cm,
            },
        });
    }
    if v.is_empty_set()? {
        // EMPTY_ENUMERATION
        return Ok(JEnum {
            kind: JK::Count {
                n: 0,
                idx: 0,
                cm: NONE,
            },
        });
    }
    let dn = match d {
        Value::Interval(..) => d.set_size()?,
        _ => {
            // Enumerator: domain.toSetEnum().normalize()
            to_set_enum(d)?;
            normalize(d)?;
            d.set_size()?
        }
    };
    let mut enums = Vec::with_capacity(dn);
    let mut done = false;
    for _ in 0..dn {
        let mut e = JEnum::new(r)?;
        let first = e.next()?;
        enums.push(e);
        if first.is_none() {
            enums.clear();
            done = true;
            break;
        }
    }
    Ok(JEnum {
        kind: JK::Fcns {
            cm,
            enums,
            zero: dn == 0,
            done,
        },
    })
}

// ------------------------------------------------------- conversions

/// `v.toSetEnum()` (a lazy set's enumeration is not cached).
pub fn to_set_enum(v: &Value) -> VResult<()> {
    if is_cached_kind(v) {
        if cached(v) {
            return Ok(());
        }
        let n = JEnum::new(v)?.drain()?;
        charge(cm_of(v), n);
    }
    Ok(())
}

/// `convertAndCache()` of the lazy sets that cache their enumeration.
pub fn convert_and_cache(v: &Value) -> VResult<()> {
    if is_cached_kind(v) {
        if cached(v) {
            return Ok(());
        }
        to_set_enum(v)?;
        set_cached(v);
    }
    Ok(())
}

/// `SetEnumValue.normalize()` of an unnormalized set: the binary insertion
/// sort of `ValueVec.sort` compares the elements (which converts lazy ones).
pub fn normalize(v: &Value) -> VResult<()> {
    let Some(LazySet::Unnorm(elems)) = lazy(v) else {
        return Ok(());
    };
    if flags(v).normalized {
        return Ok(());
    }
    with_entry(v, |i| i.flags.normalized = true);
    if !elems.iter().any(needs_compare) {
        return Ok(());
    }
    let mut sorted: Vec<usize> = vec![];
    for i in 0..elems.len() {
        if sorted.is_empty() {
            sorted.push(i);
            continue;
        }
        let (mut low, mut high) = (0usize, sorted.len());
        let mut cmp = Ordering::Equal;
        let mut idx = 0;
        while low < high {
            idx = low + ((high - low) >> 1);
            cmp = compare(&elems[i], &elems[sorted[idx]])?;
            match cmp {
                Ordering::Equal => break,
                Ordering::Less => high = idx,
                Ordering::Greater => low = idx + 1,
            }
        }
        if cmp != Ordering::Equal {
            let at = if cmp == Ordering::Less { idx } else { idx + 1 };
            sorted.insert(at, i);
        }
    }
    Ok(())
}

/// Comparing `v` can count (it is or contains a value with a cost model or a
/// lazy set).
fn needs_compare(v: &Value) -> bool {
    match v {
        Value::Lazy(_) => true,
        // (The elements of a set are rarely of different kinds.)
        Value::Set(a) => cm_of(v) != NONE || a.first().is_some_and(needs_compare),
        Value::Tuple(a) => cm_of(v) != NONE || a.iter().any(needs_compare),
        Value::Record(_) | Value::Fcn(_) | Value::FcnLambda(_) => true,
        _ => false,
    }
}

/// The Java class of `v` as a set: `SetEnumValue` (after `toSetEnum`).
fn is_set_enum(v: &Value) -> bool {
    matches!(v, Value::Set(_)) || matches!(lazy(v), Some(LazySet::Unnorm(_)))
}

/// `a.compareTo(b)`.
pub fn compare(a: &Value, b: &Value) -> VResult<Ordering> {
    match a {
        Value::Lazy(l) => match &**l {
            LazySet::SetOfFcns(..)
            | LazySet::SetOfRcds(..)
            | LazySet::SetOfTuples(_)
            | LazySet::Union(_) => {
                convert_and_cache(a)?;
                compare_sets(a, b)
            }
            LazySet::Unnorm(_) => compare_sets(a, b),
            _ => a.cmp_tlc(b),
        },
        Value::Set(_) => compare_sets(a, b),
        Value::Interval(..) if !matches!(b, Value::Interval(..)) && b.is_set() => {
            compare_sets(a, b)
        }
        Value::Tuple(x) => match b {
            Value::Tuple(y) => {
                let c = x.len().cmp(&y.len());
                if c != Ordering::Equal {
                    return Ok(c);
                }
                for (p, q) in x.iter().zip(y.iter()) {
                    let c = compare(p, q)?;
                    if c != Ordering::Equal {
                        return Ok(c);
                    }
                }
                Ok(Ordering::Equal)
            }
            _ => {
                to_tuple(b)?;
                a.cmp_tlc(b)
            }
        },
        Value::Fcn(_) => {
            to_fcn_rcd(b)?;
            a.cmp_tlc(b)
        }
        _ => a.cmp_tlc(b),
    }
}

/// `SetEnumValue.compareTo(b)` of the set `a`.
fn compare_sets(a: &Value, b: &Value) -> VResult<Ordering> {
    if !b.is_set() {
        return a.cmp_tlc(b);
    }
    to_set_enum(b)?;
    normalize(a)?;
    normalize(b)?;
    let (x, y) = (a.to_set_vec()?, b.to_set_vec()?);
    let c = x.len().cmp(&y.len());
    if c != Ordering::Equal {
        return Ok(c);
    }
    for (p, q) in x.iter().zip(y.iter()) {
        let c = compare(p, q)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

/// `v.toTuple()` of a function (`FcnRcdValue.toTuple`).
fn to_tuple(v: &Value) -> VResult<()> {
    if let Value::Fcn(f) = v {
        // FcnRcdValue.toTuple counts the elements of an explicit domain
        // 1..n (not of an interval domain, `intv`).
        if let crate::value::FcnDomain::Values(d) = &f.domain {
            if crate::value::is_one_to_n(d) {
                charge(cm_of(v), f.values.len() as u64);
            }
        }
    }
    Ok(())
}

/// `v.toFcnRcd()` of a tuple or record.
fn to_fcn_rcd(v: &Value) -> VResult<()> {
    match v {
        Value::Tuple(t) => charge(cm_of(v), t.len() as u64),
        Value::Record(r) => charge(cm_of(v), r.values.len() as u64),
        _ => {}
    }
    Ok(())
}

/// `a.equals(b)`; `a_fcn`: `a` is a `FcnRcdValue` in TLC (an element of a
/// set of functions) even if it is a tuple here.
fn equals_j(a: &Value, a_fcn: bool, b: &Value, b_fcn: bool) -> VResult<bool> {
    match a {
        Value::Lazy(l) => match &**l {
            LazySet::SetOfFcns(d1, r1) => {
                if let Some(LazySet::SetOfFcns(d2, r2)) = lazy(b) {
                    let (u1, u2) = (d1.is_empty_set()?, d2.is_empty_set()?);
                    if u1 || u2 {
                        return Ok(u1 == u2);
                    }
                    let (e1, e2) = (r1.is_empty_set()?, r2.is_empty_set()?);
                    if e1 || e2 {
                        return Ok(e1 == e2);
                    }
                    return Ok(equals_j(d1, false, d2, false)? && equals_j(r1, false, r2, false)?);
                }
                convert_and_cache(a)?;
                equal_sets(a, true, b)
            }
            LazySet::SetOfRcds(n1, c1) => {
                if let Some(LazySet::SetOfRcds(n2, c2)) = lazy(b) {
                    // SetOfRcdsValue.equals: the names, then the field sets.
                    if n1 != n2 || c1.len() != c2.len() {
                        return Ok(false);
                    }
                    for (p, q) in c1.iter().zip(c2.iter()) {
                        if !equals_j(p, false, q, false)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                convert_and_cache(a)?;
                equal_sets(a, false, b)
            }
            LazySet::SetOfTuples(c1) => {
                if let Some(LazySet::SetOfTuples(c2)) = lazy(b) {
                    if c1.len() != c2.len() {
                        return Ok(false);
                    }
                    for (p, q) in c1.iter().zip(c2.iter()) {
                        if !equals_j(p, false, q, false)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                convert_and_cache(a)?;
                equal_sets(a, false, b)
            }
            LazySet::Union(_) => {
                convert_and_cache(a)?;
                equal_sets(a, false, b)
            }
            LazySet::Unnorm(_) => equal_sets(a, false, b),
            _ => a.equals(b),
        },
        Value::Set(_) => equal_sets(a, false, b),
        Value::Interval(..) if !matches!(b, Value::Interval(..)) && b.is_set() => {
            equal_sets(a, false, b)
        }
        Value::Tuple(x) if !a_fcn => match b {
            Value::Tuple(y) => {
                if b_fcn {
                    // FcnRcdValue.toTuple
                    charge(cm_of(b), y.len() as u64);
                }
                if x.len() != y.len() {
                    return Ok(false);
                }
                for (p, q) in x.iter().zip(y.iter()) {
                    if !equals_j(p, false, q, false)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => {
                to_tuple(b)?;
                a.equals(b)
            }
        },
        Value::Tuple(x) => match b {
            // FcnRcdValue.equals: b.toFcnRcd()
            Value::Tuple(y) => {
                if !b_fcn {
                    charge(cm_of(b), y.len() as u64);
                }
                if x.len() != y.len() {
                    return Ok(false);
                }
                for (p, q) in x.iter().zip(y.iter()) {
                    if !equals_j(p, false, q, false)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => {
                to_fcn_rcd(b)?;
                a.equals(b)
            }
        },
        Value::Fcn(_) => {
            if !b_fcn {
                to_fcn_rcd(b)?;
            }
            a.equals(b)
        }
        _ => a.equals(b),
    }
}

/// `SetEnumValue.equals(b)` of the set `a` (`fcns`: its elements are
/// functions, the enumeration of a set of functions).
fn equal_sets(a: &Value, fcns: bool, b: &Value) -> VResult<bool> {
    if !b.is_set() {
        return a.equals(b);
    }
    to_set_enum(b)?;
    normalize(a)?;
    normalize(b)?;
    let b_fcns = matches!(lazy(b), Some(LazySet::SetOfFcns(..)));
    let (x, y) = (a.to_set_vec()?, b.to_set_vec()?);
    if x.len() != y.len() {
        return Ok(false);
    }
    for (p, q) in x.iter().zip(y.iter()) {
        if !equals_j(p, fcns, q, b_fcns)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `a.equals(b)` (OPCODE_eq / OPCODE_noteq): count only.
pub fn equals(a: &Value, b: &Value) {
    if !needs_compare(a) && !needs_compare(b) {
        return;
    }
    let _ = equals_j(&java(a), false, &java(b), false);
}

/// A state stores `explicit` for `v` (`v` itself for a lazy set, the
/// normalized set for an unnormalized one): TLC fingerprints the state
/// (`convertAndCache`, `normalize`) and keeps `v` itself.
pub fn state_value(v: &Value, explicit: &Value) {
    let _ = (|| -> VResult<()> {
        match lazy(v) {
            Some(LazySet::Unnorm(_)) => normalize(v)?,
            _ if is_cached_kind(v) => convert_and_cache(v)?,
            _ => return Ok(()),
        }
        if key(explicit).is_some() && key(explicit) != key(v) {
            with_entry(explicit, |i| i.java = Some(v.clone()));
        }
        Ok(())
    })();
}

// ------------------------------------------------------------ operations

/// `Enumerable.size()` (e.g. `Cardinality`).
pub fn size(v: &Value) {
    let _ = (|| -> VResult<()> {
        match lazy(v) {
            Some(LazySet::Unnorm(_)) => normalize(v),
            Some(LazySet::Union(_)) => convert_and_cache(v),
            _ => Ok(()),
        }
    })();
}

/// `TLCEval`'s `convert`: `v.toSetEnum()` (or `toFcnRcd()`); the result
/// keeps `v`'s cost model.
pub fn tlc_eval(v: &Value, res: &Value) {
    let _ = to_set_enum(v);
    let cm = cm_of(v);
    register(res, cm);
    if let Some(LazySet::Unnorm(_)) = lazy(res) {
        with_entry(res, |i| i.flags.normalized = true);
    }
}

/// `UnionValue.union(v)`: a `UnionValue` or a `SetEnumValue` with `v`'s cost
/// model.
pub fn union(arg: &Value, res: &Value) {
    register(res, cm_of(arg));
}

/// `SetEnumValue.cup(set)` / `IntervalValue.cup(set)` of a Reducible `a`:
/// the elements of a Reducible `set` are enumerated.
pub fn cup(a: &Value, b: &Value) {
    let _ = (|| -> VResult<()> {
        if a.set_size()? == 0 {
            return Ok(());
        }
        if is_set_enum(b) || matches!(b, Value::Interval(..)) {
            JEnum::new(b)?.drain()?;
        }
        Ok(())
    })();
}

/// `SubsetValue.member(v)`: `v`'s elements until one is not in `base`.
pub fn subset_member(base: &Value, v: &Value) {
    let _ = (|| -> VResult<()> {
        let mut e = JEnum::new(v)?;
        if !is_set_enum(v) {
            // The elements are not needed to count (or not counted).
            e.drain()?;
            return Ok(());
        }
        while let Some(x) = e.next()? {
            if !base.member(&x)? {
                break;
            }
        }
        Ok(())
    })();
}

/// The enumeration of the bounds of a `ContextEnumerator` (`\E`, `\A`,
/// `{e : x \in S}`), of which `consumed` contexts were taken.
pub fn context(sets: &[Value], consumed: u64) {
    let _ = (|| -> VResult<()> {
        let mut enums = Vec::with_capacity(sets.len());
        let mut done = false;
        for s in sets {
            let mut e = JEnum::normalized(s)?;
            let first = e.next()?;
            enums.push(e);
            if first.is_none() {
                done = true;
                break;
            }
        }
        let n = enums.len();
        for _ in 0..consumed {
            if done {
                break;
            }
            for i in 0..n {
                if enums[i].next()?.is_some() {
                    break;
                }
                if i == n - 1 {
                    done = true;
                    break;
                }
                enums[i].reset();
                enums[i].next()?;
            }
        }
        Ok(())
    })();
}

/// `calls` calls of `nextElement` on `v.elements()` (or
/// `elements(Ordering.NORMALIZED)`).
pub fn direct(v: &Value, normalized: bool, calls: u64) {
    let _ = (|| -> VResult<()> {
        let mut e = if normalized {
            JEnum::normalized(v)?
        } else {
            JEnum::new(v)?
        };
        for _ in 0..calls {
            if e.next()?.is_none() {
                break;
            }
        }
        Ok(())
    })();
}

/// `FcnLambdaValue.toFcnRcd()` of `f` (domain `dom`, cost model `cm`): the
/// domain is enumerated once and the function counts its size.
pub fn lambda_to_fcn(f: &Value, dom: &Value, cm: u32) {
    if cached(f) {
        return;
    }
    set_cached(f);
    let _ = (|| -> VResult<()> {
        let n = JEnum::new(dom)?.drain()?;
        charge(cm, n);
        Ok(())
    })();
}

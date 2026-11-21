//! Port of the random and ranked enumerations of `tlc2.value.impl.Enumerable`:
//! `Enumerable.elements(k)` (`EnumerableValue.SubsetEnumerator` and its
//! subclasses in IntervalValue, SetEnumValue, SubsetValue and
//! SetOfFcnsOrRcdsValue, `SetOfFcnsOrRcdsValue.BigIntegerSubsetEnumerator`,
//! `SubsetValue.CoinTossingSubsetEnumerator`), `getRandomSubset(k)`,
//! `needBigInteger()`, `elements(Ordering.RANDOMIZED)`, and SubsetValue's
//! `kElements`, `numberOfKElements`, `elementsNormalized`, `getUnrank` and
//! `getRandomSetOfSubsets`.
//!
//! All randomness comes from `RandomEnumerableValues.get()` (the generator in
//! `modules.rs`, seeded with TLC's `-seed`), so the sequences are Java's.

use crate::varc::VArc;
use crate::ksubset::{big_choose, BigNat};
use crate::modules::{next_prime, optimal_m_and_a, with_rng};
use crate::value::*;
use std::collections::BTreeMap;

/// `RandomEnumerableValues.setSeed(seed)`.
pub fn set_seed(seed: i64) {
    crate::modules::set_random_seed(seed);
}

/// `EnumerableValue.computeOptimalMandA(size)`: `{m, a}`.
pub fn compute_optimal_m_and_a(size: i32) -> [i64; 2] {
    let (m, a) = optimal_m_and_a(size);
    [m, a]
}

/// `java.lang.IllegalArgumentException` (as an [`EvalError`]).
fn illegal_argument(msg: String) -> EvalError {
    EvalError::new(msg)
}

// ------------------------------------------------------ SubsetEnumerator

/// The index generator of `EnumerableValue.SubsetEnumerator`: k pseudo-random
/// distinct indices in `[0, n)` from a full-period linear congruential
/// generator with a random seed and a random prime increment.
#[derive(Clone, Debug)]
pub struct SubsetEnumerator {
    n: i32,
    k: i32,
    i: i32,
    index: i64,
    a: i64,
    m: i64,
    c: i64,
}

impl SubsetEnumerator {
    pub fn new(k: i32, n: i32) -> SubsetEnumerator {
        if n <= 0 {
            // For n < 1, hasNext is always going to return false.
            return SubsetEnumerator {
                n: 0,
                k: 0,
                i: 0,
                index: 0,
                a: 0,
                m: 0,
                c: 0,
            };
        }
        let (m, a) = optimal_m_and_a(n);
        let (index, c) = with_rng(|r| {
            let index = r.next_int_bound(n) as i64;
            (index, next_prime(r))
        });
        SubsetEnumerator {
            n,
            k,
            i: 0,
            index,
            a,
            m,
            c,
        }
    }

    /// The number of indices this enumerator yields.
    pub fn k(&self) -> i32 {
        self.k
    }

    pub fn n(&self) -> i32 {
        self.n
    }

    pub fn reset(&mut self) {
        self.i = 0;
    }

    pub fn has_next(&self) -> bool {
        self.i < self.k
    }

    /// A random (uniformly distributed) index in `[0, n)`.
    pub fn next_index(&mut self) -> i32 {
        if self.n <= 0 {
            self.i += 1;
            return 0;
        }
        loop {
            self.index = (self.a * self.index + self.c) % self.m;
            if self.index < self.n as i64 {
                break;
            }
        }
        self.i += 1;
        self.index as i32
    }
}

// ---------------------------------------------------------------- Product

#[derive(Clone, Debug)]
enum ProductKind {
    /// `[S -> T]`: `new FcnRcdValue(domSet.elems, values, true)`.
    Fcn(VArc<Vec<Value>>),
    /// `[h_1: S_1, ...]`: `new RecordValue(names, fields, false)`.
    Rcd(Vec<IStr>),
    /// `S_1 \X ...`: `new TupleValue(components)`.
    Tuple,
}

/// `SetOfFcnsOrRcdsValue.Product`: the constituent sets (one digit of a
/// mixed-radix index each) and how one value per constituent makes up an
/// element.
#[derive(Clone, Debug)]
struct Product {
    constituents: Vec<VArc<Vec<Value>>>,
    kind: ProductKind,
}

impl Product {
    fn of(v: &Value) -> VResult<Option<Product>> {
        let Value::Lazy(l) = v else { return Ok(None) };
        Ok(Some(match &**l {
            LazySet::SetOfFcns(d, r) => {
                let dom = d.to_set_vec()?;
                let rng = r.to_set_vec()?;
                Product {
                    constituents: vec![rng; dom.len()],
                    kind: ProductKind::Fcn(dom),
                }
            }
            LazySet::SetOfRcds(names, vals) => Product {
                constituents: vals
                    .iter()
                    .map(|x| x.to_set_vec())
                    .collect::<VResult<_>>()?,
                kind: ProductKind::Rcd(names.clone()),
            },
            LazySet::SetOfTuples(sets) => Product {
                constituents: sets
                    .iter()
                    .map(|x| x.to_set_vec())
                    .collect::<VResult<_>>()?,
                kind: ProductKind::Tuple,
            },
            _ => return Ok(None),
        }))
    }

    fn element_of(&self, values: Vec<Value>) -> Value {
        match &self.kind {
            ProductKind::Fcn(dom) => make_fcn_sorted_domain(dom.clone(), values),
            ProductKind::Rcd(names) => Value::Record(VArc::new(Record::new(names.clone(), values))),
            ProductKind::Tuple => Value::tuple(values),
        }
    }
}

/// `SetOfFcnsOrRcdsValue.needBigInteger()` (SetOfFcnsValue, SetOfRcdsValue,
/// SetOfTuplesValue): whether the cardinality exceeds the int range.
pub fn need_big_integer(v: &Value) -> VResult<bool> {
    let Value::Lazy(l) = v else {
        return Err(EvalError::new(format!(
            "needBigInteger() is not defined for {}",
            ppr(v)
        )));
    };
    let out_of_int = |sz: i64| sz < i32::MIN as i64 || sz > i32::MAX as i64;
    match &**l {
        LazySet::SetOfFcns(d, r) => {
            if d.is_empty_set()? || r.is_empty_set()? {
                return Ok(false);
            }
            if r.set_size()? == 1 {
                return Ok(false);
            }
            let rsz = r.set_size()? as i64;
            let dsz = d.set_size()?;
            let mut sz: i64 = 1;
            for _ in 0..dsz {
                sz = sz.wrapping_mul(rsz);
                if out_of_int(sz) {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        LazySet::SetOfRcds(_, ss) | LazySet::SetOfTuples(ss) => {
            if v.is_empty_set()? {
                return Ok(false);
            }
            let mut sz: i64 = 1;
            for s in ss {
                sz = sz.wrapping_mul(s.set_size()? as i64);
                if out_of_int(sz) {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Err(EvalError::new(format!(
            "needBigInteger() is not defined for {}",
            ppr(v)
        ))),
    }
}

// ------------------------------------------------------- ValueEnumeration

#[derive(Clone, Debug)]
enum Source {
    /// The elements are indexed directly (generic EnumerableValue,
    /// SetEnumValue).
    Values(VArc<Vec<Value>>),
    /// `IntervalValue`: `low + index`.
    Interval(i32),
    /// `SubsetValue.SubsetEnumerator`: the bits of the index select elements
    /// of the (normalized) base set.
    PowerSet(VArc<Vec<Value>>),
    /// `SetOfFcnsOrRcdsValue.SubsetEnumerator`: the index read in the mixed
    /// radix of the constituents' cardinalities.
    Product(Product, Vec<i64>),
    /// A `SubsetEnumerator` whose `nextElement` yields nothing (the
    /// `DummyValue` of EnumerableValueTest).
    Nothing,
}

#[derive(Clone, Debug)]
enum Inner {
    /// `EnumerableValue.EMPTY_ENUMERATION`.
    Empty,
    /// An enumeration of the given values in order (e.g.
    /// `SetEnumValue.EmptySet.elements()`).
    List(Vec<Value>, usize),
    /// `SubsetValue.emptyEnumeration()`: yields `{}` once.
    EmptySubset(bool),
    Subset(SubsetEnumerator, Source),
    BigInteger(BigIntegerEnum),
    CoinTossing(CoinTossing),
    KElement(KElement),
    RandomSubsetGenerator(VArc<Vec<Value>>, usize),
    Normalized(Normalized),
}

/// Java `ValueEnumeration` (the enumerators of this module).
#[derive(Clone, Debug)]
pub struct ValueEnumeration {
    inner: Inner,
}

impl ValueEnumeration {
    fn new(inner: Inner) -> ValueEnumeration {
        ValueEnumeration { inner }
    }

    /// An enumeration of the given values (Java `Enumerable.elements()` of an
    /// already enumerated set).
    pub fn of_values(v: Vec<Value>) -> ValueEnumeration {
        ValueEnumeration::new(Inner::List(v, 0))
    }

    /// `new EnumerableValue.SubsetEnumerator(k, n)` whose `nextElement`
    /// returns `null` (only the index generator is used).
    pub fn dummy_subset_enumerator(k: i32, n: i32) -> ValueEnumeration {
        ValueEnumeration::new(Inner::Subset(SubsetEnumerator::new(k, n), Source::Nothing))
    }

    /// `nextElement()` (`None` for Java's `null`).
    pub fn next_element(&mut self) -> Option<Value> {
        match &mut self.inner {
            Inner::Empty => None,
            Inner::List(v, i) => {
                let r = v.get(*i).cloned();
                if r.is_some() {
                    *i += 1;
                }
                r
            }
            Inner::EmptySubset(done) => {
                if *done {
                    return None;
                }
                *done = true;
                Some(Value::empty_set())
            }
            Inner::Subset(e, src) => {
                if !e.has_next() {
                    return None;
                }
                match src {
                    Source::Nothing => None,
                    _ => {
                        let idx = e.next_index();
                        Some(source_element(src, idx))
                    }
                }
            }
            Inner::BigInteger(b) => b.next_element(),
            Inner::CoinTossing(c) => c.next_element(),
            Inner::KElement(k) => k.next_element(),
            Inner::RandomSubsetGenerator(s, k) => Some(random_subset_generator_next(s, *k)),
            Inner::Normalized(n) => n.next_element(),
        }
    }

    /// `reset()`.
    pub fn reset(&mut self) {
        match &mut self.inner {
            Inner::Empty | Inner::RandomSubsetGenerator(..) => {}
            Inner::List(_, i) => *i = 0,
            Inner::EmptySubset(done) => *done = false,
            Inner::Subset(e, _) => e.reset(),
            Inner::BigInteger(b) => b.i = 0,
            Inner::CoinTossing(c) => c.i = 0,
            Inner::KElement(k) => k.reset(),
            Inner::Normalized(n) => n.reset(0),
        }
    }

    /// `ValueEnumeration.all()`: the remaining elements.
    pub fn all(&mut self) -> Vec<Value> {
        let mut out = vec![];
        while let Some(v) = self.next_element() {
            out.push(v);
        }
        out
    }

    /// `instanceof EnumerableValue.SubsetEnumerator`.
    pub fn is_subset_enumerator(&self) -> bool {
        matches!(self.inner, Inner::Subset(..))
    }

    /// `instanceof SetOfFcnsOrRcdsValue.SubsetEnumerator`.
    pub fn is_product_subset_enumerator(&self) -> bool {
        matches!(self.inner, Inner::Subset(_, Source::Product(..)))
    }

    /// `instanceof SetOfFcnsOrRcdsValue.BigIntegerSubsetEnumerator`.
    pub fn is_big_integer_subset_enumerator(&self) -> bool {
        matches!(self.inner, Inner::BigInteger(_))
    }

    /// `instanceof SubsetValue.CoinTossingSubsetEnumerator`.
    pub fn is_coin_tossing_subset_enumerator(&self) -> bool {
        matches!(self.inner, Inner::CoinTossing(_))
    }

    /// `instanceof SubsetValue.KElementEnumerator`.
    pub fn is_k_element_enumerator(&self) -> bool {
        matches!(self.inner, Inner::KElement(_))
    }

    /// `SubsetEnumerator.k` (the number of elements it yields).
    pub fn k(&self) -> Option<i32> {
        match &self.inner {
            Inner::Subset(e, _) => Some(e.k()),
            Inner::BigInteger(b) => Some(b.k),
            _ => None,
        }
    }

    /// `CoinTossingSubsetEnumerator.getNumOfPicks()`.
    pub fn num_of_picks(&self) -> Option<i32> {
        match &self.inner {
            Inner::CoinTossing(c) => Some(c.num_of_picks),
            _ => None,
        }
    }

    /// `SubsetEnumerator.hasNext()`.
    pub fn has_next(&self) -> bool {
        match &self.inner {
            Inner::Subset(e, _) => e.has_next(),
            Inner::BigInteger(b) => b.i < b.k,
            Inner::CoinTossing(c) => c.i < c.num_of_picks,
            _ => false,
        }
    }

    /// `SubsetEnumerator.nextIndex()`.
    pub fn next_index(&mut self) -> Option<i32> {
        match &mut self.inner {
            Inner::Subset(e, _) => Some(e.next_index()),
            _ => None,
        }
    }

    /// `SetOfFcnsOrRcdsValue.SubsetEnumerator.elementAt(idx)` (also for the
    /// other subset enumerators: the element the index `idx` denotes).
    pub fn element_at(&self, idx: i32) -> Option<Value> {
        match &self.inner {
            Inner::Subset(_, Source::Nothing) => None,
            Inner::Subset(_, src) => Some(source_element(src, idx)),
            _ => None,
        }
    }

    /// `KElementEnumerator.sort()`: sorts the base elements (Rust sets are
    /// always sorted, so this is the identity).
    pub fn sort(mut self) -> ValueEnumeration {
        if let Inner::KElement(k) = &mut self.inner {
            let mut v = (*k.elems).clone();
            let _ = normalize(&mut v);
            k.elems = VArc::new(v);
        }
        self
    }
}

fn source_element(src: &Source, idx: i32) -> Value {
    match src {
        Source::Values(v) => v[idx as usize].clone(),
        Source::Interval(lo) => Value::Int(lo.wrapping_add(idx)),
        Source::PowerSet(elems) => {
            let mut bits = idx;
            let mut vals = Vec::with_capacity(bits.count_ones() as usize);
            let mut i = 0;
            while bits > 0 && i < elems.len() {
                if bits & 1 > 0 {
                    vals.push(elems[i].clone());
                }
                bits = ((bits as u32) >> 1) as i32;
                i += 1;
            }
            // new SetEnumValue(vals, false): the elements are in the order of
            // the normalized base set, i.e. sorted.
            Value::set_sorted(vals)
        }
        Source::Product(p, rescale) => {
            let values = p
                .constituents
                .iter()
                .zip(rescale.iter())
                .map(|(c, r)| c[((idx as i64 / r) % c.len() as i64) as usize].clone())
                .collect();
            p.element_of(values)
        }
        Source::Nothing => unreachable!(),
    }
}

/// `SetOfFcnsOrRcdsValue.BigIntegerSubsetEnumerator`: index_i = (x * i + a)
/// mod |S| with x = 2^63 - 25 and a random.
#[derive(Clone, Debug)]
struct BigIntegerEnum {
    x: i128,
    a: i128,
    k: i32,
    i: i32,
    product: Product,
    /// `rescaleBy` (`None`: exceeds u128, i.e. larger than any index).
    rescale: Vec<Option<u128>>,
    /// The cardinality (`None`: exceeds u128).
    sz: Option<u128>,
}

impl BigIntegerEnum {
    fn new(k: i32, product: Product) -> BigIntegerEnum {
        let a = with_rng(|r| r.next_long()).wrapping_abs() as i128;
        let x = (i64::MAX - 24) as i128;
        let mut rescale = vec![None; product.constituents.len()];
        let mut num: Option<u128> = Some(1);
        for j in (0..product.constituents.len()).rev() {
            rescale[j] = num;
            num = num.and_then(|n| n.checked_mul(product.constituents[j].len() as u128));
        }
        BigIntegerEnum {
            x,
            a,
            k,
            i: 0,
            product,
            rescale,
            sz: num,
        }
    }

    fn next_element(&mut self) -> Option<Value> {
        if self.i >= self.k {
            return None;
        }
        let v = self.x * self.i as i128 + self.a;
        self.i += 1;
        let idx: u128 = match self.sz {
            Some(sz) => v.rem_euclid(sz as i128) as u128,
            // |S| > 2^128 > v: the index is v itself (a = |Long.MIN_VALUE| is
            // the only negative case and has probability 2^-64).
            None => v.max(0) as u128,
        };
        let values = self
            .product
            .constituents
            .iter()
            .zip(self.rescale.iter())
            .map(|(c, r)| {
                let q = match r {
                    Some(r) => idx / r,
                    None => 0,
                };
                c[(q % c.len() as u128) as usize].clone()
            })
            .collect();
        Some(self.product.element_of(values))
    }
}

/// `SubsetValue.CoinTossingSubsetEnumerator`: each pick includes every
/// element of the base set with the given probability.
#[derive(Clone, Debug)]
struct CoinTossing {
    elems: VArc<Vec<Value>>,
    probability: f64,
    num_of_picks: i32,
    i: i32,
}

impl CoinTossing {
    fn next_element(&mut self) -> Option<Value> {
        if self.i >= self.num_of_picks {
            return None;
        }
        let mut vals = Vec::with_capacity(self.elems.len());
        for e in self.elems.iter() {
            if with_rng(|r| r.next_double()) < self.probability {
                vals.push(e.clone());
            }
        }
        self.i += 1;
        Some(Value::set_sorted(vals))
    }
}

/// `SubsetValue.KElementEnumerator`: the k-subsets in lexicographic order of
/// their indices into the normalized base set.
#[derive(Clone, Debug)]
struct KElement {
    elems: VArc<Vec<Value>>,
    num: i64,
    k: usize,
    indices: Vec<usize>,
    cnt: i64,
}

impl KElement {
    fn reset(&mut self) {
        for (i, x) in self.indices.iter_mut().enumerate() {
            *x = i;
        }
        self.cnt = 0;
    }

    fn next_indices(&mut self) {
        let n = self.elems.len();
        let k = self.k;
        let mut i = k as isize - 1;
        while i >= 0 && self.indices[i as usize] == n - k + i as usize {
            i -= 1;
        }
        if i < 0 {
            return;
        }
        let i = i as usize;
        self.indices[i] += 1;
        for j in i + 1..k {
            self.indices[j] = self.indices[j - 1] + 1;
        }
    }

    fn next_element(&mut self) -> Option<Value> {
        if self.cnt >= self.num {
            return None;
        }
        self.cnt += 1;
        let vals = self
            .indices
            .iter()
            .map(|&i| self.elems[i].clone())
            .collect();
        self.next_indices();
        Some(Value::set_sorted(vals))
    }
}

/// `SubsetValue.RandomSubsetGenerator.nextElement()`: selection sampling of k
/// out of n elements.
fn random_subset_generator_next(s: &VArc<Vec<Value>>, k: usize) -> Value {
    let n = s.len();
    let mut vec = Vec::with_capacity(k);
    for t in 0..n {
        let p = (k - vec.len()) as f64 / ((n - t) as f64);
        if with_rng(|r| r.next_double()) <= p {
            vec.push(s[t].clone());
        }
        if vec.len() == k {
            break;
        }
    }
    Value::set_sorted(vec)
}

/// `SubsetValue.elementsNormalized()`: all subsets ordered by cardinality,
/// then lexicographically.
#[derive(Clone, Debug)]
struct Normalized {
    elems: VArc<Vec<Value>>,
    k: usize,
    indices: Vec<usize>,
}

impl Normalized {
    fn reset(&mut self, k: usize) {
        self.k = k;
        let n = self.elems.len();
        if k > n {
            return;
        }
        for i in 0..k {
            self.indices[i] = i;
        }
    }

    fn next_element(&mut self) -> Option<Value> {
        let n = self.elems.len();
        let k = self.k;
        if k > n {
            return None;
        } else if k == 0 {
            self.reset(k + 1);
            return Some(Value::empty_set());
        }
        let mut vals = vec![Value::Bool(false); k];
        let mut i = k as isize - 1;
        for j in (0..k).rev() {
            vals[j] = self.elems[self.indices[j]].clone();
            if self.indices[j] + k - j == n {
                i = j as isize - 1;
            }
        }
        let result = Value::set_sorted(vals);
        if self.indices[0] == n - k {
            self.reset(k + 1);
            return Some(result);
        }
        let mut i = i as usize;
        self.indices[i] += 1;
        i += 1;
        while i < k {
            self.indices[i] = self.indices[i - 1] + 1;
            i += 1;
        }
        Some(result)
    }
}

// --------------------------------------------------------- elements(k)

fn not_enumerable(v: &Value) -> EvalError {
    EvalError::new(format!(
        "Attempted to enumerate a non-enumerable value:\n{}",
        ppr(v)
    ))
}

/// The base set S of `SUBSET S` / `kSubset(k, S)`.
fn subset_base(v: &Value) -> VResult<&Value> {
    match v {
        Value::Lazy(l) => match &**l {
            LazySet::Subset(s) | LazySet::KSubset(_, s) => Ok(s),
            _ => Err(EvalError::new(format!("{} is not a SubsetValue", ppr(v)))),
        },
        _ => Err(EvalError::new(format!("{} is not a SubsetValue", ppr(v)))),
    }
}

/// `SetEnumValue.elements(k)` of the normalized elements.
fn set_enum_elements_k(elems: VArc<Vec<Value>>, k: i32) -> ValueEnumeration {
    let e = SubsetEnumerator::new(k, elems.len() as i32);
    ValueEnumeration::new(Inner::Subset(e, Source::Values(elems)))
}

/// `Enumerable.elements(k)`: an enumeration of k (pseudo-)randomly chosen,
/// distinct elements of the set (at most |S|).
pub fn elements_k(v: &Value, k: i32) -> VResult<ValueEnumeration> {
    match v {
        Value::Interval(lo, _) => {
            let n = v.set_size()? as i32;
            Ok(ValueEnumeration::new(Inner::Subset(
                SubsetEnumerator::new(k, n),
                Source::Interval(*lo),
            )))
        }
        Value::Set(s) => Ok(set_enum_elements_k(s.clone(), k)),
        Value::Lazy(l) => match &**l {
            LazySet::Unnorm(_) => Ok(set_enum_elements_k(v.to_set_vec()?, k)),
            LazySet::Subset(s) | LazySet::KSubset(_, s) => {
                // SubsetValue.elements(k)
                let sz = s.set_size()?;
                if sz >= 31 || k > (1 << 16) {
                    return coin_tossing(s, k, 0.5);
                }
                let e = SubsetEnumerator::new(k, 1 << s.set_size()?);
                let elems = s.to_set_vec()?;
                Ok(ValueEnumeration::new(Inner::Subset(
                    e,
                    Source::PowerSet(elems),
                )))
            }
            LazySet::SetOfFcns(..) | LazySet::SetOfRcds(..) | LazySet::SetOfTuples(..) => {
                // SetOfFcnsOrRcdsValue.elements(k)
                if v.is_empty_set()? {
                    return Ok(ValueEnumeration::new(Inner::Empty));
                }
                if need_big_integer(v)? {
                    let p = Product::of(v)?.unwrap();
                    return Ok(ValueEnumeration::new(Inner::BigInteger(
                        BigIntegerEnum::new(k, p),
                    )));
                }
                let e = SubsetEnumerator::new(k, v.set_size()? as i32);
                let p = Product::of(v)?.unwrap();
                let mut rescale = vec![0i64; p.constituents.len()];
                let mut num: i64 = 1; // 1 to avoid div by zero in elementAt
                for i in (0..p.constituents.len()).rev() {
                    rescale[i] = num;
                    num = (num as i32).wrapping_mul(p.constituents[i].len() as i32) as i64;
                }
                Ok(ValueEnumeration::new(Inner::Subset(
                    e,
                    Source::Product(p, rescale),
                )))
            }
            LazySet::Nat
            | LazySet::Int
            | LazySet::Real
            | LazySet::StringSet
            | LazySet::Any
            | LazySet::Seq(_) => Err(not_enumerable(v)),
            _ => {
                // EnumerableValue.elements(k): all elements (`elements().all()`),
                // then k random ones. Java's UnionValue, SetCupValue, ... enumerate
                // their cached normalized set once `size()` (or a fingerprint,
                // comparison, ...) has cached it, and Rust's caches are
                // transparent, so the normalized enumeration is used.
                let values = v.to_set_vec()?;
                let n = v.set_size()? as i32;
                Ok(ValueEnumeration::new(Inner::Subset(
                    SubsetEnumerator::new(k, n),
                    Source::Values(values),
                )))
            }
        },
        _ => Err(not_enumerable(v)),
    }
}

/// `Enumerable.getRandomSubset(k)`: a set of k (pseudo-)randomly chosen
/// elements (at most |S|).
pub fn get_random_subset(v: &Value, k: i32) -> VResult<Value> {
    let mut e = match v {
        Value::Interval(..) | Value::Set(_) => elements_k(v, k)?,
        Value::Lazy(l) => match &**l {
            LazySet::Unnorm(_)
            | LazySet::SetOfFcns(..)
            | LazySet::SetOfRcds(..)
            | LazySet::SetOfTuples(..) => elements_k(v, k)?,
            // EnumerableValue.getRandomSubset: toSetEnum().getRandomSubset(k)
            _ if v.is_enumerable() => set_enum_elements_k(v.to_set_vec()?, k),
            _ => return Err(not_enumerable(v)),
        },
        _ => return Err(not_enumerable(v)),
    };
    // new SetEnumValue(vec, false)
    Value::set_from(e.all())
}

/// `Enumerable.elements(Ordering.RANDOMIZED)`.
pub fn elements_randomized(v: &Value) -> VResult<ValueEnumeration> {
    if let Value::Lazy(l) = v {
        match &**l {
            LazySet::KSubset(k, s) => {
                // KSubsetValue.elements(Ordering)
                if crate::ksubset::has_no_elements(*k, s)? {
                    // SetEnumValue.EmptySet.elements(RANDOMIZED)
                    return Ok(set_enum_elements_k(VArc::new(vec![]), 0));
                }
                // RandomSubsetGenerator(k)
                let elems = s.to_set_vec()?;
                let n = elems.len();
                if *k < 0 || *k as usize > n {
                    return Err(illegal_argument(format!("k={} and n={}", k, n)));
                }
                return Ok(ValueEnumeration::new(Inner::RandomSubsetGenerator(
                    elems,
                    *k as usize,
                )));
            }
            LazySet::Subset(_) => {
                // SubsetValue: ((SetEnumValue) toSetEnum()).elements(ordering)
                let elems = v.to_set_vec()?;
                let n = elems.len() as i32;
                return Ok(set_enum_elements_k(elems, n));
            }
            _ => {}
        }
    }
    // EnumerableValue / SetEnumValue: elements(size())
    let n = v.set_size()? as i32;
    elements_k(v, n)
}

fn coin_tossing(base: &Value, num_of_picks: i32, probability: f64) -> VResult<ValueEnumeration> {
    let elems = base.to_set_vec()?;
    Ok(ValueEnumeration::new(Inner::CoinTossing(CoinTossing {
        elems,
        probability,
        num_of_picks,
        i: 0,
    })))
}

// ------------------------------------------------------- SubsetValue API

/// `SubsetValue.elementsNormalized()`.
pub fn elements_normalized(subset: &Value) -> VResult<ValueEnumeration> {
    let s = subset_base(subset)?;
    let n = s.set_size()?;
    if n == 0 {
        return Ok(ValueEnumeration::new(Inner::EmptySubset(false)));
    }
    if !s.is_enumerable() {
        return Err(EvalError::new(format!(
            "Attempted to compute the value of an expression of form\nSUBSET S, but S is a non-enumerable value:\n{}",
            ppr(s)
        )));
    }
    let elems = s.to_set_vec()?;
    Ok(ValueEnumeration::new(Inner::Normalized(Normalized {
        elems,
        k: 0,
        indices: vec![0; n],
    })))
}

/// `SubsetValue.numberOfKElements(k)`: the number of k-subsets of S (0 for
/// k < 0 or k > |S|); an `IllegalArgumentException` if it exceeds a long.
pub fn number_of_k_elements(subset: &Value, k: i32) -> VResult<i64> {
    let s = subset_base(subset)?;
    let size = s.set_size()? as i64;
    let k = k as i64;
    if k < 0 || size < k {
        return Ok(0);
    }
    let count = big_choose(size, k.min(size - k));
    if count.bit_length() > 63 {
        return Err(illegal_argument(format!("k={} and n={}", k, size)));
    }
    Ok(count.to_u64().unwrap() as i64)
}

/// `SubsetValue.kElements(k)`: `[S]^k`, the k-element subsets of S.
pub fn k_elements(subset: &Value, k: i32) -> VResult<ValueEnumeration> {
    let s = subset_base(subset)?;
    if k < 0 {
        return Ok(ValueEnumeration::of_values(vec![]));
    }
    if k == 0 {
        return Ok(ValueEnumeration::new(Inner::EmptySubset(false)));
    }
    if (s.set_size()? as i64) < k as i64 {
        return Ok(ValueEnumeration::of_values(vec![]));
    }
    let count = number_of_k_elements(subset, k)?;
    if count > i32::MAX as i64 {
        return Err(illegal_argument("Subset too large.".into()));
    }
    let elems = s.to_set_vec()?;
    let mut e = KElement {
        elems,
        num: count,
        k: k as usize,
        indices: vec![0; k as usize],
        cnt: 0,
    };
    e.reset();
    Ok(ValueEnumeration::new(Inner::KElement(e)))
}

/// `SubsetValue.kSubset(k)`: `kElements(k).asSet()`.
pub fn k_subset(subset: &Value, k: i32) -> VResult<Value> {
    Ok(Value::set_sorted(k_elements(subset, k)?.all()))
}

/// `SubsetValue.getRandomSetOfSubsets(numOfPicks, probability)`.
pub fn get_random_set_of_subsets_prob(
    subset: &Value,
    num_of_picks: i32,
    probability: f64,
) -> VResult<Value> {
    let mut e = coin_tossing(subset_base(subset)?, num_of_picks, probability)?;
    Value::set_from(e.all())
}

/// Exact binomial coefficient modulo 2^64 (Java's `long` arithmetic of
/// `Combinatorics.choose` / `pascalTableUpTo`).
fn binomial(n: i64, k: i64) -> i64 {
    if k < 0 || n < 0 || k > n {
        return 0;
    }
    big_choose(n, k.min(n - k)).low_u64() as i64
}

/// `SubsetValue.Unrank`: the idx-th k-subset in the combinatorial number
/// system.
#[derive(Clone, Debug)]
pub struct Unrank {
    sums: BTreeMap<i64, i64>,
    elems: VArc<Vec<Value>>,
    k: i64,
}

impl Unrank {
    fn new(k: i32, n: i64, elems: VArc<Vec<Value>>) -> Unrank {
        let k = k as i64;
        let mut sums = BTreeMap::new();
        let mut choice = (k - 1).max(0);
        sums.insert(-1i64, choice); // As base for idx = 0 (see lower entry below).
        loop {
            let bin = binomial(choice, k);
            if bin >= n {
                break;
            }
            choice += 1;
            sums.insert(bin, choice);
        }
        Unrank { sums, elems, k }
    }

    /// `subsetAt(idx)`.
    pub fn subset_at(&self, mut idx: i64) -> Value {
        let mut vec = Vec::with_capacity(self.k as usize);
        let mut y = self.k;
        let mut choice = *self.sums.range(..idx).next_back().unwrap().1;
        while choice >= 0 && self.k > 0 {
            let c = binomial(choice, y);
            if c <= idx {
                idx -= c;
                y -= 1;
                vec.push(self.elems[choice as usize].clone());
            }
            choice -= 1;
        }
        vec.reverse();
        // new SetEnumValue(vec, false)
        Value::set_from(vec).expect("elements of a normalized set are comparable")
    }
}

/// `SubsetValue.getUnrank(k)`.
pub fn get_unrank(subset: &Value, k: i32) -> VResult<Unrank> {
    let elems = subset_base(subset)?.to_set_vec()?;
    let n = bigsum_choose(elems.len() as i64, k as i64)?;
    Ok(Unrank::new(k, n, elems))
}

/// `Combinatorics.bigSumChoose(n, m).longValueExact()`.
fn bigsum_choose(n: i64, m: i64) -> VResult<i64> {
    let mut total: u128 = 0;
    if n / 2 >= m {
        for i in 0..=m {
            total += big_choose(n, i.min(n - i)).to_u128().ok_or_else(overflow)?;
        }
    } else {
        if n >= 127 {
            return Err(overflow());
        }
        total = 1u128 << n;
        for i in m + 1..=n {
            total -= big_choose(n, i.min(n - i)).to_u128().ok_or_else(overflow)?;
        }
    }
    if total > i64::MAX as u128 {
        return Err(overflow());
    }
    Ok(total as i64)
}

fn overflow() -> EvalError {
    EvalError::new("BigInteger out of long range")
}

/// `SubsetValue.getRandomSetOfSubsets(numOfSubsetsRequested,
/// maxLengthOfSubsets)`: subsets of cardinality 0..maxLength, each length
/// represented according to its share of all those subsets.
pub fn get_random_set_of_subsets(subset: &Value, num: i32, max_len: i32) -> VResult<Value> {
    let elems = subset_base(subset)?.to_set_vec()?;
    let size = elems.len() as i64;
    let max_len = max_len as usize;
    let mut kss = vec![0i64; max_len + 1];
    kss[0] = 1;
    let mut sum: u128 = 1;
    for i in 1..=max_len {
        let c = big_choose(size, (i as i64).min(size - i as i64).max(0));
        let c = if (i as i64) > size {
            BigNat::from_u64(0)
        } else {
            c
        };
        if c.bit_length() > 63 {
            return Err(overflow());
        }
        kss[i] = c.to_u64().unwrap() as i64;
        sum += kss[i] as u128;
    }
    let mut vec: Vec<Value> = Vec::with_capacity(num.max(0) as usize);
    for rank in 0..kss.len() {
        // BigDecimal.valueOf(kss[rank]).divide(sum, 32, ROUND_HALF_DOWN)
        let mut q = BigNat::from_u64(kss[rank] as u64);
        for _ in 0..32 {
            q.mul_small(10);
        }
        let rem = div_rem_u128(&mut q, sum);
        if rem.checked_mul(2).map(|r2| r2 > sum).unwrap_or(true) {
            q.add_small(1);
        }
        // .multiply(numOfSubsetsRequested).max(ONE).toBigInteger()
        q.mul_small(num as u64);
        q.div_small(10_000_000_000_000_000);
        q.div_small(10_000_000_000_000_000);
        let n = q
            .to_u64()
            .filter(|&n| n <= i64::MAX as u64)
            .ok_or_else(overflow)? as i64;
        let n = n.max(1);
        let cnt = if rank == kss.len() - 1 {
            num as i64 - vec.len() as i64
        } else {
            n
        };
        if cnt <= 0 {
            // `% n` with n = 0 in RandomUnrank's constructor.
            return Err(EvalError::new("/ by zero"));
        }
        let unrank = Unrank::new(rank as i32, cnt, elems.clone());
        // RandomUnrank
        const X: i64 = 34359738337; // 2^35 - 31
        let a = with_rng(|r| r.next_long()).wrapping_abs() % cnt;
        let mut i: i64 = 0;
        loop {
            if i >= cnt {
                break;
            }
            let idx = X.wrapping_mul(i).wrapping_add(a) % cnt;
            i += 1;
            let s = unrank.subset_at(idx);
            if vec.len() >= num as usize {
                break;
            }
            vec.push(s);
        }
    }
    // new SetEnumValue(vec, false)
    Value::set_from(vec)
}

/// `q /= d` for a u128 divisor (binary long division), returning the
/// remainder.
fn div_rem_u128(q: &mut BigNat, d: u128) -> u128 {
    if d <= u64::MAX as u128 {
        return q.div_rem_small(d as u64) as u128;
    }
    let bits = q.bit_length();
    let mut quotient = BigNat::from_u64(0);
    let mut rem: u128 = 0;
    for b in (0..bits).rev() {
        rem = (rem << 1) | q.bit(b) as u128;
        quotient.mul_small(2);
        if rem >= d {
            rem -= d;
            quotient.add_small(1);
        }
    }
    *q = quotient;
    rem
}

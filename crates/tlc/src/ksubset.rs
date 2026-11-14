//! Port of `tlc2.value.impl.KSubsetValue`, the value the CommunityModules
//! override `FiniteSetsExt!kSubset(k, S)` returns: the k-element subsets of S,
//! represented lazily as `LazySet::KSubset(k, S)`.

use crate::value::*;
use std::cmp::Ordering;
use std::sync::Arc;

/// A minimal arbitrary-precision natural number (little-endian u32 limbs),
/// enough for `Combinatorics.bigChoose` and the comparisons of KSubsetValue.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigNat(Vec<u32>);

impl BigNat {
    pub fn from_u64(mut v: u64) -> BigNat {
        let mut l = vec![];
        while v > 0 {
            l.push(v as u32);
            v >>= 32;
        }
        BigNat(l)
    }

    fn mul_small(&mut self, m: u64) {
        let mut carry: u128 = 0;
        for x in self.0.iter_mut() {
            let p = (*x as u128) * (m as u128) + carry;
            *x = p as u32;
            carry = p >> 32;
        }
        while carry > 0 {
            self.0.push(carry as u32);
            carry >>= 32;
        }
        self.trim();
    }

    fn div_small(&mut self, d: u64) {
        let mut rem: u128 = 0;
        for x in self.0.iter_mut().rev() {
            let cur = (rem << 32) | (*x as u128);
            *x = (cur / d as u128) as u32;
            rem = cur % d as u128;
        }
        self.trim();
    }

    fn trim(&mut self) {
        while let Some(&0) = self.0.last() {
            self.0.pop();
        }
    }

    /// `BigInteger.bitLength` (for non-negative values).
    pub fn bit_length(&self) -> u64 {
        match self.0.last() {
            None => 0,
            Some(&top) => (self.0.len() as u64 - 1) * 32 + (32 - top.leading_zeros() as u64),
        }
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.0.len() > 2 {
            return None;
        }
        let mut v: u64 = 0;
        for (i, x) in self.0.iter().enumerate() {
            v |= (*x as u64) << (32 * i);
        }
        Some(v)
    }

    /// `this.compareTo(BigInteger.ONE.shiftLeft(m))`.
    pub fn cmp_pow2(&self, m: u64) -> Ordering {
        let bl = self.bit_length();
        if bl != m + 1 {
            return bl.cmp(&(m + 1));
        }
        // Same bit length: equal iff no bit below the top one is set.
        let top = (m / 32) as usize;
        let lower_zero =
            self.0[..top].iter().all(|x| *x == 0) && (self.0[top] & !(1u32 << (m % 32))) == 0;
        if lower_zero {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }
}

impl Ord for BigNat {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.0.len() != other.0.len() {
            return self.0.len().cmp(&other.0.len());
        }
        for (a, b) in self.0.iter().rev().zip(other.0.iter().rev()) {
            if a != b {
                return a.cmp(b);
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for BigNat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// `Combinatorics.bigChoose(n, m)`.
pub fn big_choose(n: i64, m: i64) -> BigNat {
    let mut b = BigNat::from_u64(1);
    let mut j = n;
    for i in 1..=m {
        b.mul_small(j as u64);
        b.div_small(i as u64);
        j -= 1;
    }
    b
}

fn set_size_i64(s: &Value) -> VResult<i64> {
    Ok(s.set_size()? as i64)
}

/// `KSubsetValue.count()`.
pub fn count(k: i32, s: &Value) -> VResult<BigNat> {
    if k < 0 {
        return Ok(BigNat::from_u64(0));
    }
    if k == 0 {
        return Ok(BigNat::from_u64(1));
    }
    let n = set_size_i64(s)?;
    let k = k as i64;
    if k > n {
        return Ok(BigNat::from_u64(0));
    }
    Ok(big_choose(n, k.min(n - k)))
}

/// The `IllegalArgumentException` of KSubsetValue#size and
/// SubsetValue#numberOfKElements.
fn too_large(k: i32, s: &Value) -> VResult<EvalError> {
    Ok(EvalError::new(format!("k={} and n={}", k, s.set_size()?)))
}

/// `KSubsetValue.size()`.
pub fn size(k: i32, s: &Value) -> VResult<usize> {
    let c = count(k, s)?;
    if c.bit_length() > 31 {
        return Err(too_large(k, s)?);
    }
    Ok(c.to_u64().unwrap() as usize)
}

/// `KSubsetValue.hasNoElements()` (Value#isEmpty of a KSubsetValue).
pub fn has_no_elements(k: i32, s: &Value) -> VResult<bool> {
    Ok(k < 0 || (s.is_finite_set()? && set_size_i64(s)? < k as i64))
}

/// `KSubsetValue.isFinite()`.
pub fn is_finite(k: i32, s: &Value) -> VResult<bool> {
    Ok(k <= 0 || s.is_finite_set()?)
}

/// `KSubsetValue.elements()`: the k-subsets in lexicographic order of the
/// indices into the normalized base (which is the normalized order).
pub fn elements(k: i32, s: &Value) -> VResult<Vec<Value>> {
    if has_no_elements(k, s)? {
        return Ok(vec![]);
    }
    // SubsetValue#kElements
    if k < 0 {
        return Ok(vec![]);
    }
    if k == 0 {
        return Ok(vec![Value::empty_set()]);
    }
    let n = set_size_i64(s)?;
    if n < k as i64 {
        return Ok(vec![]);
    }
    // KElementEnumerator: numberOfKElements
    let c = big_choose(n, (k as i64).min(n - k as i64));
    if c.bit_length() > 63 {
        return Err(too_large(k, s)?);
    }
    let cnt = c.to_u64().unwrap();
    if cnt > i32::MAX as u64 {
        return Err(EvalError::new("Subset too large."));
    }
    let base = s.to_set_vec()?;
    let n = base.len();
    let k = k as usize;
    let mut out = Vec::with_capacity(cnt as usize);
    let mut idx: Vec<usize> = (0..k).collect();
    for _ in 0..cnt {
        out.push(Value::Set(Arc::new(
            idx.iter().map(|&i| base[i].clone()).collect(),
        )));
        // nextIndices
        let mut i = k as isize - 1;
        while i >= 0 && idx[i as usize] == n - k + i as usize {
            i -= 1;
        }
        if i < 0 {
            continue;
        }
        let i = i as usize;
        idx[i] += 1;
        for j in i + 1..k {
            idx[j] = idx[j - 1] + 1;
        }
    }
    Ok(out)
}

/// `SubsetValue.toSetEnum()` of a KSubsetValue (`new ValueVec(this.size())`
/// first, then `elements()`).
pub fn to_set_enum(k: i32, s: &Value) -> VResult<Vec<Value>> {
    size(k, s)?;
    elements(k, s)
}

/// `KSubsetValue.member(val)`.
pub fn member(k: i32, s: &Value, elem: &Value) -> VResult<bool> {
    if has_no_elements(k, s)? {
        return Ok(false);
    }
    if k as i64 == elem.set_size()? as i64 {
        // SubsetValue.member
        return Value::Lazy(Arc::new(LazySet::Subset(s.clone()))).member(elem);
    }
    Ok(false)
}

/// `compareCardinality(SubsetValue other)` with `other.set == o`.
fn compare_cardinality(k: i32, s: &Value, o: &Value) -> VResult<Option<Ordering>> {
    if !s.is_finite_set()? || !o.is_finite_set()? {
        return Ok(None);
    }
    let c = count(k, s)?;
    Ok(Some(c.cmp_pow2(o.set_size()? as u64)))
}

/// `KSubsetValue.equals(obj)` for the cases decided without enumeration;
/// `None` means `convertAndCache().equals(obj)`.
pub fn equals(k: i32, s: &Value, other: &Value) -> VResult<Option<bool>> {
    let Value::Lazy(m) = other else {
        return Ok(None);
    };
    match &**m {
        LazySet::KSubset(k2, s2) => {
            let h1 = has_no_elements(k, s)?;
            if h1 || has_no_elements(*k2, s2)? {
                return Ok(Some(h1 && has_no_elements(*k2, s2)?));
            }
            if k == 0 && *k2 == 0 {
                return Ok(Some(true));
            }
            Ok(Some(k == *k2 && s.equals(s2)?))
        }
        LazySet::Subset(s2) => {
            if has_no_elements(k, s)? {
                return Ok(Some(false));
            }
            if let Some(c) = compare_cardinality(k, s, s2)? {
                if c != Ordering::Equal {
                    return Ok(Some(false));
                }
            }
            if k == 0 && s2.is_empty_set()? {
                return Ok(Some(true));
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// `KSubsetValue.compareTo(obj)` for the cases decided without enumeration;
/// `None` means `convertAndCache().compareTo(obj)`.
pub fn compare(k: i32, s: &Value, other: &Value) -> VResult<Option<Ordering>> {
    let Value::Lazy(m) = other else {
        return Ok(None);
    };
    match &**m {
        LazySet::KSubset(k2, s2) => {
            let k2 = *k2;
            let h1 = has_no_elements(k, s)?;
            let h2 = has_no_elements(k2, s2)?;
            if h1 || h2 {
                if h1 && h2 {
                    return Ok(Some(Ordering::Equal));
                }
                return Ok(Some(if h1 {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }));
            }
            if k == k2 {
                if k == 0 {
                    return Ok(Some(Ordering::Equal));
                }
                return Ok(Some(s.cmp_tlc(s2)?));
            }
            if s.is_finite_set()? && s2.is_finite_set()? {
                let c = count(k, s)?.cmp(&count(k2, s2)?);
                if c != Ordering::Equal {
                    return Ok(Some(c));
                }
            }
            if s.equals(s2)? {
                return Ok(Some(k.cmp(&k2)));
            }
            Ok(None)
        }
        LazySet::Subset(s2) => {
            if has_no_elements(k, s)? {
                return Ok(Some(Ordering::Less));
            }
            if let Some(c) = compare_cardinality(k, s, s2)? {
                if c != Ordering::Equal {
                    return Ok(Some(c));
                }
            }
            if k == 0 && s2.is_empty_set()? {
                return Ok(Some(Ordering::Equal));
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// `KSubsetValue.toString`'s choice: `Ok(Some(n))` expands (n = size), `Ok(None)`
/// prints the defining set expression, `Err` is what an unswallowed
/// `toString` throws.
pub fn expand(k: i32, s: &Value) -> VResult<Option<usize>> {
    let n = size(k, s)?;
    Ok(if n < 64 { Some(n) } else { None })
}

/// The non-expanded `toString` of a KSubsetValue.
pub fn write_symbolic(out: &mut String, k: i32, s: &Value) {
    out.push_str("{s \\in SUBSET (");
    s.write_tlc(out);
    out.push_str(") : Cardinality(s) = ");
    out.push_str(&k.to_string());
    out.push('}');
}

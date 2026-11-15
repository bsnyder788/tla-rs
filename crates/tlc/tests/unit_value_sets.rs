//! Hand ports of the Java JUnit tests in `test/tlc2/value/impl/` for the
//! set-valued classes: SetInfixPrintTest, SetOfFcnsValueTest,
//! SetOfRcrdValueTest, SetOfTuplesValueTest, SubsetEnumeratorTest,
//! SubsetValueTest. (The rest of the package is in `unit_value.rs`.)

#![allow(dead_code, unused_imports, unused_variables)]

use std::cmp::Ordering;
use std::sync::{Arc, Once};

use tlc::enumerable::{self, ValueEnumeration};
use tlc::fp64::Fp64;
use tlc::mp;
use tlc::value::{intern, make_fcn, EvalError, IStr, LazySet, VResult, Value};

// ------------------------------------------------------------------ helpers

/// Strings are ordered by intern token (Java `UniqueString`); fix the order
/// of the names the tests depend on before any test runs.
fn setup() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        for s in [
            "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "m1", "m2", "m3", "d1", "A1", "A2",
            "A3", "v1", "v2", "v3",
        ] {
            intern(s);
        }
        for i in 0..10 {
            intern(&format!("N{}", i));
        }
    });
}

fn int(i: i32) -> Value {
    Value::Int(i)
}

fn s(x: &str) -> Value {
    Value::str(x)
}

fn mv(x: &str) -> Value {
    Value::model(x)
}

fn strs(xs: &[&str]) -> Vec<Value> {
    xs.iter().map(|x| s(x)).collect()
}

fn set(v: Vec<Value>) -> Value {
    Value::set_from(v).unwrap()
}

/// `SetEnumValue.ints(...)`
fn ints(xs: &[i32]) -> Value {
    set(xs.iter().map(|&i| int(i)).collect())
}

fn lazy(l: LazySet) -> Value {
    Value::Lazy(Arc::new(l))
}

fn subset(v: Value) -> Value {
    lazy(LazySet::Subset(v))
}

/// `SubsetValue.subset(...)`
fn subset_of(xs: &[i32]) -> Value {
    subset(ints(xs))
}

/// `UnionValue.union(...)`: UNION {{x} : x \in xs}
fn union_of(xs: &[i32]) -> Value {
    lazy(LazySet::Union(set(xs
        .iter()
        .map(|&i| ints(&[i]))
        .collect())))
}

fn cup(a: Value, b: Value) -> Value {
    lazy(LazySet::Cup(a, b))
}
fn cap(a: Value, b: Value) -> Value {
    lazy(LazySet::Cap(a, b))
}
fn diff(a: Value, b: Value) -> Value {
    lazy(LazySet::Diff(a, b))
}

fn fcns(d: Value, r: Value) -> Value {
    lazy(LazySet::SetOfFcns(d, r))
}

fn names(n: usize) -> Vec<IStr> {
    (0..n).map(|i| intern(&format!("N{}", i))).collect()
}

/// `TLCRuntimeException.getMessage()` for an [`EvalError`].
fn err_text(e: &EvalError) -> String {
    match e.code {
        Some(c) => mp::get_message(mp::ERROR, c, &e.params),
        None => e.msg.clone(),
    }
}

#[track_caller]
fn assert_val_eq(expected: &Value, actual: &Value) {
    assert!(
        expected.equals(actual).unwrap(),
        "expected {} but was {}",
        expected,
        actual
    );
}

/// Number of distinct values (Java `new HashSet<>(values).size()`).
fn distinct(vals: &[Value]) -> usize {
    let mut v = vals.to_vec();
    v.sort_by(|a, b| a.cmp_tlc(b).unwrap());
    v.dedup_by(|a, b| a.equals(b).unwrap());
    v.len()
}

/// `RandomEnumerableValues.setSeed(15041980L)` (the tests' @BeforeClass).
/// The generator is process-wide in the port (Java: one per thread), so tests
/// that reseed it hold this lock while they draw from it.
fn seed() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let g = LOCK.lock().unwrap_or_else(|e| e.into_inner());
    enumerable::set_seed(15041980);
    g
}

/// The elements of an enumerated set (Java `Enumerable.elements()` of the
/// SetEnumValue that `getRandomSubset` returns).
fn elems(v: &Value) -> Vec<Value> {
    v.elements().unwrap()
}

/// Java `FcnRcdValue.EmptyFcn` / `new FcnRcdValue(new Value[0], new Value[0], true)`.
fn empty_fcn() -> Value {
    make_fcn(vec![], vec![]).unwrap()
}

// ======================================================= SetInfixPrintTest

mod set_infix_print_test {
    use super::*;

    /// All tests run with TLCGlobals.expand = false (-terse); the switch is
    /// set per test thread (Rust tests run in parallel threads).
    fn terse() {
        tlc::value::set_thread_expand(Some(false));
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#subsetCup
    #[test]
    fn subset_cup() {
        setup();
        terse();
        assert_eq!(
            "SUBSET (({1}) \\cup ({2}))",
            subset(cup(ints(&[1]), ints(&[2]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#subsetCap
    #[test]
    fn subset_cap() {
        setup();
        terse();
        assert_eq!(
            "SUBSET (({1}) \\cap ({2}))",
            subset(cap(ints(&[1]), ints(&[2]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#subsetDiff
    #[test]
    fn subset_diff() {
        setup();
        terse();
        assert_eq!(
            "SUBSET (({0, 1}) \\ ({1}))",
            subset(diff(ints(&[0, 1]), ints(&[1]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#subsetCupOfSubsets
    #[test]
    fn subset_cup_of_subsets() {
        setup();
        terse();
        assert_eq!(
            "SUBSET ((SUBSET {1}) \\cup (SUBSET {2}))",
            subset(cup(subset_of(&[1]), subset_of(&[2]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupSubsetSubset
    #[test]
    fn cup_subset_subset() {
        setup();
        terse();
        assert_eq!(
            "(SUBSET {0, 1}) \\cup (SUBSET {2})",
            cup(subset_of(&[0, 1]), subset_of(&[2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capSubsetSubset
    #[test]
    fn cap_subset_subset() {
        setup();
        terse();
        assert_eq!(
            "(SUBSET {0, 1}) \\cap (SUBSET {1, 2})",
            cap(subset_of(&[0, 1]), subset_of(&[1, 2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffSubsetSubset
    #[test]
    fn diff_subset_subset() {
        setup();
        terse();
        assert_eq!(
            "(SUBSET {0, 1}) \\ (SUBSET {1})",
            diff(subset_of(&[0, 1]), subset_of(&[1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupUnionSubset
    #[test]
    fn cup_union_subset() {
        setup();
        terse();
        assert_eq!(
            "(UNION({{0}, {1}})) \\cup (SUBSET {2})",
            cup(union_of(&[0, 1]), subset_of(&[2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capSubsetUnion
    #[test]
    fn cap_subset_union() {
        setup();
        terse();
        assert_eq!(
            "(SUBSET {0, 1}) \\cap (UNION({{0}, {1}}))",
            cap(subset_of(&[0, 1]), union_of(&[0, 1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffUnionSubset
    #[test]
    fn diff_union_subset() {
        setup();
        terse();
        assert_eq!(
            "(UNION({{0}, {1}})) \\ (SUBSET {1})",
            diff(union_of(&[0, 1]), subset_of(&[1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupSubsetSet
    #[test]
    fn cup_subset_set() {
        setup();
        terse();
        assert_eq!(
            "(SUBSET {0, 1}) \\cup ({2})",
            cup(subset_of(&[0, 1]), ints(&[2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffSetSubset
    #[test]
    fn diff_set_subset() {
        setup();
        terse();
        assert_eq!(
            "({0, 1}) \\ (SUBSET {1})",
            diff(ints(&[0, 1]), subset_of(&[1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupIntervalSubsets
    #[test]
    fn cup_interval_subsets() {
        setup();
        terse();
        assert_eq!(
            "(SUBSET (1..3)) \\cup (SUBSET (4..5))",
            cup(subset(Value::Interval(1, 3)), subset(Value::Interval(4, 5))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupSubsetChain
    #[test]
    fn cup_subset_chain() {
        setup();
        terse();
        assert_eq!(
            "((SUBSET {0, 1}) \\cup (SUBSET {2})) \\cup (SUBSET {1})",
            cup(cup(subset_of(&[0, 1]), subset_of(&[2])), subset_of(&[1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupOfCap
    #[test]
    fn cup_of_cap() {
        setup();
        terse();
        assert_eq!(
            "(({1}) \\cap ({2})) \\cup ({3})",
            cup(cap(ints(&[1]), ints(&[2])), ints(&[3])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupThenCap
    #[test]
    fn cup_then_cap() {
        setup();
        terse();
        assert_eq!(
            "({1}) \\cup (({2}) \\cap ({3}))",
            cup(ints(&[1]), cap(ints(&[2]), ints(&[3]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capOfCup
    #[test]
    fn cap_of_cup() {
        setup();
        terse();
        assert_eq!(
            "(({1}) \\cup ({2})) \\cap ({3})",
            cap(cup(ints(&[1]), ints(&[2])), ints(&[3])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capThenCup
    #[test]
    fn cap_then_cup() {
        setup();
        terse();
        assert_eq!(
            "({1}) \\cap (({2}) \\cup ({3}))",
            cap(ints(&[1]), cup(ints(&[2]), ints(&[3]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffOfDiff
    #[test]
    fn diff_of_diff() {
        setup();
        terse();
        assert_eq!(
            "(({0, 1}) \\ ({1})) \\ ({0})",
            diff(diff(ints(&[0, 1]), ints(&[1])), ints(&[0])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffThenDiff
    #[test]
    fn diff_then_diff() {
        setup();
        terse();
        assert_eq!(
            "({0, 1}) \\ (({1}) \\ ({0}))",
            diff(ints(&[0, 1]), diff(ints(&[1]), ints(&[0]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupOfDiff
    #[test]
    fn cup_of_diff() {
        setup();
        terse();
        assert_eq!(
            "(({0, 1}) \\ ({1})) \\cup ({0})",
            cup(diff(ints(&[0, 1]), ints(&[1])), ints(&[0])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffOfCup
    #[test]
    fn diff_of_cup() {
        setup();
        terse();
        assert_eq!(
            "({0, 1}) \\ (({1}) \\cup ({0}))",
            diff(ints(&[0, 1]), cup(ints(&[1]), ints(&[0]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capOfDiff
    #[test]
    fn cap_of_diff() {
        setup();
        terse();
        assert_eq!(
            "(({0, 1}) \\ ({1})) \\cap ({0})",
            cap(diff(ints(&[0, 1]), ints(&[1])), ints(&[0])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffOfCap
    #[test]
    fn diff_of_cap() {
        setup();
        terse();
        assert_eq!(
            "({0, 1}) \\ (({1}) \\cap ({0}))",
            diff(ints(&[0, 1]), cap(ints(&[1]), ints(&[0]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupSetSet
    #[test]
    fn cup_set_set() {
        setup();
        terse();
        assert_eq!(
            "({0, 1}) \\cup ({2})",
            cup(ints(&[0, 1]), ints(&[2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupKSubsetSet
    #[test]
    fn cup_k_subset_set() {
        setup();
        terse();
        assert_eq!(
            "({s \\in SUBSET (1..3) : Cardinality(s) = 1}) \\cup ({0})",
            cup(lazy(LazySet::KSubset(1, Value::Interval(1, 3))), ints(&[0])).to_string()
        );
    }
}

// ====================================================== SetOfFcnsValueTest

mod set_of_fcns_value_test {
    use super::*;

    fn m123() -> Vec<Value> {
        vec![mv("m1"), mv("m2"), mv("m3")]
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testRangeSubsetValue
    #[test]
    fn test_range_subset_value() {
        setup();
        let values = m123();
        let sofv = fcns(set(values.clone()), subset(set(strs(&["a", "b", "c"]))));
        assert_eq!(512, sofv.set_size().unwrap());
        let enumerator = enumerable::elements_k(&sofv, 512).unwrap();
        assert!(enumerator.is_product_subset_enumerator());
        let at = |i: i32| enumerator.element_at(i).unwrap();
        let e = Value::empty_set();
        let f = |a: Value, b: Value, c: Value| make_fcn(values.clone(), vec![a, b, c]).unwrap();
        let mut i = 0;
        let mut next = || {
            i += 1;
            at(i - 1)
        };
        assert_val_eq(&f(e.clone(), e.clone(), e.clone()), &next());
        assert_val_eq(&f(e.clone(), e.clone(), set(strs(&["a"]))), &next());
        assert_val_eq(&f(e.clone(), e.clone(), set(strs(&["b"]))), &next());
        assert_val_eq(&f(e.clone(), e.clone(), set(strs(&["c"]))), &next());
        assert_val_eq(&f(e.clone(), e.clone(), set(strs(&["a", "b"]))), &next());
        // Last element
        let abc = set(strs(&["a", "b", "c"]));
        assert_val_eq(&f(abc.clone(), abc.clone(), abc), &at(511));
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testDomainEmpty
    #[test]
    fn test_domain_empty() {
        setup();
        let sofv = fcns(Value::empty_set(), set(strs(&["a", "b", "c"])));
        // Non-subset behavior is our prototype.
        assert_eq!(1, sofv.set_size().unwrap());
        let elements = sofv.elements().unwrap();
        assert_eq!(1, elements.len());
        assert_val_eq(&empty_fcn(), &elements[0]);
        // Subset behaves similar.
        let subset = enumerable::get_random_subset(&sofv, 5).unwrap();
        let subset_elements = elems(&subset);
        assert_eq!(1, subset.set_size().unwrap());
        assert_eq!(1, subset_elements.len());
        assert_val_eq(&empty_fcn(), &subset_elements[0]);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testRangeEmpty
    #[test]
    fn test_range_empty() {
        setup();
        let sofv = fcns(Value::Interval(1, 2), Value::empty_set());
        // Non-subset behavior is our prototype.
        assert_eq!(0, sofv.set_size().unwrap());
        assert!(sofv.elements().unwrap().is_empty());
        // Subset behaves similar.
        let subset = enumerable::get_random_subset(&sofv, 5).unwrap();
        assert_eq!(0, subset.set_size().unwrap());
        assert!(elems(&subset).is_empty());
        assert_val_eq(&Value::empty_set(), &subset);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testDomainAndRangeEmpty
    #[test]
    fn test_domain_and_range_empty() {
        setup();
        let sofv = fcns(Value::empty_set(), Value::empty_set());
        // Non-subset behavior is our prototype.
        assert_eq!(1, sofv.set_size().unwrap());
        let elements = sofv.elements().unwrap();
        assert_eq!(1, elements.len());
        assert_val_eq(&empty_fcn(), &elements[0]);
        // Subset behaves similar.
        let subset = enumerable::get_random_subset(&sofv, 5).unwrap();
        let subset_elements = elems(&subset);
        assert_eq!(1, subset.set_size().unwrap());
        assert_eq!(1, subset_elements.len());
        assert_val_eq(&empty_fcn(), &subset_elements[0]);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testRandomSubsetAndValueEnumerator
    #[test]
    fn test_random_subset_and_value_enumerator() {
        setup();
        let sofv = fcns(set(m123()), set(strs(&["a", "b", "c"])));
        assert_eq!(27, sofv.set_size().unwrap());
        let mut enumerator_values = vec![];
        let enumerator = enumerable::elements_k(&sofv, 27).unwrap();
        assert!(enumerator.is_product_subset_enumerator());
        for i in 0..sofv.set_size().unwrap() as i32 {
            let rcd = enumerator.element_at(i).unwrap();
            assert_eq!(3, rcd.domain().unwrap().set_size().unwrap());
            assert_eq!(3, rcd.set_size().unwrap());
            enumerator_values.push(rcd);
        }
        let random_subset = enumerable::get_random_subset(&sofv, 27).unwrap();
        let mut randomsubset_values = vec![];
        for rcd in elems(&random_subset) {
            assert_eq!(3, rcd.domain().unwrap().set_size().unwrap());
            assert_eq!(3, rcd.set_size().unwrap());
            // Check element is in the original SetOfFcnsValue.
            assert!(sofv.member(&rcd).unwrap());
            randomsubset_values.push(rcd);
        }
        assert_eq!(distinct(&enumerator_values), distinct(&randomsubset_values));
        assert_val_eq(&set(enumerator_values), &set(randomsubset_values));
    }

    /// `(SubsetEnumerator) sofv.elements(size)`; every `elementAt(i)` is a
    /// function on `dom` in `sofv`, and `elementAt(i)` is `expected[i]`.
    fn check_enumeration(sofv: &Value, dom: &[Value], expected: &[(usize, &[&str])]) {
        let size = sofv.set_size().unwrap();
        let enumerator = enumerable::elements_k(sofv, size as i32).unwrap();
        assert!(enumerator.is_product_subset_enumerator());
        let mut all = vec![];
        for i in 0..size as i32 {
            let f = enumerator.element_at(i).unwrap();
            assert_eq!(dom.len(), f.domain().unwrap().set_size().unwrap());
            assert_eq!(dom.len(), f.set_size().unwrap());
            // Check element is in the original SetOfFcnsValue.
            assert!(sofv.member(&f).unwrap());
            all.push(f);
        }
        assert_eq!(size, distinct(&all));
        for (i, vals) in expected {
            let exp = make_fcn(dom.to_vec(), strs(vals)).unwrap();
            assert_val_eq(&exp, &enumerator.element_at(*i as i32).unwrap());
        }
    }

    const ABC3: [&[&str]; 27] = [
        &["a", "a", "a"],
        &["a", "a", "b"],
        &["a", "a", "c"],
        &["a", "b", "a"],
        &["a", "b", "b"],
        &["a", "b", "c"],
        &["a", "c", "a"],
        &["a", "c", "b"],
        &["a", "c", "c"],
        &["b", "a", "a"],
        &["b", "a", "b"],
        &["b", "a", "c"],
        &["b", "b", "a"],
        &["b", "b", "b"],
        &["b", "b", "c"],
        &["b", "c", "a"],
        &["b", "c", "b"],
        &["b", "c", "c"],
        &["c", "a", "a"],
        &["c", "a", "b"],
        &["c", "a", "c"],
        &["c", "b", "a"],
        &["c", "b", "b"],
        &["c", "b", "c"],
        &["c", "c", "a"],
        &["c", "c", "b"],
        &["c", "c", "c"],
    ];

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testDomainModelValue
    #[test]
    fn test_domain_model_value() {
        setup();
        let dom = m123();
        let sofv = fcns(set(dom.clone()), set(strs(&["a", "b", "c"])));
        assert_eq!(27, sofv.set_size().unwrap());
        let expected: Vec<(usize, &[&str])> =
            ABC3.iter().enumerate().map(|(i, v)| (i, *v)).collect();
        check_enumeration(&sofv, &dom, &expected);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testDomainIntervalRangeSetEnumValueSize9
    #[test]
    fn test_domain_interval_range_set_enum_value_size9() {
        setup();
        let sofv = fcns(Value::Interval(1, 2), set(strs(&["a", "b", "c"])));
        assert_eq!(9, sofv.set_size().unwrap());
        let dom = vec![int(1), int(2)];
        let exp: [&[&str]; 9] = [
            &["a", "a"],
            &["a", "b"],
            &["a", "c"],
            &["b", "a"],
            &["b", "b"],
            &["b", "c"],
            &["c", "a"],
            &["c", "b"],
            &["c", "c"],
        ];
        let expected: Vec<(usize, &[&str])> =
            exp.iter().enumerate().map(|(i, v)| (i, *v)).collect();
        check_enumeration(&sofv, &dom, &expected);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testDomainIntervalRangeSetEnumValueSize27
    #[test]
    fn test_domain_interval_range_set_enum_value_size27() {
        setup();
        let sofv = fcns(Value::Interval(1, 3), set(strs(&["a", "b", "c"])));
        assert_eq!(27, sofv.set_size().unwrap());
        let dom = vec![int(1), int(2), int(3)];
        let expected: Vec<(usize, &[&str])> =
            ABC3.iter().enumerate().map(|(i, v)| (i, *v)).collect();
        check_enumeration(&sofv, &dom, &expected);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testDomainIntervalRangeSetEnumValueSize256
    #[test]
    fn test_domain_interval_range_set_enum_value_size256() {
        setup();
        let sofv = fcns(Value::Interval(1, 4), set(strs(&["a", "b", "c", "d"])));
        assert_eq!(256, sofv.set_size().unwrap());
        let dom = vec![int(1), int(2), int(3), int(4)];
        let expected: Vec<(usize, &[&str])> = vec![
            (0, &["a", "a", "a", "a"]),
            (1, &["a", "a", "a", "b"]),
            (2, &["a", "a", "a", "c"]),
            (3, &["a", "a", "a", "d"]),
            (253, &["d", "d", "d", "b"]),
            (254, &["d", "d", "d", "c"]),
            (255, &["d", "d", "d", "d"]),
        ];
        check_enumeration(&sofv, &dom, &expected);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testRandomSubsetFromReallyLarge
    #[test]
    fn test_random_subset_from_really_large() {
        setup();
        let l = vec![
            fcns(
                Value::Interval(1, 11),
                set(strs(&["a", "b", "c", "d", "e", "f", "g", "h", "i", "j"])),
            ),
            fcns(Value::Interval(1, 44), Value::Interval(1, 20)),
            fcns(Value::Interval(1, 121), Value::Interval(1, 19)),
            fcns(Value::Interval(1, 321), Value::Interval(1, 29)),
        ];
        for sofv in &l {
            assert!(
                sofv.set_size().is_err(),
                "size() must reject the huge set {}",
                sofv
            );
            // OK, set is huge for size to reject it. Next get a tiny subset of it.
            for k_out_of_n in [0, 1, 2, 799, 1024, 8932, 16933] {
                let random_subset = enumerable::get_random_subset(sofv, k_out_of_n).unwrap();
                // Check expected amount of elements.
                assert_eq!(k_out_of_n as usize, random_subset.set_size().unwrap());
                // Check for no duplicates.
                let all = elems(&random_subset);
                for rcd in &all {
                    // Check element is in the original SetOfFcnsValue.
                    assert!(sofv.member(rcd).unwrap());
                }
                assert_eq!(k_out_of_n as usize, distinct(&all));
            }
        }
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testEmptyNonEnumerableDomain
    #[test]
    fn test_empty_non_enumerable_domain() {
        setup();
        let f = fcns(lazy(LazySet::Nat), Value::empty_set());
        assert_eq!(0, f.elements().unwrap().len());
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testUnitNonEnumerableRange
    #[test]
    fn test_unit_non_enumerable_range() {
        setup();
        let f = fcns(Value::empty_set(), lazy(LazySet::Nat));
        let all = f.elements().unwrap();
        assert_eq!(1, all.len());
        assert_val_eq(&empty_fcn(), &all[0]);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testUnitNonEnumerableRangeInterval
    #[test]
    fn test_unit_non_enumerable_range_interval() {
        setup();
        let f = fcns(Value::Interval(1, 0), lazy(LazySet::Nat));
        let all = f.elements().unwrap();
        assert_eq!(1, all.len());
        assert_val_eq(&empty_fcn(), &all[0]);
    }

    const NON_ENUM_RANGE: &str = "Attempted to enumerate a set of the form [D -> R],but the range R:\nNat\ncannot be enumerated.";

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testNonEnumerableRange
    #[test]
    fn test_non_enumerable_range() {
        setup();
        let f = fcns(set(strs(&["d1"])), lazy(LazySet::Nat));
        match f.elements() {
            Err(e) => assert_eq!(NON_ENUM_RANGE, err_text(&e)),
            Ok(v) => panic!("expected an error, got {} elements", v.len()),
        }
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testNonEnumerableRangeInterval
    #[test]
    fn test_non_enumerable_range_interval() {
        setup();
        let f = fcns(Value::Interval(1, 2), lazy(LazySet::Nat));
        match f.elements() {
            Err(e) => assert_eq!(NON_ENUM_RANGE, err_text(&e)),
            Ok(v) => panic!("expected an error, got {} elements", v.len()),
        }
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testRandomSubsetEmptyNonEnumerableDomain
    #[test]
    fn test_random_subset_empty_non_enumerable_domain() {
        setup();
        let f = fcns(lazy(LazySet::Nat), Value::empty_set());
        assert_eq!(0, f.set_size().unwrap());
        assert!(!enumerable::need_big_integer(&f).unwrap());
        assert_eq!(0, enumerable::elements_k(&f, 1).unwrap().all().len());
        assert_eq!(
            0,
            enumerable::get_random_subset(&f, 1)
                .unwrap()
                .set_size()
                .unwrap()
        );
    }
}

// ====================================================== SetOfRcrdValueTest

mod set_of_rcrd_value_test {
    use super::*;

    /// getValue(n, str): {"str0", ..., "str<n-1>"}
    fn str_set(n: usize, prefix: &str) -> Value {
        set((0..n).map(|i| s(&format!("{}{}", prefix, i))).collect())
    }

    /// getValue(n, names): one such set per field, prefixes a, b, c, ...
    fn field_sets(n: usize, k: usize) -> Vec<Value> {
        (0..k)
            .map(|i| str_set(n, &((b'a' + i as u8) as char).to_string()))
            .collect()
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testSimple
    #[test]
    fn test_simple() {
        setup();
        let ns = names(3);
        let values = vec![
            str_set(7, "a"),
            Value::Interval(1, 2),
            Value::Interval(1, 4),
        ];
        let rcds = lazy(LazySet::SetOfRcds(ns.clone(), values.clone()));
        let size = rcds.set_size().unwrap();
        let enumerator = enumerable::elements_k(&rcds, size as i32).unwrap();
        assert!(enumerator.is_product_subset_enumerator());
        check_elements(&ns, &values, &rcds, &enumerator);
    }

    fn check_elements(ns: &[IStr], values: &[Value], set: &Value, rcds: &ValueEnumeration) {
        for i in 0..set.set_size().unwrap() as i32 {
            // Check names are stable.
            let r = rcds.element_at(i).unwrap();
            match &r {
                Value::Record(rec) => {
                    assert_eq!(ns, &rec.names[..]);
                    // Check values are from correct range.
                    for (j, v) in rec.values.iter().enumerate() {
                        assert!(values[j].member(v).unwrap());
                    }
                }
                _ => panic!("not a record: {}", r),
            }
        }
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testRangeSubsetValue
    #[test]
    fn test_range_subset_value() {
        setup();
        let ns = names(4);
        let rcds = lazy(LazySet::SetOfRcds(ns, field_sets(2, 4)));
        let size = rcds.set_size().unwrap();
        let actual = enumerable::elements_k(&rcds, size as i32).unwrap().all();
        assert_eq!(size, distinct(&actual));
        let expected = rcds.elements().unwrap();
        assert_val_eq(&set(expected), &set(actual));
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testRandomSubset
    #[test]
    fn test_random_subset() {
        setup();
        let ns = names(4);
        let rcds = lazy(LazySet::SetOfRcds(ns.clone(), field_sets(3, 4)));
        let size = 27;
        let random_subset = enumerable::get_random_subset(&rcds, size).unwrap();
        let mut values = vec![];
        for rcd in elems(&random_subset) {
            check_record(&ns, &rcd);
            // Check element is in the original SetOfRcdsValue.
            assert!(rcds.member(&rcd).unwrap());
            values.push(rcd);
        }
        assert_eq!(size as usize, distinct(&values));
    }

    fn check_record(ns: &[IStr], rcd: &Value) {
        match rcd {
            Value::Record(r) => {
                assert_eq!(ns.len(), r.names.len());
                assert_eq!(ns.len(), r.values.len());
            }
            _ => panic!("not a record: {}", rcd),
        }
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testRandomSubsetVaryingParameters
    #[test]
    fn test_random_subset_varying_parameters() {
        setup();
        for n in 1..7 {
            let ns = names(n);
            for m in 1..5 {
                let rcds = lazy(LazySet::SetOfRcds(ns.clone(), field_sets(m, n)));
                for k_out_of_n in 0..rcds.set_size().unwrap() as i32 {
                    let random_subset = enumerable::get_random_subset(&rcds, k_out_of_n).unwrap();
                    let mut values = vec![];
                    for rcd in elems(&random_subset) {
                        check_record(&ns, &rcd);
                        assert!(rcds.member(&rcd).unwrap());
                        values.push(rcd);
                    }
                    assert_eq!(k_out_of_n as usize, distinct(&values));
                }
            }
        }
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testRandomSubsetAstronomically
    #[test]
    fn test_random_subset_astronomically() {
        setup();
        let ns = names(10);
        let rcds = lazy(LazySet::SetOfRcds(ns.clone(), field_sets(50, 10)));
        let k = 10000;
        let random_subset = enumerable::get_random_subset(&rcds, k).unwrap();
        let mut values = vec![];
        for rcd in elems(&random_subset) {
            check_record(&ns, &rcd);
            assert!(rcds.member(&rcd).unwrap());
            values.push(rcd);
        }
        assert_eq!(k as usize, distinct(&values));
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testEmptyNonEnumerableField
    #[test]
    fn test_empty_non_enumerable_field() {
        setup();
        let rcds = lazy(LazySet::SetOfRcds(
            names(2),
            vec![lazy(LazySet::Nat), Value::empty_set()],
        ));
        assert_eq!(0, rcds.elements().unwrap().len());
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testRandomSubsetEmptyNonEnumerableField
    #[test]
    fn test_random_subset_empty_non_enumerable_field() {
        setup();
        let rcds = lazy(LazySet::SetOfRcds(
            names(2),
            vec![lazy(LazySet::Nat), Value::empty_set()],
        ));
        assert_eq!(0, rcds.set_size().unwrap());
        assert!(!enumerable::need_big_integer(&rcds).unwrap());
        assert_eq!(0, enumerable::elements_k(&rcds, 1).unwrap().all().len());
        assert_eq!(
            0,
            enumerable::get_random_subset(&rcds, 1)
                .unwrap()
                .set_size()
                .unwrap()
        );
    }
}

// ==================================================== SetOfTuplesValueTest

mod set_of_tuples_value_test {
    use super::*;

    /// Java: tlc2.value.impl.SetOfTuplesValueTest#testToStringLazy
    #[test]
    fn test_to_string_lazy() {
        setup();
        // Force toString representation to be lazy (TLCGlobals.enumBound = 1,
        // set for this test thread only).
        tlc::value::set_thread_enum_bound(Some(1));
        let iv = Value::Interval(1, 2);
        let inner = lazy(LazySet::SetOfTuples(vec![iv.clone(), iv]));
        let outer = lazy(LazySet::SetOfTuples(vec![inner.clone(), inner]));
        assert!(outer.to_string().contains("\\X"));
        assert_eq!("((1..2 \\X 1..2) \\X (1..2 \\X 1..2))", outer.to_string());
    }

    /// Java: tlc2.value.impl.SetOfTuplesValueTest#testEmptyNonEnumerableComponent
    #[test]
    fn test_empty_non_enumerable_component() {
        setup();
        let product = lazy(LazySet::SetOfTuples(vec![
            lazy(LazySet::Nat),
            Value::empty_set(),
        ]));
        assert_eq!(0, product.elements().unwrap().len());
    }

    /// Java: tlc2.value.impl.SetOfTuplesValueTest#testRandomSubsetEmptyNonEnumerableComponent
    #[test]
    fn test_random_subset_empty_non_enumerable_component() {
        setup();
        let _rng = seed();
        let product = lazy(LazySet::SetOfTuples(vec![
            lazy(LazySet::Nat),
            Value::empty_set(),
        ]));
        assert_eq!(0, product.set_size().unwrap());
        assert!(!enumerable::need_big_integer(&product).unwrap());
        assert_eq!(0, enumerable::elements_k(&product, 1).unwrap().all().len());
        assert_eq!(
            0,
            enumerable::get_random_subset(&product, 1)
                .unwrap()
                .set_size()
                .unwrap()
        );
    }

    /// Java: tlc2.value.impl.SetOfTuplesValueTest#testRandomSubsetBeyondSetBound
    #[test]
    fn test_random_subset_beyond_set_bound() {
        setup();
        let _rng = seed();
        // Cardinality(1..200 \X 1..200 \X 1..200) = 8000000
        let iv = Value::Interval(1, 200);
        let product = lazy(LazySet::SetOfTuples(vec![iv.clone(), iv.clone(), iv]));
        assert!(!enumerable::need_big_integer(&product).unwrap());
        assert_eq!(8_000_000, product.set_size().unwrap());
        assert!(product.set_size().unwrap() > tlc::value::SET_BOUND as usize);
        assert!(enumerable::elements_k(&product, 1000)
            .unwrap()
            .is_product_subset_enumerator());
        assert_random_subset(&product, 1000);
    }

    fn assert_random_subset(product: &Value, k: i32) {
        let values = enumerable::elements_k(product, k).unwrap().all();
        // k distinct elements...
        assert_eq!(k as usize, values.len());
        assert_eq!(k as usize, distinct(&values));
        // ...each of which is a tuple of the product.
        for v in &values {
            assert!(product.member(v).unwrap());
        }
        assert_eq!(
            k as usize,
            enumerable::get_random_subset(product, k)
                .unwrap()
                .set_size()
                .unwrap()
        );
    }

    /// Java: tlc2.value.impl.SetOfTuplesValueTest#testRandomSubsetBeyondIntMaxValue
    #[test]
    fn test_random_subset_beyond_int_max_value() {
        setup();
        let _rng = seed();
        // Cardinality(1..4000 \X 1..4000 \X 1..4000) = 64000000000
        let iv = Value::Interval(1, 4000);
        let product = lazy(LazySet::SetOfTuples(vec![iv.clone(), iv.clone(), iv]));
        assert!(enumerable::need_big_integer(&product).unwrap());
        assert!(
            product.set_size().is_err(),
            "size() has to overflow for a product of more than Integer.MAX_VALUE elements."
        );
        // Which is why the enumeration below indexes the product with BigInteger.
        assert!(enumerable::elements_k(&product, 1000)
            .unwrap()
            .is_big_integer_subset_enumerator());
        assert_random_subset(&product, 1000);
    }
}

// ==================================================== SubsetEnumeratorTest

mod subset_enumerator_test {
    use super::*;

    // Parameterized in Java over: 1..10; {ModelValue "65".."74"};
    // 1..5 \X 1..5; {} \X {}; UNION {1..5, 5..11}; UNION {};
    // [2..5 -> {"a","b","c"}]; [3..5 -> {}]; [{m1,m2,m3} -> SUBSET {"a","b","c"}];
    // [{"A1","A2","A3"} -> {"v1","v2","v3"}]; SUBSET {"a","b","c"}; SUBSET {}.

    /// Java: tlc2.value.impl.SubsetEnumeratorTest#testElementsInt
    #[test]
    fn test_elements_int() {
        setup();
        let _rng = seed();
        for enumerable in params() {
            // for various fractions...
            for fraction in FRACTIONS {
                let k = (enumerable.set_size().unwrap() as f64 * fraction).ceil() as i32;
                let values = enumerable::elements_k(&enumerable, k).unwrap().all();
                let msg = format!("Failed for fraction: {} ({})", fraction, enumerable);
                // Expected size.
                assert_eq!(k as usize, values.len(), "{}", msg);
                // Unique values.
                assert_eq!(values.len(), distinct(&values), "{}", msg);
                // Each value is actually a member of enumerable.
                for v in &values {
                    assert!(enumerable.member(v).unwrap(), "{}", msg);
                }
            }
        }
    }

    const FRACTIONS: [f64; 11] = [0.0, 0.1, 0.2, 0.3, 0.4, 0.55, 0.625, 0.775, 0.8, 0.9, 1.0];

    /// `SubsetEnumeratorTest.getEnumerable()`.
    fn params() -> Vec<Value> {
        let s3 = || set(strs(&["a", "b", "c"]));
        vec![
            // IntervalValue
            Value::Interval(1, 10),
            // SetEnumValue (unnormalized)
            Value::set_enum(
                "ABCDEFGHIJ"
                    .chars()
                    .map(|c| mv(&(c as u32).to_string()))
                    .collect(),
                false,
            ),
            // SetOfTuplesValue
            lazy(LazySet::SetOfTuples(vec![
                Value::Interval(1, 5),
                Value::Interval(1, 5),
            ])),
            lazy(LazySet::SetOfTuples(vec![
                Value::empty_set(),
                Value::empty_set(),
            ])), // empty
            // UnionValue
            lazy(LazySet::Union(set(vec![
                Value::Interval(1, 5),
                Value::Interval(5, 11),
            ]))),
            lazy(LazySet::Union(Value::empty_set())), // empty
            // SetOfFcnsValue
            fcns(Value::Interval(2, 5), s3()),
            fcns(Value::Interval(3, 5), Value::empty_set()), // empty range
            // SetOfFcnsValue with SubsetValue as range.
            fcns(set(vec![mv("m1"), mv("m2"), mv("m3")]), subset(s3())),
            // SetOfFcnsValue
            fcns(
                set(strs(&["A1", "A2", "A3"])),
                set(strs(&["v1", "v2", "v3"])),
            ),
            // SubsetValue
            subset(s3()),
            subset(Value::empty_set()), // empty
        ]
    }

    /// Java: tlc2.value.impl.SubsetEnumeratorTest#testGetRandomSubset
    #[test]
    fn test_get_random_subset() {
        setup();
        let _rng = seed();
        for enumerable in params() {
            for fraction in FRACTIONS {
                let k = (enumerable.set_size().unwrap() as f64 * fraction).ceil() as i32;
                let enum_value = enumerable::get_random_subset(&enumerable, k).unwrap();
                let msg = format!("Failed for fraction: {} ({})", fraction, enumerable);
                // Expected size.
                assert_eq!(k as usize, enum_value.set_size().unwrap(), "{}", msg);
                // Each value is actually a member of enumerable.
                let values = elems(&enum_value);
                for v in &values {
                    assert!(enumerable.member(v).unwrap(), "{}", msg);
                }
                // Unique values.
                assert_eq!(enum_value.set_size().unwrap(), distinct(&values), "{}", msg);
            }
        }
    }
}

// ========================================================= SubsetValueTest

mod subset_value_test {
    use super::*;

    const ABCDE: [&str; 5] = ["a", "b", "c", "d", "e"];

    fn do_test(expected_size: usize, inner_set: &Value, expected_elements: i32) {
        let subset_value = subset(inner_set.clone());
        assert_eq!(expected_size, subset_value.set_size().unwrap());
        let mut elements = enumerable::elements_k(&subset_value, expected_elements).unwrap();
        assert!(elements.is_subset_enumerator());
        let mut s = vec![];
        while let Some(next) = elements.next_element() {
            let size = next.set_size().unwrap();
            assert!(size <= inner_set.set_size().unwrap());
            s.push(next);
        }
        assert_eq!(expected_elements as usize, distinct(&s));
    }

    fn sv(xs: &[&str]) -> Value {
        set(strs(xs))
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE7F1
    #[test]
    fn test_random_subset_e7_f1() {
        setup();
        let _rng = seed();
        let inner_set = set(strs(&["a", "b", "c", "d", "e", "f", "g"]));
        do_test(1 << inner_set.set_size().unwrap(), &inner_set, 1 << 7);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE7F05
    #[test]
    fn test_random_subset_e7_f05() {
        setup();
        let _rng = seed();
        let inner_set = set(strs(&["a", "b", "c", "d", "e", "f", "g"]));
        do_test(1 << inner_set.set_size().unwrap(), &inner_set, 64);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE6F1
    #[test]
    fn test_random_subset_e6_f1() {
        setup();
        let _rng = seed();
        let inner_set = set(strs(&["a", "b", "c", "d", "e", "f"]));
        do_test(1 << inner_set.set_size().unwrap(), &inner_set, 1 << 6);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F01
    #[test]
    fn test_random_subset_e5_f01() {
        setup();
        let _rng = seed();
        let inner_set = set(strs(&["a", "b", "c", "d", "e"]));
        do_test(1 << inner_set.set_size().unwrap(), &inner_set, 4);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F025
    #[test]
    fn test_random_subset_e5_f025() {
        setup();
        let _rng = seed();
        let inner_set = set(strs(&["a", "b", "c", "d", "e"]));
        do_test(1 << inner_set.set_size().unwrap(), &inner_set, 8);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F05
    #[test]
    fn test_random_subset_e5_f05() {
        setup();
        let _rng = seed();
        let inner_set = set(strs(&["a", "b", "c", "d", "e"]));
        do_test(1 << inner_set.set_size().unwrap(), &inner_set, 16);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F075
    #[test]
    fn test_random_subset_e5_f075() {
        setup();
        let _rng = seed();
        let inner_set = set(strs(&["a", "b", "c", "d", "e"]));
        do_test(1 << inner_set.set_size().unwrap(), &inner_set, 24);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F1
    #[test]
    fn test_random_subset_e5_f1() {
        setup();
        let _rng = seed();
        let inner_set = set(strs(&["a", "b", "c", "d", "e"]));
        do_test(1 << inner_set.set_size().unwrap(), &inner_set, 1 << 5);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE32F1ENeg6
    #[test]
    fn test_random_subset_e32_f1_e_neg6() {
        setup();
        let _rng = seed();
        let inner_set = Value::Interval(1, 32);
        let subset_value = subset(inner_set.clone());
        let mut elements = enumerable::elements_k(&subset_value, 2342).unwrap();
        assert!(elements.is_coin_tossing_subset_enumerator());
        let mut s = vec![];
        while let Some(next) = elements.next_element() {
            let size = next.set_size().unwrap();
            assert!(size <= inner_set.set_size().unwrap());
            s.push(next);
        }
        let picks = elements.num_of_picks().unwrap() as usize;
        let d = distinct(&s);
        assert!(picks - 100 <= d && d <= picks);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE17F1ENeg3
    #[test]
    fn test_random_subset_e17_f1_e_neg3() {
        setup();
        let _rng = seed();
        let inner_set = Value::Interval(1, 17);
        let subset_value = subset(inner_set.clone());
        let mut elements = enumerable::elements_k(&subset_value, 4223).unwrap();
        assert!(elements.is_subset_enumerator());
        let mut s = vec![];
        while let Some(next) = elements.next_element() {
            let size = next.set_size().unwrap();
            assert!(size <= inner_set.set_size().unwrap());
            s.push(next);
        }
        assert_eq!(elements.k().unwrap() as usize, distinct(&s));
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetSubset16
    #[test]
    fn test_random_subset_subset16() {
        setup();
        let _rng = seed();
        let inner_subset = subset(set(strs(&["a", "b"])));
        let subset_value = subset(inner_subset.clone());
        let expected_size = 1usize << inner_subset.set_size().unwrap();
        assert_eq!(expected_size, subset_value.set_size().unwrap());
        // No duplicates
        let values = enumerable::elements_k(&subset_value, expected_size as i32)
            .unwrap()
            .all();
        assert_eq!(expected_size, distinct(&values));
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetSubset256
    #[test]
    fn test_random_subset_subset256() {
        setup();
        let _rng = seed();
        let inner_subset = subset(set(strs(&["a", "b", "c"])));
        let subset_value = subset(inner_subset.clone());
        let expected_size = 1usize << inner_subset.set_size().unwrap();
        assert_eq!(expected_size, subset_value.set_size().unwrap());
        // No duplicates
        let values = enumerable::elements_k(&subset_value, expected_size as i32)
            .unwrap()
            .all();
        assert_eq!(expected_size, distinct(&values));
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetSubset65536
    #[test]
    fn test_random_subset_subset65536() {
        setup();
        let _rng = seed();
        let inner_subset = subset(set(strs(&["a", "b", "c", "d"])));
        let subset_value = subset(inner_subset.clone());
        let expected_size = 1usize << inner_subset.set_size().unwrap();
        assert_eq!(expected_size, subset_value.set_size().unwrap());
        // No duplicates
        let values = enumerable::elements_k(&subset_value, expected_size as i32)
            .unwrap()
            .all();
        assert_eq!(expected_size, distinct(&values));
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetSubsetNoOverflow
    #[test]
    fn test_random_subset_subset_no_overflow() {
        setup();
        let _rng = seed();
        let inner_subset = subset(set(strs(&ABCDE)));
        let subset_value = subset(inner_subset);
        assert!(subset_value.set_size().is_err());
        let mut elements = enumerable::elements_k(&subset_value, 2148).unwrap();
        assert!(elements.is_coin_tossing_subset_enumerator());
        let values = elements.all();
        // No duplicates
        assert_eq!(2148, distinct(&values));
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testEmptyEnumerationsAreIndependent
    #[test]
    fn test_empty_enumerations_are_independent() {
        setup();
        let empty_power_set = subset(Value::empty_set());
        let first = empty_power_set.elements().unwrap();
        let second = empty_power_set.elements().unwrap();
        assert_eq!(1, first.len());
        assert_eq!(1, second.len());
        assert_val_eq(&Value::empty_set(), &first[0]);
        assert_val_eq(&Value::empty_set(), &second[0]);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testKSubsetEnumerator
    #[test]
    fn test_k_subset_enumerator() {
        setup();
        let subset_v = subset(sv(&["a", "b", "c", "d"]));
        let n = |k| enumerable::number_of_k_elements(&subset_v, k).unwrap();
        assert_eq!(1, n(0));
        assert_eq!(4, n(1));
        assert_eq!(6, n(2));
        assert_eq!(4, n(3));
        assert_eq!(1, n(4));

        let mut enumerator = enumerable::k_elements(&subset_v, 0).unwrap();
        assert_val_eq(&Value::empty_set(), &enumerator.next_element().unwrap());
        assert!(enumerator.next_element().is_none());

        // Need to sort KElementEnumerator to be able to predict the order in which
        // elements get returned.
        let expected: [&[&[&str]]; 4] = [
            &[&["a"], &["b"], &["c"], &["d"]],
            &[
                &["a", "b"],
                &["a", "c"],
                &["a", "d"],
                &["b", "c"],
                &["b", "d"],
                &["c", "d"],
            ],
            &[
                &["a", "b", "c"],
                &["a", "b", "d"],
                &["a", "c", "d"],
                &["b", "c", "d"],
            ],
            &[&["a", "b", "c", "d"]],
        ];
        for (k, exp) in expected.iter().enumerate() {
            let e = enumerable::k_elements(&subset_v, k as i32 + 1).unwrap();
            assert!(e.is_k_element_enumerator());
            let mut enumerator = e.sort();
            for x in exp.iter() {
                assert_val_eq(&sv(x), &enumerator.next_element().unwrap());
            }
            assert!(enumerator.next_element().is_none());
        }
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testKSubsetEnumeratorNegative
    #[test]
    fn test_k_subset_enumerator_negative() {
        setup();
        let subset_v = subset(sv(&["a", "b", "c", "d"]));
        assert!(enumerable::k_elements(&subset_v, -1)
            .unwrap()
            .next_element()
            .is_none());
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testKSubsetEnumeratorGTCapacity
    #[test]
    fn test_k_subset_enumerator_gt_capacity() {
        setup();
        let inner_set = sv(&["a", "b", "c", "d"]);
        let subset_v = subset(inner_set.clone());
        let k = inner_set.set_size().unwrap() as i32 + 1;
        assert!(enumerable::k_elements(&subset_v, k)
            .unwrap()
            .next_element()
            .is_none());
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubset
    #[test]
    fn test_num_k_subset() {
        setup();
        let subset_v = subset(sv(&ABCDE));
        let n = |k| enumerable::number_of_k_elements(&subset_v, k).unwrap();
        assert_eq!(1, n(0));
        assert_eq!(5, n(1));
        assert_eq!(10, n(2));
        assert_eq!(10, n(3));
        assert_eq!(5, n(4));
        assert_eq!(1, n(5));
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubset2
    #[test]
    fn test_num_k_subset2() {
        setup();
        let inner_set = sv(&["a", "b", "c", "d", "e", "f", "g", "h"]);
        let subset_v = subset(inner_set.clone());
        let mut sum = 0;
        for i in 0..=inner_set.set_size().unwrap() as i32 {
            sum += enumerable::number_of_k_elements(&subset_v, i).unwrap();
        }
        assert_eq!(1 << inner_set.set_size().unwrap(), sum);
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubsetNeg
    #[test]
    fn test_num_k_subset_neg() {
        setup();
        let subset_v = subset(sv(&ABCDE));
        assert_eq!(0, enumerable::number_of_k_elements(&subset_v, -1).unwrap());
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubsetKGTN
    #[test]
    fn test_num_k_subset_kgtn() {
        setup();
        let inner_set = sv(&ABCDE);
        let subset_v = subset(inner_set.clone());
        let k = inner_set.set_size().unwrap() as i32 + 1;
        assert_eq!(0, enumerable::number_of_k_elements(&subset_v, k).unwrap());
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubsetUpTo62
    #[test]
    fn test_num_k_subset_up_to62() {
        for i in 1..62 {
            let subset_v = subset(Value::Interval(1, i));
            let mut sum: i64 = 0;
            for j in 0..=i {
                sum += enumerable::number_of_k_elements(&subset_v, j).unwrap();
            }
            assert_eq!(1i64 << i, sum);
        }
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubsetPreventsOverflow
    #[test]
    fn test_num_k_subset_prevents_overflow() {
        let subset_v = subset(Value::Interval(1, 64));
        let n = |k| enumerable::number_of_k_elements(&subset_v, k).unwrap();
        assert_eq!(1, n(0));
        assert_eq!(64, n(1));
        assert_eq!(2016, n(2));
        assert_eq!(2016, n(62));
        assert_eq!(64, n(63));
        assert_eq!(1, n(64));
        assert_eq!(1832624140942590534i64, n(32));
        assert!(
            enumerable::number_of_k_elements(&subset(Value::Interval(1, 67)), 33).is_err(),
            "Expected an IllegalArgumentException for a count exceeding Long.MAX_VALUE"
        );
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testUnrankKSubsets
    #[test]
    fn test_unrank_k_subsets() {
        setup();
        let inner_set = sv(&ABCDE);
        let subset_v = subset(inner_set.clone());
        let size_s = inner_set.set_size().unwrap() as i32;
        for k in 0..size_s {
            let unranker = enumerable::get_unrank(&subset_v, k).unwrap();
            // for each k-subset...
            let num = enumerable::number_of_k_elements(&subset_v, k).unwrap();
            let mut k_subset = vec![];
            for i in 0..num {
                let k_element_at = unranker.subset_at(i);
                // check k-Subset is indeed k-Subset
                assert_eq!(k as usize, k_element_at.set_size().unwrap());
                k_subset.push(k_element_at);
            }
            // check for no duplicates.
            assert_eq!(num as usize, distinct(&k_subset));
        }
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testUnrank16viaRank
    #[test]
    fn test_unrank16via_rank() {
        let inner_set = Value::Interval(1, 16);
        let subset_v = subset(inner_set.clone());
        let size = inner_set.set_size().unwrap() as i32;
        let size_s = 1usize << size;
        let mut unranked = Vec::with_capacity(size_s);
        for k in 0..=size {
            let unranker = enumerable::get_unrank(&subset_v, k).unwrap();
            let num = enumerable::number_of_k_elements(&subset_v, k).unwrap();
            for i in 0..num {
                let k_element_at = unranker.subset_at(i);
                assert_eq!(k as usize, k_element_at.set_size().unwrap());
                unranked.push(k_element_at);
            }
        }
        assert_eq!(size_s, distinct(&unranked));
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSetOfSubsets
    #[test]
    fn test_random_set_of_subsets() {
        let _rng = seed();
        let subset_v = subset(Value::Interval(1, 22));
        let max_length = 10;
        let k = 23131;
        let set_of_subsets =
            enumerable::get_random_set_of_subsets(&subset_v, k, max_length).unwrap();
        assert_eq!(k as usize, set_of_subsets.set_size().unwrap());
        for val in set_of_subsets.elements().unwrap() {
            assert!(val.set_size().unwrap() <= max_length as usize);
        }
        // normalize()
        assert_eq!(k as usize, set_of_subsets.to_set_vec().unwrap().len());
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSetOfSubsets300
    #[test]
    fn test_random_set_of_subsets300() {
        let _rng = seed();
        let subset_v = subset(Value::Interval(1, 300));
        let max_length = 9;
        let k = 23071;
        let set_of_subsets =
            enumerable::get_random_set_of_subsets(&subset_v, k, max_length).unwrap();
        assert_eq!(k as usize, set_of_subsets.set_size().unwrap());
        for val in set_of_subsets.elements().unwrap() {
            assert!(val.set_size().unwrap() <= max_length as usize);
        }
        // normalize()
        assert_eq!(k as usize, set_of_subsets.to_set_vec().unwrap().len());
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSetOfSubsets400
    #[test]
    fn test_random_set_of_subsets400() {
        let _rng = seed();
        let subset_v = subset(Value::Interval(1, 400));
        let max_length = 9;
        let k = 23077;
        let set_of_subsets =
            enumerable::get_random_set_of_subsets(&subset_v, k, max_length).unwrap();
        assert_eq!(k as usize, set_of_subsets.set_size().unwrap());
        for val in set_of_subsets.elements().unwrap() {
            assert!(val.set_size().unwrap() <= max_length as usize);
        }
        // normalize()
        assert_eq!(k as usize, set_of_subsets.to_set_vec().unwrap().len());
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testElementsNormalizedIsNormalized
    ///
    /// `elementsNormalized()` is `Value::to_set_vec` (normalized enumeration).
    #[test]
    fn test_elements_normalized_is_normalized() {
        setup();
        let sv = subset(Value::Interval(1, 6));
        let normalized = sv.to_set_vec().unwrap();
        // assertNormalized: the enumeration equals toSetEnum().normalize(), i.e. is
        // strictly increasing and holds all 64 subsets.
        assert_eq!(64, normalized.len());
        for w in normalized.windows(2) {
            assert_eq!(
                Ordering::Less,
                w[0].cmp_tlc(&w[1]).unwrap(),
                "{} !< {}",
                w[0],
                w[1]
            );
        }
        let expected = Value::set_from(sv.elements().unwrap()).unwrap();
        assert_val_eq(&expected, &Value::set_sorted((*normalized).clone()));
    }

    fn all_k_elements(subset_v: &Value) -> Vec<Value> {
        let Value::Lazy(l) = subset_v else {
            unreachable!()
        };
        let LazySet::Subset(base) = &**l else {
            unreachable!()
        };
        let mut values = vec![];
        for k in 0..=base.set_size().unwrap() as i32 {
            values.extend(enumerable::k_elements(subset_v, k).unwrap().all());
        }
        values
    }

    /// `assertNormalized`: `values` is the normalized enumeration of the set.
    fn assert_normalized(subset_v: &Value, values: &[Value]) {
        let normalized = subset_v.to_set_vec().unwrap();
        assert_eq!(normalized.len(), values.len());
        for (a, b) in normalized.iter().zip(values.iter()) {
            assert_val_eq(a, b);
        }
        for w in values.windows(2) {
            assert_eq!(Ordering::Less, w[0].cmp_tlc(&w[1]).unwrap());
        }
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testKElementsAreNormalized
    #[test]
    fn test_k_elements_are_normalized() {
        let subset_v = subset(Value::Interval(1, 6));
        assert_normalized(&subset_v, &all_k_elements(&subset_v));
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testKElementsMatchElementsNormalized
    #[test]
    fn test_k_elements_match_elements_normalized() {
        let subset_v = subset(Value::Interval(1, 6));
        let normalized = enumerable::elements_normalized(&subset_v).unwrap().all();
        let k_elements = all_k_elements(&subset_v);
        assert_eq!(normalized.len(), k_elements.len());
        for (a, b) in normalized.iter().zip(k_elements.iter()) {
            assert_val_eq(a, b);
        }
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorK0
    #[test]
    fn test_random_subset_generator_k0() {
        let _rng = seed();
        let subset_value = lazy(LazySet::KSubset(0, Value::Interval(1, 10)));
        let mut elements = enumerable::elements_randomized(&subset_value).unwrap();
        let mut values = vec![];
        for _ in 0..100 {
            values.push(elements.next_element().unwrap());
        }
        assert_eq!(1, distinct(&values)); // empty set
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorKNegative
    #[test]
    fn test_random_subset_generator_k_negative() {
        let v = lazy(LazySet::KSubset(-1, Value::Interval(1, 2)));
        assert!(enumerable::elements_randomized(&v)
            .unwrap()
            .next_element()
            .is_none());
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorKNplus1
    #[test]
    fn test_random_subset_generator_k_nplus1() {
        let v = lazy(LazySet::KSubset(3, Value::Interval(1, 2)));
        assert!(enumerable::elements_randomized(&v)
            .unwrap()
            .next_element()
            .is_none());
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorN10
    #[test]
    fn test_random_subset_generator_n10() {
        let _rng = seed();
        let subset_value = lazy(LazySet::KSubset(3, Value::Interval(1, 10)));
        let mut elements = enumerable::elements_randomized(&subset_value).unwrap();
        let mut values = vec![];
        for _ in 0..1000 {
            values.push(elements.next_element().unwrap());
        }
        // Eventually, the impl generates all values with high probability.
        assert_eq!(
            enumerable::number_of_k_elements(&subset_value, 3).unwrap() as usize,
            distinct(&values)
        );
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorN100
    #[test]
    fn test_random_subset_generator_n100() {
        let _rng = seed();
        let subset_value = lazy(LazySet::KSubset(3, Value::Interval(1, 100)));
        let mut elements = enumerable::elements_randomized(&subset_value).unwrap();
        let mut values = vec![];
        for _ in 0..100 {
            values.push(elements.next_element().unwrap());
        }
        // For large input sets, generating a small number of subsets doesn't cause
        // significant duplicates.
        assert_eq!(100, distinct(&values));
    }
}

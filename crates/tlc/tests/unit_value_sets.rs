//! Hand ports of the Java JUnit tests in `test/tlc2/value/impl/` for the
//! set-valued classes: SetInfixPrintTest, SetOfFcnsValueTest,
//! SetOfRcrdValueTest, SetOfTuplesValueTest, SubsetEnumeratorTest,
//! SubsetValueTest. (The rest of the package is in `unit_value.rs`.)

#![allow(dead_code, unused_imports, unused_variables)]

use std::cmp::Ordering;
use std::sync::{Arc, Once};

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

/// Java `FcnRcdValue.EmptyFcn` / `new FcnRcdValue(new Value[0], new Value[0], true)`.
fn empty_fcn() -> Value {
    make_fcn(vec![], vec![]).unwrap()
}

// ======================================================= SetInfixPrintTest

mod set_infix_print_test {
    use super::*;

    // All tests run with TLCGlobals.expand = false (-terse). The Rust port
    // has no switch for that printing mode.

    /// Java: tlc2.value.impl.SetInfixPrintTest#subsetCup
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn subset_cup() {
        setup();
        assert_eq!(
            "SUBSET (({1}) \\cup ({2}))",
            subset(cup(ints(&[1]), ints(&[2]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#subsetCap
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn subset_cap() {
        setup();
        assert_eq!(
            "SUBSET (({1}) \\cap ({2}))",
            subset(cap(ints(&[1]), ints(&[2]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#subsetDiff
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn subset_diff() {
        setup();
        assert_eq!(
            "SUBSET (({0, 1}) \\ ({1}))",
            subset(diff(ints(&[0, 1]), ints(&[1]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#subsetCupOfSubsets
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn subset_cup_of_subsets() {
        setup();
        assert_eq!(
            "SUBSET ((SUBSET {1}) \\cup (SUBSET {2}))",
            subset(cup(subset_of(&[1]), subset_of(&[2]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupSubsetSubset
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cup_subset_subset() {
        setup();
        assert_eq!(
            "(SUBSET {0, 1}) \\cup (SUBSET {2})",
            cup(subset_of(&[0, 1]), subset_of(&[2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capSubsetSubset
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cap_subset_subset() {
        setup();
        assert_eq!(
            "(SUBSET {0, 1}) \\cap (SUBSET {1, 2})",
            cap(subset_of(&[0, 1]), subset_of(&[1, 2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffSubsetSubset
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn diff_subset_subset() {
        setup();
        assert_eq!(
            "(SUBSET {0, 1}) \\ (SUBSET {1})",
            diff(subset_of(&[0, 1]), subset_of(&[1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupUnionSubset
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cup_union_subset() {
        setup();
        assert_eq!(
            "(UNION({{0}, {1}})) \\cup (SUBSET {2})",
            cup(union_of(&[0, 1]), subset_of(&[2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capSubsetUnion
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cap_subset_union() {
        setup();
        assert_eq!(
            "(SUBSET {0, 1}) \\cap (UNION({{0}, {1}}))",
            cap(subset_of(&[0, 1]), union_of(&[0, 1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffUnionSubset
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn diff_union_subset() {
        setup();
        assert_eq!(
            "(UNION({{0}, {1}})) \\ (SUBSET {1})",
            diff(union_of(&[0, 1]), subset_of(&[1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupSubsetSet
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cup_subset_set() {
        setup();
        assert_eq!(
            "(SUBSET {0, 1}) \\cup ({2})",
            cup(subset_of(&[0, 1]), ints(&[2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffSetSubset
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn diff_set_subset() {
        setup();
        assert_eq!(
            "({0, 1}) \\ (SUBSET {1})",
            diff(ints(&[0, 1]), subset_of(&[1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupIntervalSubsets
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cup_interval_subsets() {
        setup();
        assert_eq!(
            "(SUBSET (1..3)) \\cup (SUBSET (4..5))",
            cup(subset(Value::Interval(1, 3)), subset(Value::Interval(4, 5))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupSubsetChain
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cup_subset_chain() {
        setup();
        assert_eq!(
            "((SUBSET {0, 1}) \\cup (SUBSET {2})) \\cup (SUBSET {1})",
            cup(cup(subset_of(&[0, 1]), subset_of(&[2])), subset_of(&[1])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupOfCap
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cup_of_cap() {
        setup();
        assert_eq!(
            "(({1}) \\cap ({2})) \\cup ({3})",
            cup(cap(ints(&[1]), ints(&[2])), ints(&[3])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupThenCap
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cup_then_cap() {
        setup();
        assert_eq!(
            "({1}) \\cup (({2}) \\cap ({3}))",
            cup(ints(&[1]), cap(ints(&[2]), ints(&[3]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capOfCup
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cap_of_cup() {
        setup();
        assert_eq!(
            "(({1}) \\cup ({2})) \\cap ({3})",
            cap(cup(ints(&[1]), ints(&[2])), ints(&[3])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capThenCup
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cap_then_cup() {
        setup();
        assert_eq!(
            "({1}) \\cap (({2}) \\cup ({3}))",
            cap(ints(&[1]), cup(ints(&[2]), ints(&[3]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffOfDiff
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn diff_of_diff() {
        setup();
        assert_eq!(
            "(({0, 1}) \\ ({1})) \\ ({0})",
            diff(diff(ints(&[0, 1]), ints(&[1])), ints(&[0])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffThenDiff
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn diff_then_diff() {
        setup();
        assert_eq!(
            "({0, 1}) \\ (({1}) \\ ({0}))",
            diff(ints(&[0, 1]), diff(ints(&[1]), ints(&[0]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupOfDiff
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cup_of_diff() {
        setup();
        assert_eq!(
            "(({0, 1}) \\ ({1})) \\cup ({0})",
            cup(diff(ints(&[0, 1]), ints(&[1])), ints(&[0])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffOfCup
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn diff_of_cup() {
        setup();
        assert_eq!(
            "({0, 1}) \\ (({1}) \\cup ({0}))",
            diff(ints(&[0, 1]), cup(ints(&[1]), ints(&[0]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#capOfDiff
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cap_of_diff() {
        setup();
        assert_eq!(
            "(({0, 1}) \\ ({1})) \\cap ({0})",
            cap(diff(ints(&[0, 1]), ints(&[1])), ints(&[0])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#diffOfCap
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn diff_of_cap() {
        setup();
        assert_eq!(
            "({0, 1}) \\ (({1}) \\cap ({0}))",
            diff(ints(&[0, 1]), cap(ints(&[1]), ints(&[0]))).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupSetSet
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode"]
    fn cup_set_set() {
        setup();
        assert_eq!(
            "({0, 1}) \\cup ({2})",
            cup(ints(&[0, 1]), ints(&[2])).to_string()
        );
    }

    /// Java: tlc2.value.impl.SetInfixPrintTest#cupKSubsetSet
    #[test]
    #[ignore = "port: no TLCGlobals.expand=false (-terse) printing mode; no KSubsetValue"]
    fn cup_k_subset_set() {
        // TODO: (KSubsetValue(1, 1..3) \cup {0}).toString()
        //   == "({s \\in SUBSET (1..3) : Cardinality(s) = 1}) \\cup ({0})"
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
    #[ignore = "port: no SubsetEnumerator elements(k)/elementAt(i) API"]
    fn test_range_subset_value() {
        setup();
        let values = m123();
        let sofv = fcns(set(values.clone()), subset(set(strs(&["a", "b", "c"]))));
        assert_eq!(512, sofv.set_size().unwrap());
        // Best effort: elementAt(i) of elements(512) approximated by the
        // normalized enumeration.
        let all = sofv.to_set_vec().unwrap();
        let e = Value::empty_set();
        let f = |a: Value, b: Value, c: Value| make_fcn(values.clone(), vec![a, b, c]).unwrap();
        assert_val_eq(&f(e.clone(), e.clone(), e.clone()), &all[0]);
        assert_val_eq(&f(e.clone(), e.clone(), set(strs(&["a"]))), &all[1]);
        assert_val_eq(&f(e.clone(), e.clone(), set(strs(&["b"]))), &all[2]);
        assert_val_eq(&f(e.clone(), e.clone(), set(strs(&["c"]))), &all[3]);
        assert_val_eq(&f(e.clone(), e.clone(), set(strs(&["a", "b"]))), &all[4]);
        let abc = set(strs(&["a", "b", "c"]));
        assert_val_eq(&f(abc.clone(), abc.clone(), abc), &all[511]);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testDomainEmpty
    #[test]
    #[ignore = "port: no getRandomSubset(k) API"]
    fn test_domain_empty() {
        setup();
        let sofv = fcns(Value::empty_set(), set(strs(&["a", "b", "c"])));
        assert_eq!(1, sofv.set_size().unwrap());
        let elems = sofv.elements().unwrap();
        assert_eq!(1, elems.len());
        assert_val_eq(&empty_fcn(), &elems[0]);
        // TODO: getRandomSubset(5) has size 1 and yields only the empty function.
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testRangeEmpty
    #[test]
    #[ignore = "port: no getRandomSubset(k) API"]
    fn test_range_empty() {
        setup();
        let sofv = fcns(Value::Interval(1, 2), Value::empty_set());
        assert_eq!(0, sofv.set_size().unwrap());
        assert!(sofv.elements().unwrap().is_empty());
        // TODO: getRandomSubset(5) has size 0, no elements, and equals {}.
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testDomainAndRangeEmpty
    #[test]
    #[ignore = "port: no getRandomSubset(k) API"]
    fn test_domain_and_range_empty() {
        setup();
        let sofv = fcns(Value::empty_set(), Value::empty_set());
        assert_eq!(1, sofv.set_size().unwrap());
        let elems = sofv.elements().unwrap();
        assert_eq!(1, elems.len());
        assert_val_eq(&empty_fcn(), &elems[0]);
        // TODO: getRandomSubset(5) has size 1 and yields only the empty function.
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testRandomSubsetAndValueEnumerator
    #[test]
    #[ignore = "port: no SubsetEnumerator elements(k)/elementAt(i) or getRandomSubset(k) API"]
    fn test_random_subset_and_value_enumerator() {
        setup();
        let sofv = fcns(set(m123()), set(strs(&["a", "b", "c"])));
        assert_eq!(27, sofv.set_size().unwrap());
        // TODO: the 27 elements of elements(27) (via elementAt) and of
        // getRandomSubset(27) are the same set; each has a 3-element domain and
        // is a member of the set of functions.
    }

    fn check_enumeration(sofv: &Value, dom: &[Value], expected: &[(usize, &[&str])]) {
        let all = sofv.to_set_vec().unwrap();
        assert_eq!(sofv.set_size().unwrap(), all.len());
        for f in all.iter() {
            assert_eq!(dom.len(), f.domain().unwrap().set_size().unwrap());
            assert!(sofv.member(f).unwrap());
        }
        for (i, vals) in expected {
            let exp = make_fcn(dom.to_vec(), strs(vals)).unwrap();
            assert_val_eq(&exp, &all[*i]);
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
    #[ignore = "port: no SubsetEnumerator elements(k)/elementAt(i) API"]
    fn test_domain_model_value() {
        setup();
        let dom = m123();
        let sofv = fcns(set(dom.clone()), set(strs(&["a", "b", "c"])));
        assert_eq!(27, sofv.set_size().unwrap());
        // Best effort: elementAt(i) approximated by the normalized enumeration.
        let expected: Vec<(usize, &[&str])> =
            ABC3.iter().enumerate().map(|(i, v)| (i, *v)).collect();
        check_enumeration(&sofv, &dom, &expected);
    }

    /// Java: tlc2.value.impl.SetOfFcnsValueTest#testDomainIntervalRangeSetEnumValueSize9
    #[test]
    #[ignore = "port: no SubsetEnumerator elements(k)/elementAt(i) API"]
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
    #[ignore = "port: no SubsetEnumerator elements(k)/elementAt(i) API"]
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
    #[ignore = "port: no SubsetEnumerator elements(k)/elementAt(i) API"]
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
    #[ignore = "port: no getRandomSubset(k) API"]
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
            // TODO: for k in {0, 1, 2, 799, 1024, 8932, 16933}: getRandomSubset(k) has
            // size k, k distinct elements, each a member of sofv.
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
    #[ignore = "port: no needBigInteger()/elements(k)/getRandomSubset(k) API"]
    fn test_random_subset_empty_non_enumerable_domain() {
        setup();
        let f = fcns(lazy(LazySet::Nat), Value::empty_set());
        assert_eq!(0, f.set_size().unwrap());
        // TODO: !needBigInteger(); elements(1).all().size() == 0;
        // getRandomSubset(1).size() == 0.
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
    #[ignore = "port: no SubsetEnumerator elements(k)/elementAt(i) API"]
    fn test_simple() {
        setup();
        let ns = names(3);
        let values = vec![
            str_set(7, "a"),
            Value::Interval(1, 2),
            Value::Interval(1, 4),
        ];
        let rcds = lazy(LazySet::SetOfRcds(ns.clone(), values.clone()));
        // Best effort: elementAt(i) approximated by the enumeration.
        for r in rcds.elements().unwrap() {
            match &r {
                Value::Record(rec) => {
                    assert_eq!(ns, rec.names);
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
    #[ignore = "port: no SubsetEnumerator elements(k) API"]
    fn test_range_subset_value() {
        // TODO: for [N0: {a0,a1}, N1: {b0,b1}, N2: {c0,c1}, N3: {d0,d1}]:
        // elements(size()).all() has size() distinct elements and equals elements().all().
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testRandomSubset
    #[test]
    #[ignore = "port: no getRandomSubset(k) API"]
    fn test_random_subset() {
        // TODO: getRandomSubset(27) of [N0..N3 : 3-element string sets] yields 27
        // distinct 4-field records, each a member of the set.
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testRandomSubsetVaryingParameters
    #[test]
    #[ignore = "port: no getRandomSubset(k) API"]
    fn test_random_subset_varying_parameters() {
        // TODO: for n in 1..7 fields, m in 1..5 values per field, k in 0..size():
        // getRandomSubset(k) yields k distinct n-field records, each a member.
    }

    /// Java: tlc2.value.impl.SetOfRcrdValueTest#testRandomSubsetAstronomically
    #[test]
    #[ignore = "port: no getRandomSubset(k) API"]
    fn test_random_subset_astronomically() {
        // TODO: getRandomSubset(10000) of [N0..N9 : 50-element string sets] yields
        // 10000 distinct 10-field records, each a member.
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
    #[ignore = "port: no needBigInteger()/elements(k)/getRandomSubset(k) API"]
    fn test_random_subset_empty_non_enumerable_field() {
        setup();
        let rcds = lazy(LazySet::SetOfRcds(
            names(2),
            vec![lazy(LazySet::Nat), Value::empty_set()],
        ));
        assert_eq!(0, rcds.set_size().unwrap());
        // TODO: !needBigInteger(); elements(1).all().size() == 0;
        // getRandomSubset(1).size() == 0.
    }
}

// ==================================================== SetOfTuplesValueTest

mod set_of_tuples_value_test {
    use super::*;

    /// Java: tlc2.value.impl.SetOfTuplesValueTest#testToStringLazy
    #[test]
    #[ignore = "port: no TLCGlobals.enumBound setting (Java sets it to 1 to force lazy printing)"]
    fn test_to_string_lazy() {
        setup();
        let iv = Value::Interval(1, 2);
        let inner = lazy(LazySet::SetOfTuples(vec![iv.clone(), iv]));
        let outer = lazy(LazySet::SetOfTuples(vec![inner.clone(), inner]));
        // TODO: with TLCGlobals.enumBound = 1:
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
    #[ignore = "port: no needBigInteger()/elements(k)/getRandomSubset(k) API"]
    fn test_random_subset_empty_non_enumerable_component() {
        setup();
        let product = lazy(LazySet::SetOfTuples(vec![
            lazy(LazySet::Nat),
            Value::empty_set(),
        ]));
        assert_eq!(0, product.set_size().unwrap());
        // TODO: !needBigInteger(); elements(1).all().size() == 0;
        // getRandomSubset(1).size() == 0.
    }

    /// Java: tlc2.value.impl.SetOfTuplesValueTest#testRandomSubsetBeyondSetBound
    #[test]
    #[ignore = "port: no needBigInteger()/elements(k)/getRandomSubset(k) API"]
    fn test_random_subset_beyond_set_bound() {
        setup();
        let iv = Value::Interval(1, 200);
        let product = lazy(LazySet::SetOfTuples(vec![iv.clone(), iv.clone(), iv]));
        assert_eq!(8_000_000, product.set_size().unwrap());
        // TODO: !needBigInteger(); size() > TLCGlobals.setBound; elements(1000) is a
        // SubsetEnumerator yielding 1000 distinct members; getRandomSubset(1000).size() == 1000.
    }

    /// Java: tlc2.value.impl.SetOfTuplesValueTest#testRandomSubsetBeyondIntMaxValue
    #[test]
    #[ignore = "port: no needBigInteger()/elements(k)/getRandomSubset(k) API"]
    fn test_random_subset_beyond_int_max_value() {
        setup();
        let iv = Value::Interval(1, 4000);
        let product = lazy(LazySet::SetOfTuples(vec![iv.clone(), iv.clone(), iv]));
        assert!(
            product.set_size().is_err(),
            "size() has to overflow for a product of more than Integer.MAX_VALUE elements."
        );
        // TODO: needBigInteger(); elements(1000) is a BigIntegerSubsetEnumerator
        // yielding 1000 distinct members; getRandomSubset(1000).size() == 1000.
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
    #[ignore = "port: no Enumerable.elements(k) (random k-subset enumeration) API"]
    fn test_elements_int() {
        // TODO: for each parameter and fraction f in {0, .1, .2, .3, .4, .55, .625,
        // .775, .8, .9, 1}: k = ceil(size * f); elements(k).all() has exactly k
        // distinct values, each a member of the enumerable.
    }

    /// Java: tlc2.value.impl.SubsetEnumeratorTest#testGetRandomSubset
    #[test]
    #[ignore = "port: no Enumerable.getRandomSubset(k) API"]
    fn test_get_random_subset() {
        // TODO: for each parameter and fraction as above: getRandomSubset(k) has
        // size k, k distinct elements, each a member of the enumerable.
    }
}

// ========================================================= SubsetValueTest

mod subset_value_test {
    use super::*;

    const ABCDE: [&str; 5] = ["a", "b", "c", "d", "e"];

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE7F1
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (SubsetEnumerator) API"]
    fn test_random_subset_e7_f1() {
        // TODO: doTest(128, {"a".."g"}): SUBSET size 128; elements(128) is a
        // SubsetEnumerator yielding 128 distinct subsets.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE7F05
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (SubsetEnumerator) API"]
    fn test_random_subset_e7_f05() {
        // TODO: doTest(128, {"a".."g"}, 64)
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE6F1
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (SubsetEnumerator) API"]
    fn test_random_subset_e6_f1() {
        // TODO: doTest(64, {"a".."f"})
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F01
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (SubsetEnumerator) API"]
    fn test_random_subset_e5_f01() {
        // TODO: doTest(32, {"a".."e"}, 4)
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F025
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (SubsetEnumerator) API"]
    fn test_random_subset_e5_f025() {
        // TODO: doTest(32, {"a".."e"}, 8)
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F05
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (SubsetEnumerator) API"]
    fn test_random_subset_e5_f05() {
        // TODO: doTest(32, {"a".."e"}, 16)
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F075
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (SubsetEnumerator) API"]
    fn test_random_subset_e5_f075() {
        // TODO: doTest(32, {"a".."e"}, 24)
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE5F1
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (SubsetEnumerator) API"]
    fn test_random_subset_e5_f1() {
        // TODO: doTest(32, {"a".."e"})
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE32F1ENeg6
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (CoinTossingSubsetEnumerator) API"]
    fn test_random_subset_e32_f1_e_neg6() {
        // TODO: SUBSET 1..32 elements(2342) is a CoinTossingSubsetEnumerator;
        // numOfPicks - 100 <= #distinct <= numOfPicks.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetE17F1ENeg3
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (SubsetEnumerator) API"]
    fn test_random_subset_e17_f1_e_neg3() {
        // TODO: SUBSET 1..17 elements(4223) is a SubsetEnumerator yielding k distinct subsets.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetSubset16
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) API"]
    fn test_random_subset_subset16() {
        setup();
        let sv = subset(subset(set(strs(&["a", "b"]))));
        assert_eq!(16, sv.set_size().unwrap());
        // TODO: elements(16) yields 16 distinct values.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetSubset256
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) API"]
    fn test_random_subset_subset256() {
        setup();
        let sv = subset(subset(set(strs(&["a", "b", "c"]))));
        assert_eq!(256, sv.set_size().unwrap());
        // TODO: elements(256) yields 256 distinct values.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetSubset65536
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) API"]
    fn test_random_subset_subset65536() {
        setup();
        let sv = subset(subset(set(strs(&["a", "b", "c", "d"]))));
        assert_eq!(65536, sv.set_size().unwrap());
        // TODO: elements(65536) yields 65536 distinct values.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetSubsetNoOverflow
    #[test]
    #[ignore = "port: no SubsetValue.elements(k) (CoinTossingSubsetEnumerator) API"]
    fn test_random_subset_subset_no_overflow() {
        // TODO: SUBSET SUBSET {"a".."e"}: size() overflows; elements(2148) is a
        // CoinTossingSubsetEnumerator yielding 2148 distinct values.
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
    #[ignore = "port: no SubsetValue.numberOfKElements(k)/kElements(k) API"]
    fn test_k_subset_enumerator() {
        // TODO: S = SUBSET {"a","b","c","d"}: numberOfKElements(0..4) = 1, 4, 6, 4, 1;
        // kElements(0) yields {}; sorted kElements(1..4) yield the k-subsets in
        // lexicographic order ({a},{b},{c},{d}; {a,b},{a,c},{a,d},{b,c},{b,d},{c,d}; ...).
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testKSubsetEnumeratorNegative
    #[test]
    #[ignore = "port: no SubsetValue.kElements(k) API"]
    fn test_k_subset_enumerator_negative() {
        // TODO: kElements(-1).nextElement() == null
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testKSubsetEnumeratorGTCapacity
    #[test]
    #[ignore = "port: no SubsetValue.kElements(k) API"]
    fn test_k_subset_enumerator_gt_capacity() {
        // TODO: kElements(|S| + 1).nextElement() == null
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubset
    #[test]
    #[ignore = "port: no SubsetValue.numberOfKElements(k) API"]
    fn test_num_k_subset() {
        // TODO: |S| = 5: numberOfKElements(0..5) = 1, 5, 10, 10, 5, 1
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubset2
    #[test]
    #[ignore = "port: no SubsetValue.numberOfKElements(k) API"]
    fn test_num_k_subset2() {
        // TODO: |S| = 8: sum_k numberOfKElements(k) == 256
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubsetNeg
    #[test]
    #[ignore = "port: no SubsetValue.numberOfKElements(k) API"]
    fn test_num_k_subset_neg() {
        // TODO: numberOfKElements(-1) == 0
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubsetKGTN
    #[test]
    #[ignore = "port: no SubsetValue.numberOfKElements(k) API"]
    fn test_num_k_subset_kgtn() {
        // TODO: numberOfKElements(|S| + 1) == 0
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubsetUpTo62
    #[test]
    #[ignore = "port: no SubsetValue.numberOfKElements(k) API"]
    fn test_num_k_subset_up_to62() {
        // TODO: for i in 1..62: sum_{j=0..i} numberOfKElements(j) of SUBSET 1..i == 1L << i
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testNumKSubsetPreventsOverflow
    #[test]
    #[ignore = "port: no SubsetValue.numberOfKElements(k) API"]
    fn test_num_k_subset_prevents_overflow() {
        // TODO: SUBSET 1..64: numberOfKElements(0,1,2,62,63,64) = 1, 64, 2016, 2016, 64, 1;
        // numberOfKElements(32) == 1832624140942590534L;
        // SUBSET 1..67 numberOfKElements(33) throws IllegalArgumentException.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testUnrankKSubsets
    #[test]
    #[ignore = "port: no SubsetValue.getUnrank(k)/Unrank.subsetAt(i) API"]
    fn test_unrank_k_subsets() {
        // TODO: for k < 5: getUnrank(k).subsetAt(i), i < numberOfKElements(k), yields
        // distinct k-element subsets.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testUnrank16viaRank
    #[test]
    #[ignore = "port: no SubsetValue.getUnrank(k)/Unrank.subsetAt(i) API"]
    fn test_unrank16via_rank() {
        // TODO: SUBSET 1..16: all unranked k-subsets for k in 0..16 are 2^16 distinct values.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSetOfSubsets
    #[test]
    #[ignore = "port: no SubsetValue.getRandomSetOfSubsets(k, maxLength) API"]
    fn test_random_set_of_subsets() {
        // TODO: SUBSET 1..22 getRandomSetOfSubsets(23131, 10): size 23131 (also after
        // normalize()), every element has size <= 10.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSetOfSubsets300
    #[test]
    #[ignore = "port: no SubsetValue.getRandomSetOfSubsets(k, maxLength) API"]
    fn test_random_set_of_subsets300() {
        // TODO: SUBSET 1..300 getRandomSetOfSubsets(23071, 9): size 23071, elements <= 9.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSetOfSubsets400
    #[test]
    #[ignore = "port: no SubsetValue.getRandomSetOfSubsets(k, maxLength) API"]
    fn test_random_set_of_subsets400() {
        // TODO: SUBSET 1..400 getRandomSetOfSubsets(23077, 9): size 23077, elements <= 9.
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

    /// Java: tlc2.value.impl.SubsetValueTest#testKElementsAreNormalized
    #[test]
    #[ignore = "port: no SubsetValue.kElements(k) API"]
    fn test_k_elements_are_normalized() {
        // TODO: concatenation of kElements(k).all() for k = 0..6 of SUBSET 1..6 is the
        // normalized enumeration of SUBSET 1..6.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testKElementsMatchElementsNormalized
    #[test]
    #[ignore = "port: no SubsetValue.kElements(k) API"]
    fn test_k_elements_match_elements_normalized() {
        // TODO: elementsNormalized().all() == concatenation of kElements(k).all(), k = 0..6.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorK0
    #[test]
    #[ignore = "port: no KSubsetValue / elements(Ordering.RANDOMIZED) API"]
    fn test_random_subset_generator_k0() {
        // TODO: KSubsetValue(0, 1..10).elements(RANDOMIZED): 100 draws yield only {}.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorKNegative
    #[test]
    #[ignore = "port: no KSubsetValue / elements(Ordering.RANDOMIZED) API"]
    fn test_random_subset_generator_k_negative() {
        // TODO: KSubsetValue(-1, 1..2).elements(RANDOMIZED).nextElement() == null
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorKNplus1
    #[test]
    #[ignore = "port: no KSubsetValue / elements(Ordering.RANDOMIZED) API"]
    fn test_random_subset_generator_k_nplus1() {
        // TODO: KSubsetValue(3, 1..2).elements(RANDOMIZED).nextElement() == null
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorN10
    #[test]
    #[ignore = "port: no KSubsetValue / elements(Ordering.RANDOMIZED) API"]
    fn test_random_subset_generator_n10() {
        // TODO: KSubsetValue(3, 1..10).elements(RANDOMIZED): 1000 draws yield all
        // numberOfKElements(3) = 120 subsets.
    }

    /// Java: tlc2.value.impl.SubsetValueTest#testRandomSubsetGeneratorN100
    #[test]
    #[ignore = "port: no KSubsetValue / elements(Ordering.RANDOMIZED) API"]
    fn test_random_subset_generator_n100() {
        // TODO: KSubsetValue(3, 1..100).elements(RANDOMIZED): 100 draws are 100 distinct subsets.
    }
}

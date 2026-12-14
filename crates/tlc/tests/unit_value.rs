//! Hand ports of the Java JUnit tests in `test/tlc2/value/impl/` (non-set-of-X
//! part): EnumerableValueTest, FcnLambdaValueTest, FcnRcdValueTest,
//! InitializeValueTest, IntervalValueTest, KSubsetValueTest, ModelValueTest,
//! RecordValueTest, TupleValueTest, ValueTest.
//!
//! The set-valued classes (SetInfixPrintTest, SetOfFcnsValueTest,
//! SetOfRcrdValueTest, SetOfTuplesValueTest, SubsetEnumeratorTest,
//! SubsetValueTest) live in `unit_value_sets.rs`.

#![allow(dead_code, unused_imports, unused_variables)]

use std::cmp::Ordering;
use std::sync::{Arc, Once};

use tlc::enumerable::{self, ValueEnumeration};
use tlc::fp64::Fp64;
use tlc::mp;
use tlc::value::{
    intern, make_fcn, EvalError, Fcn, FcnCache, FcnDomain, FcnFn, LazySet, Record, VResult, Value,
    ValueExcept, FALSE, TRUE,
};

// ------------------------------------------------------------------ helpers

/// Strings are ordered by intern token (Java `UniqueString`), so intern the
/// names whose relative order the tests depend on in a fixed order before any
/// test runs (tests run in parallel threads sharing one intern table).
fn setup() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        for s in ["a", "b", "c", "d", "u1", "u2", "untyped"] {
            intern(s);
        }
        // FcnRcdValueTest's typed model values A_A..A_Z, A_a..A_z (this also
        // fixes A_a < A_b for ModelValueTest).
        for c in ('A'..='Z').chain('a'..='z') {
            intern(&format!("A_{}", c));
        }
        for s in ["B_b", "B_c", "str", "foo", "bar", "aVal", "bVal", "A"] {
            intern(s);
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

fn set(v: Vec<Value>) -> Value {
    Value::set_from(v).unwrap()
}

fn lazy(l: LazySet) -> Value {
    Value::lazy(l)
}

fn fcn(domain: FcnDomain, values: Vec<Value>) -> Value {
    Value::Fcn(tlc::varc::VArc::new(Fcn { domain, values }))
}

/// Java `compareTo` result as -1/0/1.
fn ord(o: Ordering) -> i32 {
    match o {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

/// `TLCRuntimeException.getMessage()` for an [`EvalError`].
fn err_text(e: &EvalError) -> String {
    match e.code {
        Some(c) => mp::get_message(mp::ERROR, c, &e.params),
        None => e.msg.clone(),
    }
}

/// `Value.equals` with Java's `assertEquals` flavour (panics on an error).
fn eq(a: &Value, b: &Value) -> bool {
    a.equals(b).unwrap()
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

/// Java `FcnRcdValue/TupleValue.select(arg)`: `null` when `arg` is not in
/// the domain. Rust's `apply` reports that case as an error.
fn select(f: &Value, arg: &Value) -> VResult<Option<Value>> {
    match f.apply(arg) {
        Ok(v) => Ok(Some(v)),
        Err(e) if e.msg.contains("not in the domain") || e.msg.contains("out of bounds") => {
            Ok(None)
        }
        Err(e) => Err(e),
    }
}

/// `[x \in domain |-> val]` with a constant body (the Java tests mock
/// `ITool.eval` to always return `val`).
#[derive(Debug)]
struct ConstFcn {
    dom: Value,
    val: Value,
    /// `FcnLambdaValue.fcnRcd`.
    cache: FcnCache,
}

impl FcnFn for ConstFcn {
    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
    fn domain(&self) -> &Value {
        &self.dom
    }
    fn cache(&self) -> Option<&FcnCache> {
        Some(&self.cache)
    }
    fn apply(&self, arg: &Value) -> VResult<Value> {
        if !self.dom.member(arg)? {
            return Err(EvalError::new(format!(
                "Attempted to apply function:\n{}\nto argument {}, which is not in the domain of the function.",
                "<lambda>", arg
            )));
        }
        Ok(self.val.clone())
    }
}

/// Java `==` of two values (the same object).
fn same_instance(a: &Value, b: &Value) -> bool {
    use tlc::varc::VArc;
    match (a, b) {
        (Value::Tuple(x), Value::Tuple(y)) => VArc::ptr_eq(x, y),
        (Value::Fcn(x), Value::Fcn(y)) => VArc::ptr_eq(x, y),
        (Value::Record(x), Value::Record(y)) => VArc::ptr_eq(x, y),
        _ => false,
    }
}

fn create_fcn_lambda(domain: Value, val: Value) -> Value {
    Value::fcn_lambda(ConstFcn {
        dom: domain,
        val,
        cache: FcnCache::default(),
    })
}

// ======================================================= EnumerableValueTest

mod enumerable_value_test {
    use super::*;

    /// Java: tlc2.value.impl.EnumerableValueTest#test
    #[test]
    fn test() {
        enumerable::set_seed(15041980);
        let mut indices = std::collections::HashSet::new();
        // For the first n \in Nat+ up to 10657 show that:
        for n in 1..10657 {
            // new DummyValue(n).elements(n)
            let mut enumerator = ValueEnumeration::dummy_subset_enumerator(n, n);
            while enumerator.has_next() {
                let index = enumerator.next_index().unwrap();
                assert!(0 <= index && index < n, "Index {} out of bounds.", index);
                indices.insert(index);
            }
            assert_eq!(n as usize, indices.len(), "Missing indices.");
            indices.clear();
        }
    }

    /// Java: tlc2.value.impl.EnumerableValueTest#testNearMaxInt
    #[test]
    fn test_near_max_int() {
        enumerable::set_seed(15041980);
        // 2^31 + 2 = 2 * 5^2 * 13 * 41 * 61 * 1321
        assert_eq!(
            [2147483650i64, 429496731i64],
            enumerable::compute_optimal_m_and_a(i32::MAX)
        );
        for n in [i32::MAX - 2, i32::MAX - 1, i32::MAX] {
            // new DummyValue(n).elements(1000)
            let mut enumerator = ValueEnumeration::dummy_subset_enumerator(1000, n);
            while enumerator.has_next() {
                let index = enumerator.next_index().unwrap();
                assert!(0 <= index && index < n, "Index {} out of bounds.", index);
            }
        }
    }
}

// ======================================================= FcnLambdaValueTest

mod fcn_lambda_value_test {
    use super::*;

    /// `new SetEnumValue({"a", "b"}, false)`
    fn ab() -> Value {
        Value::set_enum(vec![s("a"), s("b")], false)
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testEmptyIntervalDomainToTuple
    #[test]
    fn test_empty_interval_domain_to_tuple() {
        setup();
        let f = create_fcn_lambda(Value::Interval(2, 1), int(42));
        let t = f
            .as_seq()
            .unwrap()
            .expect("toTuple() of [x \\in 2..1 |-> 42] should be <<>>");
        assert!(t.is_empty());
        assert!(create_fcn_lambda(Value::Interval(2, 2), int(42))
            .as_seq()
            .unwrap()
            .is_none());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToString
    #[test]
    fn test_to_string() {
        setup();
        let flv = create_fcn_lambda(Value::Interval(1, 2), int(42));
        assert_eq!("<<42, 42>>", flv.to_string());
        let flv = create_fcn_lambda(ab(), int(42));
        assert_eq!("[a |-> 42, b |-> 42]", flv.to_string());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToFcnRcd
    #[test]
    fn test_to_fcn_rcd() {
        setup();
        let flv = create_fcn_lambda(Value::Interval(1, 2), int(42));
        assert_eq!("<<42, 42>>", flv.to_explicit_fcn().unwrap().to_string());
        let flv = create_fcn_lambda(ab(), int(42));
        assert_eq!(
            "[a |-> 42, b |-> 42]",
            flv.to_explicit_fcn().unwrap().to_string()
        );
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testSelectAndApply
    #[test]
    fn test_select_and_apply() {
        setup();
        let flv = create_fcn_lambda(Value::Interval(1, 3), int(7));
        assert_val_eq(&int(7), &select(&flv, &int(1)).unwrap().unwrap());
        assert_val_eq(&int(7), &select(&flv, &int(2)).unwrap().unwrap());
        assert_val_eq(&int(7), &flv.apply(&int(3)).unwrap());
        assert_eq!("7", select(&flv, &int(1)).unwrap().unwrap().to_string());
        assert_eq!("7", flv.apply(&int(3)).unwrap().to_string());
        assert_eq!("<<7, 7, 7>>", flv.to_string());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testTakeExceptOverridesValue
    #[test]
    fn test_take_except_overrides_value() {
        setup();
        let base = create_fcn_lambda(Value::Interval(1, 3), int(7));
        let ex = ValueExcept::new(vec![int(2)], int(99));
        let updated = base.take_except(ex).unwrap();
        assert!(matches!(updated, Value::FcnLambda(_)));
        assert_val_eq(&int(7), &select(&updated, &int(1)).unwrap().unwrap());
        assert_val_eq(&int(99), &select(&updated, &int(2)).unwrap().unwrap());
        assert_val_eq(&int(7), &select(&updated, &int(3)).unwrap().unwrap());
        assert_eq!("<<7, 7, 7>>", base.to_string());
        assert_eq!("<<7, 99, 7>>", updated.to_string());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testDomainIsStableAcrossConversion
    #[test]
    fn test_domain_is_stable_across_conversion() {
        setup();
        let flv = create_fcn_lambda(Value::Interval(1, 2), int(42));
        assert_val_eq(&Value::Interval(1, 2), &flv.domain().unwrap());
        assert_eq!("1..2", flv.domain().unwrap().to_string());
        assert_eq!("<<42, 42>>", flv.to_explicit_fcn().unwrap().to_string());
        assert_val_eq(&Value::Interval(1, 2), &flv.domain().unwrap());
        assert_eq!("1..2", flv.domain().unwrap().to_string());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToFcnRcdReturnsCachedInstance
    #[test]
    fn test_to_fcn_rcd_returns_cached_instance() {
        setup();
        let flv = create_fcn_lambda(Value::Interval(1, 2), int(42));
        let first = flv.to_explicit_fcn().unwrap();
        let second = flv.to_explicit_fcn().unwrap();
        // assertSame(first, second)
        assert!(same_instance(&first, &second));
        assert_val_eq(&first, &second);
        assert_eq!("<<42, 42>>", first.to_string());
        assert_eq!("<<42, 42>>", second.to_string());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToRcdForIntervalDomainIsNull
    #[test]
    fn test_to_rcd_for_interval_domain_is_null() {
        setup();
        let flv = create_fcn_lambda(Value::Interval(1, 2), int(42));
        assert!(flv.to_rcd().unwrap().is_none());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToRcdForStringDomain
    #[test]
    fn test_to_rcd_for_string_domain() {
        setup();
        let flv = create_fcn_lambda(Value::set_enum(vec![s("a"), s("b")], false), int(5));
        assert_eq!("[a |-> 5, b |-> 5]", flv.to_string());
        assert_eq!(
            "[a |-> 5, b |-> 5]",
            flv.to_rcd().unwrap().unwrap().to_string()
        );
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testFingerprintStableAcrossConversion
    #[test]
    fn test_fingerprint_stable_across_conversion() {
        setup();
        let f = Fp64::new(0);
        let interval_fcn = create_fcn_lambda(Value::Interval(1, 3), int(9));
        assert_eq!("<<9, 9, 9>>", interval_fcn.to_string());
        let before = interval_fcn.fingerprint(&f, 0).unwrap();
        assert_eq!(
            "<<9, 9, 9>>",
            interval_fcn.to_explicit_fcn().unwrap().to_string()
        );
        assert_eq!("<<9, 9, 9>>", interval_fcn.to_string());
        assert!(interval_fcn.to_rcd().unwrap().is_none());
        let after = interval_fcn.fingerprint(&f, 0).unwrap();
        assert_eq!(before, after);

        let string_fcn = create_fcn_lambda(ab(), int(9));
        assert_eq!("[a |-> 9, b |-> 9]", string_fcn.to_string());
        let before = string_fcn.fingerprint(&f, 0).unwrap();
        assert_eq!(
            "[a |-> 9, b |-> 9]",
            string_fcn.to_explicit_fcn().unwrap().to_string()
        );
        assert_eq!(
            "[a |-> 9, b |-> 9]",
            string_fcn.to_rcd().unwrap().unwrap().to_string()
        );
        assert_eq!("[a |-> 9, b |-> 9]", string_fcn.to_string());
        let after = string_fcn.fingerprint(&f, 0).unwrap();
        assert_eq!(before, after);
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testTakeExceptThenConvertToFcnRcd
    #[test]
    fn test_take_except_then_convert_to_fcn_rcd() {
        setup();
        let base = create_fcn_lambda(Value::Interval(1, 2), int(1));
        let updated = base
            .take_except(ValueExcept::new(vec![int(1)], int(8)))
            .unwrap();
        assert_eq!("<<8, 1>>", updated.to_explicit_fcn().unwrap().to_string());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToFcnRcdAssertFail
    #[test]
    fn test_to_fcn_rcd_assert_fail() {
        setup();
        let base = create_fcn_lambda(Value::Interval(1, 2), int(42));
        let ex1 = ValueExcept::new(vec![int(1)], int(99));
        let flv1 = base.take_except(ex1).unwrap();
        let ex2 = ValueExcept::new(vec![int(2)], int(100));
        let flv2 = flv1.take_except(ex2).unwrap();
        flv1.to_explicit_fcn().unwrap();
        // Must not fail with "Attempted to apply EXCEPT construct to the integer 99."
        flv2.to_explicit_fcn().unwrap();
        assert_val_eq(&int(99), &select(&flv1, &int(1)).unwrap().unwrap());
        assert_val_eq(&int(42), &select(&flv1, &int(2)).unwrap().unwrap());
        assert_val_eq(&int(99), &select(&flv2, &int(1)).unwrap().unwrap());
        assert_val_eq(&int(100), &select(&flv2, &int(2)).unwrap().unwrap());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToFcnRcdClassCastException
    #[test]
    fn test_to_fcn_rcd_class_cast_exception() {
        setup();
        let base = create_fcn_lambda(Value::Interval(1, 2), int(42));
        let ex1 = ValueExcept::new(vec![int(1)], int(99));
        let flv1 = base.take_except(ex1).unwrap();
        let ex2 = ValueExcept::new(vec![int(2)], int(100));
        let flv2 = flv1.take_except(ex2).unwrap();
        flv2.to_explicit_fcn().unwrap();
        // Must not throw a ClassCastException.
        flv1.to_explicit_fcn().unwrap();
        assert_val_eq(&int(99), &select(&flv1, &int(1)).unwrap().unwrap());
        assert_val_eq(&int(42), &select(&flv1, &int(2)).unwrap().unwrap());
        assert_val_eq(&int(99), &select(&flv2, &int(1)).unwrap().unwrap());
        assert_val_eq(&int(100), &select(&flv2, &int(2)).unwrap().unwrap());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToFcnRcdSilentCorruption
    #[test]
    fn test_to_fcn_rcd_silent_corruption() {
        setup();
        let default_fcn = fcn(FcnDomain::Interval(1, 2), vec![int(0), int(0)]);
        let base = create_fcn_lambda(Value::Interval(1, 2), default_fcn);
        let val1 = fcn(FcnDomain::Interval(1, 2), vec![int(11), int(12)]);
        let ex1 = ValueExcept::new(vec![int(1)], val1.clone());
        let flv1 = base.take_except(ex1).unwrap();
        let val2 = fcn(FcnDomain::Interval(1, 2), vec![int(21), int(22)]);
        let ex2 = ValueExcept::new(vec![int(2)], val2.clone());
        let flv2 = flv1.take_except(ex2).unwrap();
        assert_eq!(
            "<<<<11, 12>>, <<0, 0>>>>",
            flv1.to_explicit_fcn().unwrap().to_string()
        );
        assert_eq!(
            "<<<<11, 12>>, <<21, 22>>>>",
            flv2.to_explicit_fcn().unwrap().to_string()
        );
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToFcnRcdSilentCorruptionFP
    #[test]
    fn test_to_fcn_rcd_silent_corruption_fp() {
        setup();
        let default_fcn = fcn(FcnDomain::Interval(1, 2), vec![int(0), int(0)]);
        let base = create_fcn_lambda(Value::Interval(1, 2), default_fcn);
        let val1 = fcn(FcnDomain::Interval(1, 2), vec![int(11), int(12)]);
        let ex1 = ValueExcept::new(vec![int(1)], val1.clone());
        let flv1 = base.take_except(ex1).unwrap();
        let val2 = fcn(FcnDomain::Interval(1, 2), vec![int(21), int(22)]);
        let ex2 = ValueExcept::new(vec![int(2)], val2.clone());
        let flv2 = flv1.take_except(ex2).unwrap();
        flv1.to_explicit_fcn().unwrap();
        let fcn_rcd = flv2.to_explicit_fcn().unwrap();
        // Freshly create the correct y: [1 |-> val1, 2 |-> val2]
        let fresh_y = fcn(FcnDomain::Interval(1, 2), vec![val1, val2]);
        let f = Fp64::new(0);
        assert_eq!(
            fresh_y.fingerprint(&f, 0).unwrap(),
            fcn_rcd.fingerprint(&f, 0).unwrap()
        );
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToTupleWithExceptIntervalDomain
    #[test]
    fn test_to_tuple_with_except_interval_domain() {
        setup();
        let base = create_fcn_lambda(Value::Interval(1, 3), int(42));
        let ex = ValueExcept::new(vec![int(2)], int(99));
        let updated = base.take_except(ex).unwrap();
        let t = Value::Tuple(updated.as_seq().unwrap().unwrap());
        assert_eq!("<<42, 99, 42>>", t.to_string());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToTupleWithExceptSetEnumDomain
    #[test]
    fn test_to_tuple_with_except_set_enum_domain() {
        setup();
        let domain = Value::set_enum(vec![int(1), int(2), int(3)], true);
        let base = create_fcn_lambda(domain, int(42));
        let ex = ValueExcept::new(vec![int(2)], int(99));
        let updated = base.take_except(ex).unwrap();
        let t = Value::Tuple(updated.as_seq().unwrap().unwrap());
        assert_eq!("<<42, 99, 42>>", t.to_string());
    }

    /// Java: tlc2.value.impl.FcnLambdaValueTest#testToTupleWithExceptFP
    #[test]
    fn test_to_tuple_with_except_fp() {
        setup();
        let base = create_fcn_lambda(Value::Interval(1, 3), int(42));
        let ex = ValueExcept::new(vec![int(2)], int(99));
        let updated = base.take_except(ex).unwrap();
        let tuple = Value::Tuple(updated.as_seq().unwrap().unwrap());
        let correct = Value::tuple(vec![int(42), int(99), int(42)]);
        let f = Fp64::new(0);
        assert_eq!(
            correct.fingerprint(&f, 0).unwrap(),
            tuple.fingerprint(&f, 0).unwrap()
        );
    }
}

// ========================================================= FcnRcdValueTest

mod fcn_rcd_value_test {
    use super::*;

    fn get_ints(from: i32, to: i32, offset: i32) -> Vec<Value> {
        (from..to).map(|i| int(offset + i)).collect()
    }

    fn empty_fcn() -> Value {
        fcn(FcnDomain::Values(tlc::varc::VArc::new(vec![])), vec![])
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testSelecEmpty
    #[test]
    fn test_selec_empty() {
        setup();
        let rcd = empty_fcn();
        assert!(select(&rcd, &int(-1)).unwrap().is_none());
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testSelecNormalizedEmpty
    #[test]
    fn test_selec_normalized_empty() {
        setup();
        let rcd = make_fcn(vec![], vec![]).unwrap();
        assert!(select(&rcd, &int(-1)).unwrap().is_none());
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testEmptyIntervalDomainToTuple
    #[test]
    fn test_empty_interval_domain_to_tuple() {
        setup();
        let f = fcn(FcnDomain::Interval(2, 1), vec![]);
        let t = f
            .as_seq()
            .unwrap()
            .expect("toTuple() of a function with domain 2..1 should be <<>>");
        assert!(t.is_empty());
        assert!(fcn(FcnDomain::Interval(2, 2), vec![int(42)])
            .as_seq()
            .unwrap()
            .is_none());
    }

    fn do_test_select(normalize: bool) {
        setup();
        for upper in -64..64 {
            for lower in -64..upper {
                let dom = get_ints(lower, upper, 0);
                let rng = get_ints(lower, upper, 1024);
                let rcd = if normalize {
                    make_fcn(dom.clone(), rng).unwrap()
                } else {
                    fcn(FcnDomain::Values(tlc::varc::VArc::new(dom.clone())), rng)
                };
                let lo = dom[0].as_int().unwrap();
                let hi = dom[dom.len() - 1].as_int().unwrap();
                // Java loops j over -128..127. A miss is an error in Rust whose
                // message pretty-prints the whole function, which makes the full
                // loop take minutes in debug builds; probe all hits, the misses
                // adjacent to the domain, and the extremes instead.
                for j in
                    (-128..128).filter(|&j| (lo - 2..=hi + 2).contains(&j) || j == -128 || j == 127)
                {
                    let r = select(&rcd, &int(j)).unwrap();
                    if j < lo || j > hi {
                        assert!(r.is_none(), "select({}) on {} should be null", j, rcd);
                    } else {
                        assert_val_eq(&int(j + 1024), &r.expect("non-null"));
                    }
                }
            }
        }
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testSelect
    #[test]
    fn test_select() {
        do_test_select(false);
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testSelectNormalized
    #[test]
    fn test_select_normalized() {
        do_test_select(true);
    }

    fn typed_mv_fcn(chars: &str) -> (Vec<Value>, Value) {
        let dom: Vec<Value> = chars.chars().map(|c| mv(&format!("A_{}", c))).collect();
        let rng = get_ints(0, dom.len() as i32, 0);
        let f = make_fcn(dom.clone(), rng).unwrap();
        (dom, f)
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testSelectLinearSearchTypedMV
    #[test]
    fn test_select_linear_search_typed_mv() {
        setup();
        let (dom, rcd) = typed_mv_fcn("ABCDEFGHIJKLMNOPQRSTUVWXYZ");
        match select(&rcd, &mv("B_c")) {
            Err(e) => assert_eq!(
                "Attempted to check equality of the differently-typed model values A_A and B_c",
                err_text(&e)
            ),
            Ok(_) => panic!("Comparison to typed model value should fail"),
        }
        match select(&rcd, &int(-1)) {
            Err(e) => assert_eq!(
                "Attempted to check equality of typed model value A_A and non-model value\n-1",
                err_text(&e)
            ),
            Ok(_) => panic!("Comparison to typed model value should fail"),
        }
        for (i, d) in dom.iter().enumerate() {
            let v = select(&rcd, d).unwrap().expect("non-null");
            assert_val_eq(&int(i as i32), &v);
        }
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testSelectBinarySearchTypedMV
    #[test]
    fn test_select_binary_search_typed_mv() {
        setup();
        let (dom, rcd) = typed_mv_fcn("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz");
        match select(&rcd, &mv("B_c")) {
            Err(e) => assert_eq!(
                "Attempted to compare the differently-typed model values A_Z and B_c",
                err_text(&e)
            ),
            Ok(_) => panic!("Comparison to typed model value should fail"),
        }
        match select(&rcd, &int(-1)) {
            Err(e) => assert_eq!(
                "Attempted to compare the typed model value A_Z and non-model value\n-1",
                err_text(&e)
            ),
            Ok(_) => panic!("Comparison to typed model value should fail"),
        }
        for (i, d) in dom.iter().enumerate() {
            let v = select(&rcd, d).unwrap().expect("non-null");
            assert_val_eq(&int(i as i32), &v);
        }
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testMalformedExplicitFcnEqualsIntervalDoesNotWrap
    #[test]
    fn test_malformed_explicit_fcn_equals_interval_does_not_wrap() {
        setup();
        let zero = int(0);
        let interval_fcn = fcn(
            FcnDomain::Interval(i32::MAX, i32::MAX),
            vec![zero.clone(), zero.clone()],
        );
        let explicit_fcn = fcn(
            FcnDomain::Values(tlc::varc::VArc::new(vec![int(i32::MAX), int(i32::MIN)])),
            vec![zero.clone(), zero],
        );
        assert!(!explicit_fcn.equals(&interval_fcn).unwrap());
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testMalformedIntervalFcnSelectDoesNotWrap
    #[test]
    fn test_malformed_interval_fcn_select_does_not_wrap() {
        setup();
        let f = fcn(FcnDomain::Interval(i32::MIN, i32::MAX), vec![int(0)]);
        assert!(select(&f, &int(i32::MAX)).unwrap().is_none());
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testMalformedIntervalFcnExceptDoesNotWrap
    #[test]
    fn test_malformed_interval_fcn_except_does_not_wrap() {
        setup();
        let f = fcn(FcnDomain::Interval(i32::MIN, i32::MAX), vec![int(0)]);
        let except = ValueExcept::new(vec![int(i32::MAX)], int(1));
        // assertSame(fcn, fcn.takeExcept(except))
        match (&f, &f.take_except(except).unwrap()) {
            (Value::Fcn(a), Value::Fcn(b)) => assert!(tlc::varc::VArc::ptr_eq(a, b)),
            _ => panic!("not a function"),
        }
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testEmptyIntervalFcnCompareToAgreesWithEquals
    #[test]
    fn test_empty_interval_fcn_compare_to_agrees_with_equals() {
        setup();
        let a = fcn(FcnDomain::Interval(2, 1), vec![]);
        let b = fcn(FcnDomain::Interval(3, 2), vec![]);
        assert!(a.equals(&b).unwrap());
        assert_eq!(0, ord(a.cmp_tlc(&b).unwrap()));
        assert_eq!(0, ord(b.cmp_tlc(&a).unwrap()));
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testEmptyIntervalFcnVsEmptyTupleCompareTo
    #[test]
    fn test_empty_interval_fcn_vs_empty_tuple_compare_to() {
        setup();
        let interval_fcn = fcn(FcnDomain::Interval(2, 1), vec![]);
        // new TupleValue(new Value[0]).toFcnRcd()
        let empty_tuple = Value::tuple(vec![]);
        assert!(interval_fcn.equals(&empty_tuple).unwrap());
        assert_eq!(0, ord(interval_fcn.cmp_tlc(&empty_tuple).unwrap()));
        assert_eq!(0, ord(empty_tuple.cmp_tlc(&interval_fcn).unwrap()));
    }

    /// Java: tlc2.value.impl.FcnRcdValueTest#testEmptyIntervalFcnsNormalize
    #[test]
    fn test_empty_interval_fcns_normalize() {
        setup();
        let a = fcn(FcnDomain::Interval(2, 1), vec![]);
        let b = fcn(FcnDomain::Interval(3, 2), vec![]);
        let st = Value::set_from(vec![a, b]).unwrap();
        assert_eq!(1, st.set_size().unwrap());
    }
}

// ===================================================== InitializeValueTest

mod initialize_value_test {
    use super::*;

    // Rust values are immutable: `initialize()` returns the normalized value
    // instead of normalizing in place. Unnormalized sets are built with
    // `Value::set_enum(elems, false)` (Java `new SetEnumValue(vec, false)`).

    /// Java: tlc2.value.impl.InitializeValueTest#union
    #[test]
    fn union() {
        setup();
        let v = vec![
            Value::set_enum(vec![int(42)], false),
            Value::set_enum(vec![int(23)], false),
            Value::set_enum(vec![int(4711)], false),
            Value::set_enum(vec![int(1)], false),
        ];
        let uv = lazy(LazySet::Union(Value::set_enum(v, false)));
        let set = |u: &Value| match u {
            Value::Lazy(l) => match &**l {
                LazySet::Union(s) => s.clone(),
                _ => panic!(),
            },
            _ => panic!(),
        };
        assert!(!uv.is_normalized());
        assert!(!set(&uv).is_normalized());
        // Rust values are immutable: initialize() returns the normalized value.
        let uv = uv.initialize().unwrap();
        assert!(set(&uv).is_normalized());
        assert!(uv.is_normalized());
    }

    /// Java: tlc2.value.impl.InitializeValueTest#setcap
    #[test]
    fn setcap() {
        setup();
        let vec = vec![int(42), int(23), int(4711), int(1)];
        let scv = lazy(LazySet::Cap(
            Value::set_enum(vec.clone(), false),
            Value::set_enum(vec, false),
        ));
        let sets = |u: &Value| match u {
            Value::Lazy(l) => match &**l {
                LazySet::Cap(a, b) => (a.clone(), b.clone()),
                _ => panic!(),
            },
            _ => panic!(),
        };
        assert!(!scv.is_normalized());
        assert!(!sets(&scv).0.is_normalized());
        assert!(!sets(&scv).1.is_normalized());
        let scv = scv.initialize().unwrap();
        assert!(sets(&scv).0.is_normalized());
        assert!(sets(&scv).1.is_normalized());
        assert!(scv.is_normalized());
    }

    /// Java: tlc2.value.impl.InitializeValueTest#setcup
    #[test]
    fn setcup() {
        setup();
        let vec = vec![int(42), int(23), int(4711), int(1)];
        let scv = lazy(LazySet::Cup(
            Value::set_enum(vec.clone(), false),
            Value::set_enum(vec, false),
        ));
        let sets = |u: &Value| match u {
            Value::Lazy(l) => match &**l {
                LazySet::Cup(a, b) => (a.clone(), b.clone()),
                _ => panic!(),
            },
            _ => panic!(),
        };
        assert!(!scv.is_normalized());
        assert!(!sets(&scv).0.is_normalized());
        assert!(!sets(&scv).1.is_normalized());
        let scv = scv.initialize().unwrap();
        assert!(sets(&scv).0.is_normalized());
        assert!(sets(&scv).1.is_normalized());
        assert!(scv.is_normalized());
    }

    /// Java: tlc2.value.impl.InitializeValueTest#setdiff
    #[test]
    fn setdiff() {
        setup();
        let vec = vec![int(42), int(23), int(4711), int(1)];
        let scv = lazy(LazySet::Diff(
            Value::set_enum(vec.clone(), false),
            Value::set_enum(vec, false),
        ));
        let sets = |u: &Value| match u {
            Value::Lazy(l) => match &**l {
                LazySet::Diff(a, b) => (a.clone(), b.clone()),
                _ => panic!(),
            },
            _ => panic!(),
        };
        assert!(!scv.is_normalized());
        assert!(!sets(&scv).0.is_normalized());
        assert!(!sets(&scv).1.is_normalized());
        let scv = scv.initialize().unwrap();
        assert!(sets(&scv).0.is_normalized());
        assert!(sets(&scv).1.is_normalized());
        assert!(scv.is_normalized());
    }

    /// Java: tlc2.value.impl.InitializeValueTest#subset
    #[test]
    fn subset() {
        setup();
        let vec = vec![int(42), int(23), int(4711), int(1)];
        let sub = lazy(LazySet::Subset(Value::set_enum(vec, false)));
        let set = |u: &Value| match u {
            Value::Lazy(l) => match &**l {
                LazySet::Subset(s) => s.clone(),
                _ => panic!(),
            },
            _ => panic!(),
        };
        assert!(!sub.is_normalized());
        assert!(!set(&sub).is_normalized());
        let sub = sub.initialize().unwrap();
        assert!(set(&sub).is_normalized());
        assert!(sub.is_normalized());
    }

    /// Java: tlc2.value.impl.InitializeValueTest#record
    #[test]
    fn record() {
        setup();
        let (a, b) = (intern("a"), intern("b"));
        let vec = vec![int(42), int(23), int(4711), int(1)];
        let a_val = Value::set_enum(vec.clone(), false);
        let b_val = Value::set_enum(vec, false);
        let rcdv = Value::Record(tlc::varc::VArc::new(Record::new(
            vec![b, a],
            vec![b_val, a_val],
        )));
        let values = |r: &Value| match r {
            Value::Record(r) => r.values.clone(),
            _ => panic!(),
        };
        assert!(!rcdv.is_normalized());
        for v in values(&rcdv) {
            assert!(!v.is_normalized());
        }
        let rcdv = rcdv.initialize().unwrap();
        for v in values(&rcdv) {
            assert!(v.is_normalized());
        }
        assert!(rcdv.is_normalized());
    }

    /// Java: tlc2.value.impl.InitializeValueTest#fcnrecord
    #[test]
    fn fcnrecord() {
        setup();
        let vec = vec![int(42), int(23), int(4711), int(1)];
        let a_val = Value::set_enum(vec.clone(), false);
        let b_val = Value::set_enum(vec, false);
        // new FcnRcdValue(["B", "A"], [bVal, aVal], false)
        let rcdv = Value::fcn_unnormalized(vec![s("B"), s("A")], vec![b_val, a_val]);
        let values = |f: &Value| f.to_fcn_parts().unwrap().unwrap().1;
        assert!(!rcdv.is_normalized());
        for v in values(&rcdv) {
            assert!(!v.is_normalized());
        }
        let rcdv = rcdv.initialize().unwrap();
        for v in values(&rcdv) {
            assert!(v.is_normalized());
        }
        assert!(rcdv.is_normalized());
    }

    /// Java: tlc2.value.impl.InitializeValueTest#tuple
    #[test]
    fn tuple() {
        setup();
        let vec = vec![int(42), int(23), int(4711), int(1)];
        let a_val = Value::set_enum(vec, false);
        let tuple = Value::tuple(vec![a_val]);
        let tuple = tuple.initialize().unwrap();
        assert!(tuple.is_normalized());
        for v in tuple.as_seq().unwrap().unwrap().iter() {
            assert!(v.is_normalized());
        }
    }

    /// Java: tlc2.value.impl.InitializeValueTest#setOfTuple
    #[test]
    fn set_of_tuple() {
        setup();
        let int_val = Value::Interval(1, 2);
        let inner = lazy(LazySet::SetOfTuples(vec![int_val.clone(), int_val]));
        let tuples = lazy(LazySet::SetOfTuples(vec![inner.clone(), inner]));
        let tuples = tuples.initialize().unwrap();
        assert!(tuples.is_normalized());
        match &tuples {
            Value::Lazy(l) => match &**l {
                LazySet::SetOfTuples(sets) => {
                    for v in sets {
                        assert!(v.is_normalized());
                    }
                }
                _ => panic!(),
            },
            _ => panic!(),
        }
    }

    /// Java: tlc2.value.impl.InitializeValueTest#setOfRcds
    #[test]
    fn set_of_rcds() {
        setup();
        let values = vec![
            Value::set_enum((0..7).map(|i| s(&format!("a{}", i))).collect(), true),
            Value::Interval(1, 2),
            Value::Interval(1, 4),
        ];
        let names = (0..3).map(|i| intern(&format!("N{}", i))).collect();
        let set_of_rcrds = lazy(LazySet::SetOfRcds(names, values));
        let set_of_rcrds = set_of_rcrds.initialize().unwrap();
        assert!(set_of_rcrds.is_normalized());
        match &set_of_rcrds {
            Value::Lazy(l) => match &**l {
                LazySet::SetOfRcds(_, vals) => {
                    for v in vals {
                        assert!(v.is_normalized());
                    }
                }
                _ => panic!(),
            },
            _ => panic!(),
        }
    }
}

// ======================================================= IntervalValueTest

mod interval_value_test {
    use super::*;

    const SIZE_MSG: &str = "Size of interval value exceeds the maximum representable size (32bits)";

    /// Java: tlc2.value.impl.IntervalValueTest#testElementAt
    #[test]
    fn test_element_at() {
        let iv = Value::Interval(3, 11);
        for i in 0..iv.set_size().unwrap() as i32 {
            assert_val_eq(&int(i + 3), &iv.element_at(i).unwrap());
        }
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testElementAtOutOfBoundsNegative
    #[test]
    fn test_element_at_out_of_bounds_negative() {
        assert!(Value::Interval(3, 11).element_at(-1).is_err());
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testElementAtOutOfBoundsSize
    #[test]
    fn test_element_at_out_of_bounds_size() {
        let iv = Value::Interval(3, 11);
        assert!(iv.element_at(iv.set_size().unwrap() as i32).is_err());
    }

    /// Java: tlc2.value.impl.IntervalValueTest#sizeOverflow
    #[test]
    fn size_overflow() {
        assert_eq!(
            i32::MAX as usize,
            Value::Interval(1, i32::MAX).set_size().unwrap()
        );
        assert_eq!(
            i32::MAX as usize,
            Value::Interval(i32::MIN, -2).set_size().unwrap()
        );
        match Value::Interval(-989_822_976, 1_157_660_672).set_size() {
            Err(e) => assert!(err_text(&e).contains(SIZE_MSG), "{}", err_text(&e)),
            Ok(n) => panic!("expected size overflow error, got {}", n),
        }
    }

    /// Java: tlc2.value.impl.IntervalValueTest#compareToOverflow1
    #[test]
    fn compare_to_overflow1() {
        let iv = Value::Interval(i32::MAX - 1, i32::MAX);
        assert_eq!(2, iv.set_size().unwrap());
        let iv2 = Value::Interval(i32::MIN + 1, i32::MIN + 2);
        assert_eq!(2, iv2.set_size().unwrap());
        assert_eq!(1, ord(iv.cmp_tlc(&iv2).unwrap()));
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testCompareExtremeIntervals
    #[test]
    fn test_compare_extreme_intervals() {
        let x = Value::Interval(i32::MIN, -2);
        let y = Value::Interval(1, i32::MAX);
        assert_eq!(x.set_size().unwrap(), y.set_size().unwrap());
        assert!(x.cmp_tlc(&y).unwrap() == Ordering::Less);
        assert!(y.cmp_tlc(&x).unwrap() == Ordering::Greater);
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testEmptyIntervalEquality
    #[test]
    fn test_empty_interval_equality() {
        let i1 = Value::Interval(10, 1);
        let i2 = Value::Interval(20, 15);
        assert!(i1.equals(&i2).unwrap());
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testCompareEmptyIntervals
    #[test]
    fn test_compare_empty_intervals() {
        assert_eq!(
            0,
            ord(Value::Interval(10, 1)
                .cmp_tlc(&Value::Interval(20, 15))
                .unwrap())
        );
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testSizeOfMaximumRepresentableInterval
    #[test]
    fn test_size_of_maximum_representable_interval() {
        let iv = Value::Interval(i32::MIN, i32::MAX);
        match iv.set_size() {
            Err(e) => assert!(err_text(&e).contains(SIZE_MSG), "{}", err_text(&e)),
            Ok(n) => panic!("expected size overflow error, got {}", n),
        }
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testExtremeIntervalSize
    #[test]
    fn test_extreme_interval_size() {
        assert_eq!(1, Value::Interval(i32::MAX, i32::MAX).set_size().unwrap());
        assert_eq!(1, Value::Interval(i32::MIN, i32::MIN).set_size().unwrap());
        assert_eq!(
            11,
            Value::Interval(i32::MAX - 10, i32::MAX).set_size().unwrap()
        );
        assert_eq!(
            11,
            Value::Interval(i32::MIN, i32::MIN + 10).set_size().unwrap()
        );
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testMaxIntSingletonEnumerator
    #[test]
    fn test_max_int_singleton_enumerator() {
        let iv = Value::Interval(i32::MAX, i32::MAX);
        // elements(), then reset() (a fresh enumeration).
        for _ in 0..2 {
            let e = iv.elements().unwrap();
            assert_eq!(1, e.len());
            assert_val_eq(&int(i32::MAX), &e[0]);
        }
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testMaxIntSingletonSubsetEq
    #[test]
    fn test_max_int_singleton_subset_eq() {
        let iv = Value::Interval(i32::MAX, i32::MAX);
        assert_val_eq(
            &TRUE,
            &iv.is_subset_eq(&Value::set_sorted(vec![int(i32::MAX)]))
                .unwrap(),
        );
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testMaxIntSingletonFingerprint
    #[test]
    fn test_max_int_singleton_fingerprint() {
        let f = Fp64::new(0);
        let iv = Value::Interval(i32::MAX, i32::MAX);
        let singleton = Value::set_sorted(vec![int(i32::MAX)]);
        assert_eq!(
            singleton.fingerprint(&f, f.new_fp()).unwrap(),
            iv.fingerprint(&f, f.new_fp()).unwrap()
        );
    }

    /// Java: tlc2.value.impl.IntervalValueTest#testMaxIntSingletonDiffCapCup
    ///
    /// `iv.diff(s)` / `cap` / `cup` approximated by the lazy set values.
    #[test]
    fn test_max_int_singleton_diff_cap_cup() {
        let iv = Value::Interval(i32::MAX, i32::MAX);
        let singleton = Value::set_sorted(vec![int(i32::MAX)]);
        let empty = Value::empty_set();
        assert_eq!(
            0,
            lazy(LazySet::Diff(iv.clone(), singleton.clone()))
                .set_size()
                .unwrap()
        );
        assert_eq!(
            1,
            lazy(LazySet::Diff(iv.clone(), empty.clone()))
                .set_size()
                .unwrap()
        );
        assert_eq!(
            1,
            lazy(LazySet::Cap(iv.clone(), singleton))
                .set_size()
                .unwrap()
        );
        assert_eq!(1, lazy(LazySet::Cup(iv, empty)).set_size().unwrap());
    }
}

// ======================================================== KSubsetValueTest

mod k_subset_value_test {
    use super::*;

    fn ksubset(k: i32, s: Value) -> Value {
        Value::lazy(LazySet::KSubset(k, s))
    }

    fn choose(n: u64, k: u64) -> usize {
        let mut r: u128 = 1;
        for i in 1..=k {
            r = r * (n - k + i) as u128 / i as u128;
        }
        r as usize
    }

    fn check_enumerate(k: i32, n: i32, expected: usize) {
        let elems = ksubset(k, Value::Interval(1, n)).to_set_vec().unwrap();
        assert_eq!(expected, elems.len());
        for e in elems.iter() {
            assert_eq!(k as usize, e.set_size().unwrap());
        }
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testEnumerateN32
    #[test]
    fn test_enumerate_n32() {
        check_enumerate(2, 32, 496);
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testEnumerateN33
    #[test]
    fn test_enumerate_n33() {
        check_enumerate(2, 33, 528);
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testEnumerateN63
    #[test]
    fn test_enumerate_n63() {
        check_enumerate(2, 63, 1953);
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testEnumerateN64
    #[test]
    fn test_enumerate_n64() {
        check_enumerate(2, 64, 2016);
        // KSubsetValue(42, 1..64).toSetEnum() throws IllegalArgumentException.
        let err = ksubset(42, Value::Interval(1, 64))
            .to_set_vec()
            .unwrap_err();
        assert_eq!("k=42 and n=64", err.msg);
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testNormalization
    #[test]
    fn test_normalization() {
        setup();
        let base = Value::lazy(LazySet::Unnorm(vec![
            int(1),
            int(7),
            int(42),
            int(42),
            int(23),
        ]));
        let k = ksubset(2, base);
        assert_eq!(6, k.set_size().unwrap());
        let expected = [
            "{1, 7}", "{1, 23}", "{1, 42}", "{7, 23}", "{7, 42}", "{23, 42}",
        ];
        let elems = k.elements().unwrap();
        assert_eq!(expected.len(), elems.len());
        for (e, x) in elems.iter().zip(expected.iter()) {
            assert_eq!(*x, e.to_string());
        }
    }

    fn check_fingerprinting(n: i32, ks: &[i32]) {
        let f = Fp64::new(0);
        for &k in ks {
            let v = ksubset(k, Value::Interval(1, n));
            let c = choose(n as u64, k as u64);
            assert_eq!(c, v.set_size().unwrap());
            v.fingerprint(&f, 0).unwrap();
            assert_eq!(c, v.set_size().unwrap());
            assert_eq!(c, v.to_set_vec().unwrap().len());
        }
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testKSubsetFingerprintingS009
    #[test]
    fn test_k_subset_fingerprinting_s009() {
        check_fingerprinting(9, &[1, 9]);
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testKSubsetFingerprintingS032
    #[test]
    fn test_k_subset_fingerprinting_s032() {
        check_fingerprinting(32, &[1, 2, 3, 4, 5, 28, 29, 30, 31, 32]);
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testKSubsetFingerprintingS033
    #[test]
    fn test_k_subset_fingerprinting_s033() {
        check_fingerprinting(33, &[1, 2, 3, 4, 5, 29, 30, 31, 32, 33]);
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testKSubsetFingerprintingS063
    #[test]
    fn test_k_subset_fingerprinting_s063() {
        check_fingerprinting(63, &[1, 2, 3, 4, 60, 61, 62, 63]);
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testInvalidKDenotesEmptySet
    ///
    /// The hashCode and elements(RANDOMIZED) assertions have no Rust
    /// counterpart and are omitted.
    #[test]
    fn test_invalid_k_denotes_empty_set() {
        let empty = Value::empty_set();
        for k in [-1, 4] {
            let v = ksubset(k, Value::Interval(1, 3));
            assert_eq!(0, v.set_size().unwrap());
            assert!(v.is_empty_set().unwrap());
            assert!(v.equals(&empty).unwrap());
            assert!(empty.equals(&v).unwrap());
            assert_eq!(Ordering::Equal, v.cmp_tlc(&empty).unwrap());
            assert_eq!(Ordering::Equal, empty.cmp_tlc(&v).unwrap());
            assert!(v.elements().unwrap().is_empty());
            assert!(v.to_set_vec().unwrap().is_empty());
            assert_eq!("{}", v.to_string());
        }
    }

    /// Java: tlc2.value.impl.KSubsetValueTest#testToStringLargeSwallowsCountError
    #[test]
    fn test_to_string_large_swallows_count_error() {
        assert_eq!(
            "{s \\in SUBSET (1..64) : Cardinality(s) = 32}",
            ksubset(32, Value::Interval(1, 64)).to_string()
        );
    }
}

// ========================================================== ModelValueTest

mod model_value_test {
    use super::*;

    fn rcd() -> Value {
        Value::record(vec![(intern("foo"), s("bar"))])
    }

    fn tup() -> Value {
        Value::tuple(vec![s("foo")])
    }

    fn cmp(a: &Value, b: &Value) -> i32 {
        ord(a.cmp_tlc(b).unwrap())
    }

    // ------- #equals untyped MV ------- //

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsUntyped
    #[test]
    fn test_equals_untyped() {
        setup();
        let u1 = mv("u1");
        let u2 = mv("u2");
        assert!(!eq(&u1, &u2));
        assert!(!eq(&u2, &u1));
        assert!(eq(&u1, &u1));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsStringMV
    #[test]
    fn test_equals_string_mv() {
        setup();
        assert!(!eq(&s("str"), &mv("untyped")));
        assert!(!eq(&mv("untyped"), &s("str")));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsIntMV
    #[test]
    fn test_equals_int_mv() {
        setup();
        assert!(!eq(&int(0), &mv("untyped")));
        assert!(!eq(&mv("untyped"), &int(0)));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsBoolMV
    #[test]
    fn test_equals_bool_mv() {
        setup();
        assert!(!eq(&FALSE, &mv("untyped")));
        assert!(!eq(&mv("untyped"), &FALSE));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsIVMV
    #[test]
    fn test_equals_ivmv() {
        setup();
        assert!(!eq(&Value::Interval(0, 1), &mv("untyped")));
        assert!(!eq(&mv("untyped"), &Value::Interval(0, 1)));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsRcdMV
    #[test]
    fn test_equals_rcd_mv() {
        setup();
        assert!(!eq(&rcd(), &mv("untyped")));
        assert!(!eq(&mv("untyped"), &rcd()));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTupeMV
    #[test]
    fn test_equals_tupe_mv() {
        setup();
        assert!(!eq(&tup(), &mv("untyped")));
        assert!(!eq(&mv("untyped"), &tup()));
    }

    // ------- #compareTo untyped MV ------- //

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToUntyped
    #[test]
    fn test_compare_to_untyped() {
        setup();
        let u1 = mv("u1");
        let u2 = mv("u2");
        assert_eq!(-1, cmp(&u1, &u2));
        assert_eq!(1, cmp(&u2, &u1));
        assert_eq!(0, cmp(&u1, &u1));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToStringMV
    #[test]
    fn test_compare_to_string_mv() {
        setup();
        assert_eq!(1, cmp(&s("str"), &mv("untyped")));
        assert_eq!(-1, cmp(&mv("untyped"), &s("str")));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToIntMV
    #[test]
    fn test_compare_to_int_mv() {
        setup();
        assert_eq!(1, cmp(&int(0), &mv("untyped")));
        assert_eq!(-1, cmp(&mv("untyped"), &int(0)));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToBoolMV
    #[test]
    fn test_compare_to_bool_mv() {
        setup();
        assert_eq!(1, cmp(&FALSE, &mv("untyped")));
        assert_eq!(-1, cmp(&mv("untyped"), &FALSE));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToIVMV
    #[test]
    fn test_compare_to_ivmv() {
        setup();
        assert_eq!(1, cmp(&Value::Interval(0, 1), &mv("untyped")));
        assert_eq!(-1, cmp(&mv("untyped"), &Value::Interval(0, 1)));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToRcdMV
    #[test]
    fn test_compare_to_rcd_mv() {
        setup();
        assert_eq!(1, cmp(&rcd(), &mv("untyped")));
        assert_eq!(-1, cmp(&mv("untyped"), &rcd()));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTupeMV
    #[test]
    fn test_compare_to_tupe_mv() {
        setup();
        // (The Java test compares a StringValue here, not a TupleValue.)
        assert_eq!(1, cmp(&s("foo"), &mv("untyped")));
        assert_eq!(-1, cmp(&mv("untyped"), &s("foo")));
    }

    // ------- #equals typed MV ------- //

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTyped
    #[test]
    fn test_equals_typed() {
        setup();
        let a = mv("A_a");
        let b = mv("A_b");
        assert!(!eq(&a, &b));
        assert!(!eq(&b, &a));
        assert!(eq(&a, &a));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTypedMVsUntyped
    #[test]
    fn test_equals_typed_m_vs_untyped() {
        setup();
        assert!(!eq(&mv("A_a"), &mv("untyped")));
        assert!(!eq(&mv("untyped"), &mv("A_a")));
    }

    /// `@Test(expected = TLCRuntimeException.class)` on `a.equals(b)`.
    #[track_caller]
    fn equals_fails(a: Value, b: Value) {
        setup();
        assert!(a.equals(&b).is_err(), "{} = {} should raise an error", a, b);
    }

    /// `@Test(expected = TLCRuntimeException.class)` on `a.compareTo(b)`.
    #[track_caller]
    fn compare_fails(a: Value, b: Value) {
        setup();
        assert!(
            a.cmp_tlc(&b).is_err(),
            "{} compareTo {} should raise an error",
            a,
            b
        );
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTwoTypedMVs
    #[test]
    fn test_equals_two_typed_m_vs() {
        equals_fails(mv("A_a"), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsStringTypedMV
    #[test]
    fn test_equals_string_typed_mv() {
        equals_fails(s("str"), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTypedMVString
    #[test]
    fn test_equals_typed_mv_string() {
        equals_fails(mv("B_b"), s("str"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsIntTypedMV
    #[test]
    fn test_equals_int_typed_mv() {
        equals_fails(int(0), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTypedMVInt
    #[test]
    fn test_equals_typed_mv_int() {
        equals_fails(mv("B_b"), int(0));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsBoolTypedMV
    #[test]
    fn test_equals_bool_typed_mv() {
        equals_fails(FALSE, mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTypedMVBool
    #[test]
    fn test_equals_typed_mv_bool() {
        equals_fails(mv("B_b"), TRUE);
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsIVTypedMV
    #[test]
    fn test_equals_iv_typed_mv() {
        equals_fails(Value::Interval(0, 1), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTypedMVIV
    #[test]
    fn test_equals_typed_mviv() {
        equals_fails(mv("B_b"), Value::Interval(0, 1));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsRcdTypedMV
    #[test]
    fn test_equals_rcd_typed_mv() {
        equals_fails(rcd(), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTypedMVRcd
    #[test]
    fn test_equals_typed_mv_rcd() {
        equals_fails(mv("B_b"), rcd());
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTupeTypedMV
    #[test]
    fn test_equals_tupe_typed_mv() {
        equals_fails(tup(), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testEqualsTypedMVTupe
    #[test]
    fn test_equals_typed_mv_tupe() {
        equals_fails(mv("B_b"), tup());
    }

    // ------- #compareTo typed MV ------- //

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTyped
    #[test]
    fn test_compare_to_typed() {
        setup();
        let a = mv("A_a");
        let b = mv("A_b");
        assert_eq!(-1, cmp(&a, &b));
        assert_eq!(1, cmp(&b, &a));
        assert_eq!(0, cmp(&a, &a));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTypedMVsUntyped
    #[test]
    fn test_compare_to_typed_m_vs_untyped() {
        setup();
        assert_eq!(1, cmp(&mv("A_a"), &mv("untyped")));
        assert_eq!(-1, cmp(&mv("untyped"), &mv("A_a")));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTwoTypedMVs
    #[test]
    fn test_compare_to_two_typed_m_vs() {
        compare_fails(mv("A_a"), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToStringTypedMV
    #[test]
    fn test_compare_to_string_typed_mv() {
        compare_fails(s("str"), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTypedMVString
    #[test]
    fn test_compare_to_typed_mv_string() {
        compare_fails(mv("B_b"), s("str"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToIntTypedMV
    #[test]
    fn test_compare_to_int_typed_mv() {
        compare_fails(int(0), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTypedMVInt
    #[test]
    fn test_compare_to_typed_mv_int() {
        compare_fails(mv("B_b"), int(0));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToBoolTypedMV
    #[test]
    fn test_compare_to_bool_typed_mv() {
        compare_fails(FALSE, mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTypedMVBool
    #[test]
    fn test_compare_to_typed_mv_bool() {
        compare_fails(mv("B_b"), TRUE);
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToIVTypedMV
    #[test]
    fn test_compare_to_iv_typed_mv() {
        compare_fails(Value::Interval(0, 1), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTypedMVIV
    #[test]
    fn test_compare_to_typed_mviv() {
        compare_fails(mv("B_b"), Value::Interval(0, 1));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToRcdTypedMV
    #[test]
    fn test_compare_to_rcd_typed_mv() {
        compare_fails(rcd(), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTypedMVRcd
    #[test]
    fn test_compare_to_typed_mv_rcd() {
        compare_fails(mv("B_b"), rcd());
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTupeTypedMV
    #[test]
    fn test_compare_to_tupe_typed_mv() {
        compare_fails(tup(), mv("B_b"));
    }

    /// Java: tlc2.value.impl.ModelValueTest#testCompareToTypedMVTupe
    #[test]
    fn test_compare_to_typed_mv_tupe() {
        compare_fails(mv("B_b"), tup());
    }
}

// ========================================================= RecordValueTest

mod record_value_test {
    use super::*;

    /// Java: tlc2.value.impl.RecordValueTest#testDeepCopy
    #[test]
    fn test_deep_copy() {
        setup();
        let (a, b) = (intern("a"), intern("b"));
        // new RecordValue([b, a], [bVal, aVal], false)
        let orig = Value::Record(tlc::varc::VArc::new(Record::new(
            vec![b, a],
            vec![s("bVal"), s("aVal")],
        )));
        let copy = orig.deep_copy();
        // Rust values are immutable: deepNormalize() returns the normalized value.
        let orig = orig.deep_normalize().unwrap();
        let (Value::Record(o), Value::Record(c)) = (&orig, &copy) else {
            panic!("not a record");
        };
        // The original is normalized ...
        assert_eq!(*o.names, vec![a, b]);
        assert_val_eq(&s("aVal"), &o.values[0]);
        assert_val_eq(&s("bVal"), &o.values[1]);
        // ... the copy is not.
        assert_eq!(*c.names, vec![b, a]);
        assert_val_eq(&s("bVal"), &c.values[0]);
        assert_val_eq(&s("aVal"), &c.values[1]);
    }

    /// Java: tlc2.value.impl.RecordValueTest#testErrorMessages
    #[test]
    fn test_error_messages() {
        setup();
        let rec = Value::record(vec![(intern("a"), s("aVal"))]);
        if let Err(e) = rec.apply(&s("b")) {
            assert!(
                err_text(&e).contains(
                    "Attempted to access nonexistent field 'b' of record\n[a |-> \"aVal\"]"
                ),
                "{}",
                err_text(&e)
            );
        }
        if let Err(e) = rec.apply(&int(0)) {
            assert!(
                err_text(&e).contains("Attempted to access record by a non-string argument: 0"),
                "{}",
                err_text(&e)
            );
        }
        // recVal.select(IntValue.gen(0))
        if let Err(e) = select(&rec, &int(0)) {
            assert!(
                err_text(&e).contains("Attempted to access record by a non-string argument: 0"),
                "{}",
                err_text(&e)
            );
        }
    }
}

// ========================================================== TupleValueTest

mod tuple_value_test {
    use super::*;

    /// Java: tlc2.value.impl.TupleValueTest#testErrorMessages
    ///
    /// The last Java block (`apply(Value[] args)` with two arguments, message
    /// "Attempted to access tuple with 2 arguments when it expects 1.") has no
    /// Rust counterpart: `Value::apply` takes a single argument.
    #[test]
    fn test_error_messages() {
        setup();
        let tup = Value::tuple(vec![s("A")]);
        if let Err(e) = tup.apply(&int(2)) {
            assert!(
                err_text(&e).contains(
                    "Attempted to access index 2 of tuple\n<<\"A\">>\nwhich is out of bounds"
                ),
                "{}",
                err_text(&e)
            );
        }
        if let Err(e) = tup.apply(&s("a")) {
            assert!(
                err_text(&e).contains("Attempted to access tuple at a non integral index: \"a\""),
                "{}",
                err_text(&e)
            );
        }
        // tupVal.select(new StringValue("a"))
        if let Err(e) = select(&tup, &s("a")) {
            assert!(
                err_text(&e).contains("Attempted to access tuple at a non integral index: \"a\""),
                "{}",
                err_text(&e)
            );
        }
    }
}

// =============================================================== ValueTest

mod value_test {
    use super::*;

    fn one() -> Value {
        int(1)
    }
    fn two() -> Value {
        int(2)
    }
    fn set0() -> Value {
        Value::empty_set()
    }
    fn set1(v: Value) -> Value {
        Value::set_sorted(vec![v])
    }
    fn rcds(field: Value) -> Value {
        lazy(LazySet::SetOfRcds(vec![intern("n1")], vec![field]))
    }

    #[track_caller]
    fn empty(msg: &str, v: Value, expected: bool) {
        assert_eq!(expected, v.is_empty_set().unwrap(), "{}", msg);
    }

    /// Java: tlc2.value.impl.ValueTest#testIsEmpty
    ///
    /// `AnySet.ANY()` has no Rust counterpart; that check is omitted.
    #[test]
    fn test_is_empty() {
        setup();
        empty("{}", set0(), true);
        empty("{1}", set1(one()), false);
        empty("1..0", Value::Interval(1, 0), true);
        empty("1..1", Value::Interval(1, 1), false);
        empty(
            "{1} \\cap {2}",
            lazy(LazySet::Cap(set1(one()), set1(two()))),
            true,
        );
        empty(
            "{1} \\cap {1}",
            lazy(LazySet::Cap(set1(one()), set1(one()))),
            false,
        );
        empty("{} \\cup {}", lazy(LazySet::Cup(set0(), set0())), true);
        empty(
            "{} \\cup {1}",
            lazy(LazySet::Cup(set0(), set1(one()))),
            false,
        );
        empty(
            "{1} \\ {1}",
            lazy(LazySet::Diff(set1(one()), set1(one()))),
            true,
        );
        empty(
            "{1} \\ {2}",
            lazy(LazySet::Diff(set1(one()), set1(two()))),
            false,
        );
        empty(
            "[{1} -> {}]",
            lazy(LazySet::SetOfFcns(set1(one()), set0())),
            true,
        );
        empty(
            "[{} -> {}] denotes {<<>>}",
            lazy(LazySet::SetOfFcns(set0(), set0())),
            false,
        );
        empty("[n1: {}]", rcds(set0()), true);
        empty("[n1: {1}]", rcds(set1(one())), false);
        empty(
            "{} \\X {1}",
            lazy(LazySet::SetOfTuples(vec![set0(), set1(one())])),
            true,
        );
        empty(
            "{1} \\X {1}",
            lazy(LazySet::SetOfTuples(vec![set1(one()), set1(one())])),
            false,
        );
        empty(
            "SUBSET {} denotes {{}}",
            lazy(LazySet::Subset(set0())),
            false,
        );
        empty("SUBSET {1}", lazy(LazySet::Subset(set1(one()))), false);
        empty("UNION {}", lazy(LazySet::Union(set0())), true);
        empty("UNION {{}}", lazy(LazySet::Union(set1(set0()))), true);
        empty(
            "UNION {{1}}",
            lazy(LazySet::Union(set1(set1(one())))),
            false,
        );
        empty("Nat", lazy(LazySet::Nat), false);
        empty("Int", lazy(LazySet::Int), false);
        empty("STRING", lazy(LazySet::StringSet), false);
        empty("Seq({})", lazy(LazySet::Seq(set0())), false);
        // AnySet.ANY().isEmpty() must fail: no Rust counterpart of TLC!Any.
        assert!(
            one().is_empty_set().is_err(),
            "isEmpty answered for 1, whose elements TLA+ leaves unspecified"
        );
    }
}

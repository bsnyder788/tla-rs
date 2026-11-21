//! Hand ports of the Java JUnit tests of TLC's Java overrides of the standard
//! modules (`test/tlc2/module/`): SequencesTest, RandomizationTest and
//! TLCTest (`tlc::modules`, the port of `tlc2.module.*`).
//!
//! Java calls the static override methods (`Sequences.Head(v)`, ...)
//! directly; the Rust counterpart is `tlc::modules::eval_builtin` with the
//! operator's `Bi`, evaluated in an (empty) spec context.

use std::collections::HashMap;
use std::sync::{Arc, Once};

use tlc::builtins::Bi;
use tlc::compile::Spec;
use tlc::ec;
use tlc::eval::{Ctx, StateView};
use tlc::value::{EvalError, Fcn, FcnDomain, LazySet, VResult, Value};

// ------------------------------------------------------------------ helpers

/// An empty spec (`module_names` decides e.g. whether the Integers overrides
/// replace the Naturals ones).
fn spec(modules: &[&str]) -> Arc<Spec> {
    Arc::new(Spec {
        module_names: modules.iter().map(|m| m.to_string()).collect(),
        root_module: "Test".into(),
        vars: vec![],
        consts: vec![],
        ops: vec![],
        root_ops: HashMap::new(),
        root_values: HashMap::new(),
        assumes: vec![],
        user_ops: vec![],
        const_plan: vec![],
    })
}

/// The Java override of `b` applied to `args` (e.g. `Sequences.Head(s)`).
fn call(b: Bi, args: Vec<Value>) -> VResult<Value> {
    let sp = spec(&[
        "Naturals",
        "Sequences",
        "FiniteSets",
        "TLC",
        "Randomization",
    ]);
    let ctx = Ctx::new(&sp, StateView::None, StateView::None);
    tlc::modules::eval_builtin(&ctx, b, args)
}

/// `EvalException.getErrorCode()`.
#[track_caller]
fn error_code(r: VResult<Value>) -> i32 {
    match r {
        Ok(v) => panic!("fail(): expected an EvalException, got {}", v),
        Err(e) => {
            assert!(e.eval_exception, "not an EvalException: {:?}", e);
            e.code.unwrap_or(ec::GENERAL)
        }
    }
}

/// `EvalException.getMessage()`.
#[track_caller]
fn error_message(r: VResult<Value>) -> String {
    match r {
        Ok(v) => panic!("fail(): expected an EvalException, got {}", v),
        Err(e) => {
            assert!(e.eval_exception, "not an EvalException: {:?}", e);
            msg(&e)
        }
    }
}

fn msg(e: &EvalError) -> String {
    tlc::checker::error_text(e)
}

fn int(i: i32) -> Value {
    Value::Int(i)
}

fn s(x: &str) -> Value {
    Value::str(x)
}

fn tuple(v: Vec<Value>) -> Value {
    Value::tuple(v)
}

/// `Naturals.Nat()`.
fn nat() -> Value {
    Value::Lazy(Arc::new(LazySet::Nat))
}

/// `new SetEnumValue()`.
fn empty_set() -> Value {
    Value::empty_set()
}

/// `((StringValue) v).val` equals `UniqueString.of(expected)`.
#[track_caller]
fn assert_string_value(expected: &str, v: &Value) {
    match v {
        Value::Str(u) => assert_eq!(u.as_str(), expected),
        _ => panic!("not a StringValue: {}", v),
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

// ============================================================ SequencesTest

mod sequences_test {
    use super::*;

    const GRINNING_FACE: &str = "\u{1F600}";

    /// Java: `tlc2.module.SequencesTest#testTailString`
    #[test]
    fn test_tail_string() {
        let v = call(Bi::Tail, vec![s("abc")]).unwrap();
        assert_string_value("bc", &v);
    }

    /// Java: `tlc2.module.SequencesTest#testHeadString`
    #[test]
    fn test_head_string() {
        assert_eq!(
            ec::TLC_MODULE_ONE_ARGUMENT_ERROR,
            error_code(call(Bi::Head, vec![s("a")]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testHeadStringEmpty`
    #[test]
    fn test_head_string_empty() {
        assert_eq!(
            ec::TLC_MODULE_ONE_ARGUMENT_ERROR,
            error_code(call(Bi::Head, vec![s("")]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testAppendString`
    #[test]
    fn test_append_string() {
        assert_eq!(
            ec::TLC_MODULE_EVALUATING,
            error_code(call(Bi::Append, vec![s(""), s("a")]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testAppendString2`
    #[test]
    fn test_append_string2() {
        assert_eq!(
            ec::TLC_MODULE_EVALUATING,
            error_code(call(Bi::Append, vec![s("abc"), s("d")]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testAppendStringNonString`
    #[test]
    fn test_append_string_non_string() {
        assert_eq!(
            ec::TLC_MODULE_EVALUATING,
            error_code(call(Bi::Append, vec![s(""), int(0)]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testConcatStringToSeq`
    #[test]
    fn test_concat_string_to_seq() {
        assert_eq!(
            ec::TLC_MODULE_EVALUATING,
            error_code(call(Bi::Concat, vec![tuple(vec![s("abc")]), s("d")]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testConcatSeqToString`
    #[test]
    fn test_concat_seq_to_string() {
        assert_eq!(
            ec::TLC_MODULE_EVALUATING,
            error_code(call(Bi::Concat, vec![s("abc"), tuple(vec![s("d")])]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testConcatStringToString`
    #[test]
    fn test_concat_string_to_string() {
        let v = call(Bi::Concat, vec![s("abc"), s("d")]).unwrap();
        assert_string_value("abcd", &v);
    }

    /// Java: `tlc2.module.SequencesTest#testConcatIntToSeq`
    #[test]
    fn test_concat_int_to_seq() {
        assert_eq!(
            ec::TLC_MODULE_EVALUATING,
            error_code(call(Bi::Concat, vec![tuple(vec![s("abc")]), int(1)]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testConcatSeqToInt`
    #[test]
    fn test_concat_seq_to_int() {
        assert_eq!(
            ec::TLC_MODULE_EVALUATING,
            error_code(call(Bi::Concat, vec![int(1), tuple(vec![s("d")])]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testConcatIntToInt`
    #[test]
    fn test_concat_int_to_int() {
        assert_eq!(
            ec::TLC_MODULE_EVALUATING,
            error_code(call(Bi::Concat, vec![int(1), int(1)]))
        );
    }

    /// Java: `tlc2.module.SequencesTest#testSubseq`
    #[test]
    fn test_subseq() {
        let v = call(Bi::SubSeq, vec![s("abc"), int(1), int(1)]).unwrap();
        assert_string_value("a", &v);
    }

    /// Java: `tlc2.module.SequencesTest#testLenString`
    #[test]
    fn test_len_string() {
        assert_val_eq(&int(0), &call(Bi::Len, vec![s("")]).unwrap());
        assert_val_eq(&int(3), &call(Bi::Len, vec![s("abc")]).unwrap());
        assert_val_eq(&int(7), &call(Bi::Len, vec![s("a\\b\"c\nd")]).unwrap());
    }

    /// Java: `tlc2.module.SequencesTest#testLenStringSurrogatePair`
    #[test]
    #[ignore = "ignored in Java: Len, Tail, and SubSeq count UTF-16 chars, not characters"]
    fn test_len_string_surrogate_pair() {
        assert_val_eq(&int(1), &call(Bi::Len, vec![s(GRINNING_FACE)]).unwrap());
        assert_val_eq(
            &int(2),
            &call(Bi::Len, vec![s(&format!("{}!", GRINNING_FACE))]).unwrap(),
        );
    }

    /// Java: `tlc2.module.SequencesTest#testTailStringSurrogatePair`
    #[test]
    #[ignore = "ignored in Java: Len, Tail, and SubSeq count UTF-16 chars, not characters"]
    fn test_tail_string_surrogate_pair() {
        let v = call(Bi::Tail, vec![s(&format!("{}!", GRINNING_FACE))]).unwrap();
        assert_string_value("!", &v);
    }

    /// Java: `tlc2.module.SequencesTest#testSubseqStringSurrogatePair`
    #[test]
    #[ignore = "ignored in Java: Len, Tail, and SubSeq count UTF-16 chars, not characters"]
    fn test_subseq_string_surrogate_pair() {
        let v = call(
            Bi::SubSeq,
            vec![s(&format!("{}!", GRINNING_FACE)), int(1), int(1)],
        )
        .unwrap();
        assert_string_value(GRINNING_FACE, &v);
    }
}

// ========================================================= RandomizationTest

mod randomization_test {
    use super::*;

    /// `@BeforeClass setup()`: `RandomEnumerableValues.setSeed(15041980L)`.
    fn setup() {
        static ONCE: Once = Once::new();
        ONCE.call_once(|| tlc::modules::set_random_seed(15041980));
    }

    fn interval(lo: i32, hi: i32) -> Value {
        Value::Interval(lo, hi)
    }

    fn random_subset(k: Value, s: Value) -> VResult<Value> {
        setup();
        call(Bi::RandomSubset, vec![k, s])
    }

    fn random_subset_set(k: Value, p: Value, s: Value) -> VResult<Value> {
        setup();
        call(Bi::RandomSubsetSet, vec![k, p, s])
    }

    fn random_set_of_subsets(k: Value, n: Value, s: Value) -> VResult<Value> {
        setup();
        call(Bi::RandomSetOfSubsets, vec![k, n, s])
    }

    #[track_caller]
    fn assert_message_contains(r: VResult<Value>, expected: &str) {
        let m = error_message(r);
        assert!(
            m.contains(expected),
            "{:?} does not contain {:?}",
            m,
            expected
        );
    }

    /// Java: `tlc2.module.RandomizationTest#testRandomSubsetNonFinite`
    #[test]
    fn test_random_subset_non_finite() {
        assert_message_contains(
            random_subset(int(23), nat()),
            "The second argument of RandomSubset should be a a finite set, but instead it is:\nNat",
        );
    }

    /// Java: `tlc2.module.RandomizationTest#testV1Valid`
    #[test]
    fn test_v1_valid() {
        let random_subset = random_subset_set(int(42), s("0.1"), interval(1, 42)).unwrap();
        assert_eq!(42, random_subset.set_size().unwrap());
    }

    /// Java: `tlc2.module.RandomizationTest#testV2Larger1`
    #[test]
    fn test_v2_larger1() {
        assert_message_contains(random_subset_set(int(23), s("1.1"), interval(1, 42)), "1.1");
    }

    /// Java: `tlc2.module.RandomizationTest#testSetNonFinite`
    #[test]
    fn test_set_non_finite() {
        assert_message_contains(
            random_subset_set(int(23), s("1.0"), nat()),
            "The third argument of RandomSubsetSetProbability should be a finite set, but instead it is:\nNat",
        );
    }

    /// Java: `tlc2.module.RandomizationTest#testV1Negative`
    #[test]
    fn test_v1_negative() {
        assert_message_contains(
            random_set_of_subsets(int(-42), int(42), interval(1, 42)),
            "The first argument of RandomSetOfSubsets should be a nonnegative integer, but instead it is:\n-42",
        );
    }

    /// Java: `tlc2.module.RandomizationTest#testV1NoIntValue`
    #[test]
    fn test_v1_no_int_value() {
        assert_message_contains(
            random_set_of_subsets(s("52"), int(42), interval(1, 42)),
            "The first argument of RandomSetOfSubsets should be a nonnegative integer, but instead it is:\n\"52\"",
        );
    }

    /// Java: `tlc2.module.RandomizationTest#testV1Zero`
    #[test]
    fn test_v1_zero() {
        let random_subset = random_set_of_subsets(int(0), int(42), interval(1, 42)).unwrap();
        assert_eq!(0, random_subset.set_size().unwrap());
    }

    /// Java: `tlc2.module.RandomizationTest#testV2Zero`
    #[test]
    fn test_v2_zero() {
        let random_subset = random_set_of_subsets(int(23), int(0), interval(1, 42)).unwrap();
        assert_eq!(1, random_subset.set_size().unwrap());
        // empty set is only member
        assert!(random_subset.member(&empty_set()).unwrap());
    }

    /// Java: `tlc2.module.RandomizationTest#testV2Negative`
    #[test]
    fn test_v2_negative() {
        assert_message_contains(
            random_set_of_subsets(int(23), int(-1), interval(1, 42)),
            "The second argument of RandomSetOfSubsets should be a nonnegative integer, but instead it is:\n-1",
        );
    }

    /// Java: `tlc2.module.RandomizationTest#testV3Empty`
    #[test]
    fn test_v3_empty() {
        assert_message_contains(
            random_set_of_subsets(int(42), int(42), empty_set()),
            "The first argument of RandomSetOfSubsets should be a nonnegative integer that is smaller than the subset's size of 2^0, but instead it is:\n42",
        );
    }

    /// Java: `tlc2.module.RandomizationTest#testV3AstronomicallyLarge`
    #[test]
    fn test_v3_astronomically_large() {
        let random_subset = random_set_of_subsets(int(42), int(42), interval(1, 256)).unwrap();
        assert_eq!(42, random_subset.set_size().unwrap());
    }

    /// Java: `tlc2.module.RandomizationTest#testV3isInfinite`
    #[test]
    fn test_v3is_infinite() {
        assert_message_contains(
            random_set_of_subsets(int(42), int(42), nat()),
            "The third argument of RandomSetOfSubsets should be a finite set, but instead it is:\nNat",
        );
    }

    /// Java: `tlc2.module.RandomizationTest#testRSSV2Zero`
    #[test]
    fn test_rssv2_zero() {
        let random_subset = random_set_of_subsets(int(23), int(0), interval(1, 42)).unwrap();
        assert_eq!(1, random_subset.set_size().unwrap());
        // empty set is only member
        assert!(random_subset.member(&empty_set()).unwrap());
    }

    /// Java: `tlc2.module.RandomizationTest#testRSSV2Negative`
    #[test]
    fn test_rssv2_negative() {
        assert_message_contains(
            random_set_of_subsets(int(23), int(-1), interval(1, 42)),
            "The second argument of RandomSetOfSubsets should be a nonnegative integer, but instead it is:\n-1",
        );
    }

    /// Java: `tlc2.module.RandomizationTest#testRSSV2Cardinality`
    #[test]
    fn test_rssv2_cardinality() {
        let random_subset = random_set_of_subsets(int(32), int(5), interval(1, 5)).unwrap();
        assert_eq!(1, random_subset.set_size().unwrap());
        // With probability 1 (n = 5), the operator - due to collisions - only generates
        // a single subset which is the input set.
        assert!(random_subset.member(&interval(1, 5)).unwrap());
    }

    /// Java: `tlc2.module.RandomizationTest#testRSSV2TwiceCardinality`
    #[test]
    fn test_rssv2_twice_cardinality() {
        assert_message_contains(
            random_set_of_subsets(int(23), int(10), interval(1, 5)),
            "The second argument of RandomSetOfSubsets should be a nonnegative integer in range 0..Cardinality(S), but instead it is:\n10",
        );
    }
}

// =================================================================== TLCTest

mod tlc_test {
    use super::*;

    /// `new FcnRcdValue(domain, values, true)` (a normalized domain).
    fn fcn_rcd(domain: Vec<Value>, values: Vec<Value>) -> Value {
        Value::Fcn(tlc::varc::VArc::new(Fcn {
            domain: FcnDomain::Values(tlc::varc::VArc::new(domain)),
            values,
        }))
    }

    /// `new FcnRcdValue(new IntervalValue(lo, hi), values)`.
    fn fcn_rcd_interval(lo: i32, hi: i32, values: Vec<Value>) -> Value {
        Value::Fcn(tlc::varc::VArc::new(Fcn {
            domain: FcnDomain::Interval(lo, hi),
            values,
        }))
    }

    /// `TLC.CombineFcn(f, g)`, then `((FcnRcdValue) combined).normalize()`:
    /// the combined function's domain and values in normalized order.
    fn combine(f: Value, g: Value) -> (Vec<Value>, Vec<Value>) {
        let combined = call(Bi::AtAt, vec![f, g]).unwrap();
        match &combined {
            // `assertTrue(combined instanceof FcnRcdValue)`
            Value::Fcn(fcn) => {
                let domain = match &fcn.domain {
                    FcnDomain::Interval(lo, hi) => (*lo..=*hi).map(Value::Int).collect(),
                    FcnDomain::Values(d) => (**d).clone(),
                };
                (domain, fcn.values.clone())
            }
            v => panic!("not a FcnRcdValue: {} ({})", v, v.java_class_name()),
        }
    }

    #[track_caller]
    fn assert_array_equals(expected: &[Value], actual: &[Value]) {
        assert_eq!(
            expected.len(),
            actual.len(),
            "{:?} vs {:?}",
            expected,
            actual
        );
        for (e, a) in expected.iter().zip(actual) {
            assert_val_eq(e, a);
        }
    }

    fn ints(v: &[i32]) -> Vec<Value> {
        v.iter().map(|i| int(*i)).collect()
    }

    /// Java: `tlc2.module.TLCTest#testA`
    #[test]
    fn test_a() {
        let f = fcn_rcd(ints(&[3]), ints(&[11]));
        let g = tuple(ints(&[1, 2, 3]));
        let (domain, values) = combine(f, g);
        // domain
        assert_eq!(3, domain.len());
        assert_array_equals(&ints(&[1, 2, 3]), &domain);
        // values
        assert_eq!(3, values.len());
        assert_array_equals(&ints(&[1, 2, 11]), &values);
    }

    /// Java: `tlc2.module.TLCTest#testB`
    #[test]
    fn test_b() {
        let f = fcn_rcd(ints(&[4]), ints(&[11]));
        let g = tuple(ints(&[1, 2, 3, 11]));
        let (domain, values) = combine(f, g);
        // domain
        assert_eq!(4, domain.len());
        assert_array_equals(&ints(&[1, 2, 3, 4]), &domain);
        // values
        assert_eq!(4, values.len());
        assert_array_equals(&ints(&[1, 2, 3, 11]), &values);
    }

    fn assert_max_int_combine(f: Value, g: Value) {
        let (domain, values) = combine(f, g);
        assert_array_equals(&ints(&[i32::MAX]), &domain);
        assert_array_equals(&ints(&[0]), &values);
    }

    /// Java: `tlc2.module.TLCTest#testCombineMaxIntIntervalOnLeft`
    #[test]
    fn test_combine_max_int_interval_on_left() {
        let f = fcn_rcd_interval(i32::MAX, i32::MAX, ints(&[0]));
        let g = fcn_rcd(ints(&[i32::MAX]), ints(&[1]));
        assert_max_int_combine(f, g);
    }

    /// Java: `tlc2.module.TLCTest#testCombineMaxIntIntervalOnRight`
    #[test]
    fn test_combine_max_int_interval_on_right() {
        let f = fcn_rcd(ints(&[i32::MAX]), ints(&[0]));
        let g = fcn_rcd_interval(i32::MAX, i32::MAX, ints(&[1]));
        assert_max_int_combine(f, g);
    }

    /// Java: `tlc2.module.TLCTest#testPermutations`
    #[test]
    fn test_permutations() {
        // (SetEnumValue) new IntervalValue(1, 5).toSetEnum()
        let input = Value::set_from(ints(&[1, 2, 3, 4, 5])).unwrap();
        assert_eq!(5, input.set_size().unwrap());

        let permutations = call(Bi::Permutations, vec![input.clone()]).unwrap();
        assert!(permutations.is_enumerable());
        assert_eq!(120, permutations.set_size().unwrap());

        // A HashSet of the elements (Value.equals/hashCode: fingerprints).
        let mut values: Vec<Value> = Vec::with_capacity(120);
        for val in permutations.to_set_vec().unwrap().iter() {
            assert_eq!(
                input.set_size().unwrap(),
                val.as_seq().unwrap().map(|t| t.len()).unwrap()
            );
            if !values.iter().any(|v| v.equals(val).unwrap()) {
                values.push(val.clone());
            }
        }
        assert_eq!(120, values.len());
    }
}

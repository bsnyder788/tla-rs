//! Hand ports of the Java JUnit tests in `test/tlc2/util/FP64Test.java` and
//! `test/tlc2/util/FP64UnicodeTest.java`.

use tlc::fp64::Fp64;
use tlc::value::{intern, Value};

/// `FP64.Init()` (polynomial 0).
fn fp64() -> Fp64 {
    Fp64::new(0)
}

/// Deterministic stand-in for `java.util.Random` (splitmix64).
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

/// `FP64.ExtendLoop(long, int)`: the loop formulation of `Extend(long, int)`.
fn extend_loop(f: &Fp64, mut fp: u64, x: i32) -> u64 {
    let mut x = x as u32;
    for _ in 0..4 {
        fp = f.extend_byte(fp, (x & 0xFF) as u8);
        x >>= 8;
    }
    fp
}

mod fp64_test {
    use super::*;

    /// Java: tlc2.util.FP64Test#testExtendLongInt
    #[test]
    fn test_extend_long_int() {
        let f = fp64();
        let mut rnd = Rng(15041980);
        for _ in 0..1000 {
            let fp = rnd.next_u64();
            let x = rnd.next_u64() as i32;
            assert_eq!(f.extend_int(fp, x), extend_loop(&f, fp, x));
        }
    }
}

mod fp64_unicode_test {
    use super::*;

    const E_ACUTE: &str = "\u{00e9}";
    const K_CARON: &str = "\u{01e9}";

    /// `FP64.New(String)`.
    fn new_str(f: &Fp64, s: &str) -> u64 {
        f.extend_str(f.new_fp(), s)
    }

    /// Java: tlc2.util.FP64UnicodeTest#testExtendStringUsesWholeChar
    #[test]
    #[ignore = "ignored in Java: FP64 only uses the low byte of each char"]
    fn test_extend_string_uses_whole_char() {
        let f = fp64();
        assert_ne!(new_str(&f, "a"), new_str(&f, "b"));
        assert_ne!(new_str(&f, E_ACUTE), new_str(&f, K_CARON));
    }

    /// Java: tlc2.util.FP64UnicodeTest#testExtendCharUsesWholeChar
    #[test]
    #[ignore = "ignored in Java: FP64 only uses the low byte of each char"]
    fn test_extend_char_uses_whole_char() {
        let f = fp64();
        let e = E_ACUTE.encode_utf16().next().unwrap();
        let k = K_CARON.encode_utf16().next().unwrap();
        assert_ne!(f.extend_char(f.new_fp(), e), f.extend_char(f.new_fp(), k));
    }

    /// Java: tlc2.util.FP64UnicodeTest#testThreeByteChars
    #[test]
    #[ignore = "ignored in Java: FP64 only uses the low byte of each char"]
    fn test_three_byte_chars() {
        let f = fp64();
        // U+2200 ("∀") and U+3200 share their low byte.
        assert_ne!(new_str(&f, "\u{2200}"), new_str(&f, "\u{3200}"));
    }

    /// Java: tlc2.util.FP64UnicodeTest#testStringValueFingerprintsDiffer
    #[test]
    #[ignore = "ignored in Java: FP64 only uses the low byte of each char"]
    fn test_string_value_fingerprints_differ() {
        let f = fp64();
        assert_ne!(
            Value::str(E_ACUTE).fingerprint(&f, f.new_fp()).unwrap(),
            Value::str(K_CARON).fingerprint(&f, f.new_fp()).unwrap()
        );
    }

    /// Java: tlc2.util.FP64UnicodeTest#testRecordValueFingerprintsDiffer
    #[test]
    #[ignore = "ignored in Java: FP64 only uses the low byte of each char"]
    fn test_record_value_fingerprints_differ() {
        let f = fp64();
        let r1 = Value::record(vec![(intern(E_ACUTE), Value::Int(1))]);
        let r2 = Value::record(vec![(intern(K_CARON), Value::Int(1))]);
        assert_ne!(
            r1.fingerprint(&f, f.new_fp()).unwrap(),
            r2.fingerprint(&f, f.new_fp()).unwrap()
        );
    }
}

//! Hand ports of the Java JUnit tests in `test/tlc2/value/`:
//! UnicodeRecordValueSerializationTest, UnicodeStringValueSerializationTest,
//! ValueInputOutputStreamTest.
//!
//! The Rust port has no counterpart of `tlc2.value.ValueOutputStream` /
//! `ValueInputStream` (the `.vos` value serialization format used by the disk
//! state queue, checkpoints and `IOUtils`), so every test is ignored.
//! (`StringDeserializeTLCTest` is a model-checker test, not a unit test.)

const NO_VOS: &str = "port: no ValueOutputStream/ValueInputStream (.vos serialization) API";

mod unicode_record_value_serialization_test {
    /// Java: tlc2.value.UnicodeRecordValueSerializationTest#testReadPreservesFieldName
    #[test]
    #[ignore = "ignored in Java: https://github.com/tlaplus/tlaplus/issues/1076 (also port: no .vos serialization API)"]
    fn test_read_preserves_field_name() {
        // TODO: write [a |-> 1, "café" |-> 2] (unnormalized RecordValue) with
        // ValueOutputStream; ValueInputStream.read() yields a record equal to the
        // original whose names[1].toString() == "café".
    }

    /// Java: tlc2.value.UnicodeRecordValueSerializationTest#testReadExternalPreservesEquality
    #[test]
    #[ignore = "ignored in Java: https://github.com/tlaplus/tlaplus/issues/1076 (also port: no .vos serialization API)"]
    fn test_read_external_preserves_equality() {
        // TODO: as above with ValueInputStream.readExternal().
    }
}

mod unicode_string_value_serialization_test {
    /// Java: tlc2.value.UnicodeStringValueSerializationTest#testReadPreservesText
    #[test]
    #[ignore = "ignored in Java: https://github.com/tlaplus/tlaplus/issues/1076 (also port: no .vos serialization API)"]
    fn test_read_preserves_text() {
        // TODO: write StringValue("café"); read() yields a value equal to the original
        // whose text is "café".
    }

    /// Java: tlc2.value.UnicodeStringValueSerializationTest#testReadExternalPreservesEquality
    #[test]
    #[ignore = "ignored in Java: https://github.com/tlaplus/tlaplus/issues/1076 (also port: no .vos serialization API)"]
    fn test_read_external_preserves_equality() {
        // TODO: as above with readExternal().
    }
}

mod value_input_output_stream_test {
    /// Java: tlc2.value.ValueInputOutputStreamTest#testWriteShort
    #[test]
    #[ignore = "port: no ValueOutputStream/ValueInputStream (.vos serialization) API"]
    fn test_write_short() {
        // TODO: writeShort(MAX), writeShort(MIN), writeShort(0) round-trip via readShort().
        let _ = super::NO_VOS;
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testWriteInt
    #[test]
    #[ignore = "port: no ValueOutputStream/ValueInputStream (.vos serialization) API"]
    fn test_write_int() {
        // TODO: writeInt(MAX), writeInt(MIN), writeInt(0) round-trip via readInt().
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testWriteShortNat
    #[test]
    #[ignore = "port: no ValueOutputStream/ValueInputStream (.vos serialization) API"]
    fn test_write_short_nat() {
        // TODO: with useGZIP: writeShortNat(Short.MAX_VALUE), writeShortNat(0); file
        // length == 20 (gzip header) + 2 + 1; round-trip via readShortNat().
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testWriteNat
    #[test]
    #[ignore = "port: no ValueOutputStream/ValueInputStream (.vos serialization) API"]
    fn test_write_nat() {
        // TODO: with useGZIP: writeNat(Integer.MAX_VALUE), writeNat(0); file length
        // == 20 + 4 + 2; round-trip via readNat().
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testBlindReadStringValue
    #[test]
    #[ignore = "port: no ValueOutputStream/ValueInputStream (.vos serialization) API"]
    fn test_blind_read_string_value() {
        // TODO: raw bytes: STRINGVALUE, int -1, int -1, int len, UTF-8 bytes of
        // "Hippopotomonstrosesquippedaliophobia"; readExternal() yields a StringValue
        // whose UniqueString equals uniqueStringOf(str) and whose text is str.
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testBlindReadRecordValue
    #[test]
    #[ignore = "port: no ValueOutputStream/ValueInputStream (.vos serialization) API"]
    fn test_blind_read_record_value() {
        // TODO: raw bytes: RECORDVALUE, int 1, STRINGVALUE, int -1, int -1, int len,
        // UTF-8 key bytes, INTVALUE, int 42; readExternal() yields a 1-field record
        // with select(StringValue(key)) == 42.
    }
}

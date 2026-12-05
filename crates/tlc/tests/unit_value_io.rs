//! Hand ports of the Java JUnit tests in `test/tlc2/value/`:
//! UnicodeRecordValueSerializationTest, UnicodeStringValueSerializationTest,
//! ValueInputOutputStreamTest (`tlc::vos`, the port of
//! `tlc2.value.ValueOutputStream` / `ValueInputStream`).
//! (`StringDeserializeTLCTest` is a model-checker test, not a unit test.)

use std::path::PathBuf;
use std::sync::{Mutex, MutexGuard};

use tlc::value::{intern, IStr, Record, Value};
use tlc::vos::{self, ValueInputStream, ValueOutputStream};

/// `File.createTempFile(prefix, ".vos")` + `deleteOnExit()`.
struct TempFile(PathBuf);

impl TempFile {
    fn new(prefix: &str) -> TempFile {
        static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("{}-{}-{}.vos", prefix, std::process::id(), n));
        std::fs::write(&p, []).unwrap();
        TempFile(p)
    }
    fn length(&self) -> u64 {
        std::fs::metadata(&self.0).unwrap().len()
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// `TLCGlobals.useGZIP` is process-wide: tests that create streams with the
/// default compression hold this lock (JUnit runs them sequentially).
fn globals() -> MutexGuard<'static, ()> {
    static L: Mutex<()> = Mutex::new(());
    L.lock().unwrap_or_else(|e| e.into_inner())
}

mod unicode_record_value_serialization_test {
    use super::*;

    const LATIN1: &str = "caf\u{e9}";

    fn record() -> Value {
        Value::Record(tlc::varc::VArc::new(Record::new(
            vec![intern("a"), intern(LATIN1)],
            vec![Value::Int(1), Value::Int(2)],
        )))
    }

    fn write(value: &Value) -> TempFile {
        let temp_file = TempFile::new("UnicodeRecordValueSerializationTest");
        let mut out = ValueOutputStream::with_compress(&temp_file.0, false).unwrap();
        value.write(&mut out).unwrap();
        out.close().unwrap();
        temp_file
    }

    fn names(v: &Value) -> Vec<IStr> {
        match v {
            Value::Record(r) => r.names.to_vec(),
            _ => panic!("not a record"),
        }
    }
    /// Java: tlc2.value.UnicodeRecordValueSerializationTest#testReadPreservesFieldName
    #[test]
    #[ignore = "ignored in Java: https://github.com/tlaplus/tlaplus/issues/1076"]
    fn test_read_preserves_field_name() {
        let original = record();
        let f = write(&original);
        let mut input = ValueInputStream::with_compress(&f.0, false).unwrap();
        let restored = input.read().unwrap();
        input.close();
        assert!(original.equals(&restored).unwrap());
        assert_eq!(LATIN1, names(&restored)[1].to_string());
    }

    /// Java: tlc2.value.UnicodeRecordValueSerializationTest#testReadExternalPreservesEquality
    #[test]
    #[ignore = "ignored in Java: https://github.com/tlaplus/tlaplus/issues/1076"]
    fn test_read_external_preserves_equality() {
        let original = record();
        let f = write(&original);
        let mut input = ValueInputStream::with_compress(&f.0, false).unwrap();
        let restored = input.read_external().unwrap();
        input.close();
        assert!(original.equals(&restored).unwrap());
        assert_eq!(LATIN1, names(&restored)[1].to_string());
    }
}

mod unicode_string_value_serialization_test {
    use super::*;

    const LATIN1: &str = "caf\u{e9}";

    fn write(value: &Value) -> TempFile {
        let temp_file = TempFile::new("UnicodeStringValueSerializationTest");
        let mut out = ValueOutputStream::with_compress(&temp_file.0, false).unwrap();
        value.write(&mut out).unwrap();
        out.close().unwrap();
        temp_file
    }

    fn text(v: &Value) -> String {
        match v {
            Value::Str(s) => s.to_string(),
            _ => panic!("not a string"),
        }
    }
    /// Java: tlc2.value.UnicodeStringValueSerializationTest#testReadPreservesText
    #[test]
    #[ignore = "ignored in Java: https://github.com/tlaplus/tlaplus/issues/1076"]
    fn test_read_preserves_text() {
        let original = Value::str(LATIN1);
        let f = write(&original);
        let mut input = ValueInputStream::with_compress(&f.0, false).unwrap();
        let restored = input.read().unwrap();
        input.close();
        assert!(original.equals(&restored).unwrap());
        assert_eq!(LATIN1, text(&restored));
    }

    /// Java: tlc2.value.UnicodeStringValueSerializationTest#testReadExternalPreservesEquality
    #[test]
    #[ignore = "ignored in Java: https://github.com/tlaplus/tlaplus/issues/1076"]
    fn test_read_external_preserves_equality() {
        let original = Value::str(LATIN1);
        let f = write(&original);
        let mut input = ValueInputStream::with_compress(&f.0, false).unwrap();
        let restored = input.read_external().unwrap();
        input.close();
        assert_eq!(LATIN1, text(&restored));
        assert!(original.equals(&restored).unwrap());
    }
}

mod value_input_output_stream_test {
    use super::*;
    /// Java: tlc2.value.ValueInputOutputStreamTest#testWriteShort
    #[test]
    fn test_write_short() {
        let _g = globals();
        let temp_file = TempFile::new("ValueOutputStreamTest-testWriteShort");
        let mut out = ValueOutputStream::new(&temp_file.0).unwrap();
        out.write_short(i16::MAX);
        out.write_short(i16::MIN);
        out.write_short(0);
        out.close().unwrap();

        let mut input = ValueInputStream::new(&temp_file.0).unwrap();
        assert_eq!(i16::MAX, input.read_short().unwrap());
        assert_eq!(i16::MIN, input.read_short().unwrap());
        assert_eq!(0, input.read_short().unwrap());
        input.close();
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testWriteInt
    #[test]
    fn test_write_int() {
        let _g = globals();
        let temp_file = TempFile::new("ValueOutputStreamTest-testWriteInt");
        let mut out = ValueOutputStream::new(&temp_file.0).unwrap();
        out.write_int(i32::MAX);
        out.write_int(i32::MIN);
        out.write_int(0);
        out.close().unwrap();

        let mut input = ValueInputStream::new(&temp_file.0).unwrap();
        assert_eq!(i32::MAX, input.read_int().unwrap());
        assert_eq!(i32::MIN, input.read_int().unwrap());
        assert_eq!(0, input.read_int().unwrap());
        input.close();
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testWriteShortNat
    #[test]
    fn test_write_short_nat() {
        let _g = globals();
        let temp_file = TempFile::new("ValueOutputStreamTest-testWriteShortNat");
        vos::set_use_gzip(true);
        let mut out = ValueOutputStream::new(&temp_file.0).unwrap();
        out.write_short_nat(i16::MAX);
        out.write_short_nat(0);
        out.close().unwrap();

        // 20 byte header
        // 2 byte Short.MAX_VALUE
        // 1 byte 0
        assert_eq!(20 + 2 + 1, temp_file.length());

        let mut input = ValueInputStream::new(&temp_file.0).unwrap();
        assert_eq!(i16::MAX, input.read_short_nat().unwrap());
        assert_eq!(0, input.read_short_nat().unwrap());
        input.close();
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testWriteNat
    #[test]
    fn test_write_nat() {
        let _g = globals();
        let temp_file = TempFile::new("ValueOutputStreamTest-testWriteNat");
        vos::set_use_gzip(true);
        let mut out = ValueOutputStream::new(&temp_file.0).unwrap();
        out.write_nat(i32::MAX);
        out.write_nat(0);
        out.close().unwrap();

        // 20 byte header
        // 4 byte Integer.MAX_VALUE
        // 2 byte 0
        assert_eq!(20 + 4 + 2, temp_file.length());

        let mut input = ValueInputStream::new(&temp_file.0).unwrap();
        assert_eq!(i32::MAX, input.read_nat().unwrap());
        assert_eq!(0, input.read_nat().unwrap());
        input.close();
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testBlindReadStringValue
    #[test]
    fn test_blind_read_string_value() {
        let _g = globals();
        let temp_file = TempFile::new("ValueOutputStreamTest-testBlindReadStringValue");
        // Hopefully unused elsewhere in this codebase (meaning: fear of long words)
        let str = "Hippopotomonstrosesquippedaliophobia";

        // Manually write out the bytes that make up a StringValue, bypassing the
        // Value API entirely.
        let mut out = ValueOutputStream::new(&temp_file.0).unwrap();
        let str_bytes = str.as_bytes();
        // string value marker
        out.write_byte(vos::STRINGVALUE);
        // refs into the wrong TLC metadata (-1 for invalid)
        out.write_int(-1);
        out.write_int(-1);
        // length prefix (bytes in string)
        out.write_int(str_bytes.len() as i32);
        // the bytes
        out.get_output_stream().extend_from_slice(str_bytes);
        out.close().unwrap();

        // Now read the string, and assert that it was constructed correctly despite
        // definitely not already being in the intern table.
        let mut input = ValueInputStream::new(&temp_file.0).unwrap();
        let value = input.read_external().unwrap();
        let Value::Str(value_str) = value else {
            panic!("expected a StringValue, got {}", value)
        };
        assert_eq!(intern(str), value_str);
        assert_eq!(str, value_str.to_string());
        input.close();
    }

    /// Java: tlc2.value.ValueInputOutputStreamTest#testBlindReadRecordValue
    #[test]
    fn test_blind_read_record_value() {
        let _g = globals();
        // This test is like the one above, but it uses the string as a record key,
        // which is a special case and might invoke a different code path to direct
        // string handling.
        let temp_file = TempFile::new("ValueOutputStreamTest-testBlindReadRecordValue");
        // Hopefully unused elsewhere in this codebase (snippet from famous Abbott and
        // Costello comedy sketch)
        let str = "Well, let's see, we have on the bags, Who's on first, What's on second, I Don't Know is on third";

        // Manually write out the bytes (see test case above).
        let mut out = ValueOutputStream::new(&temp_file.0).unwrap();
        let str_bytes = str.as_bytes();
        // record value marker
        out.write_byte(vos::RECORDVALUE);
        // number of key-value pairs
        out.write_int(1);

        // --- key (the string)
        // byte marker, key is a string (not a DUMMYVALUE ref)
        out.write_byte(vos::STRINGVALUE);
        // refs into the wrong TLC metadata (-1 for invalid)
        out.write_int(-1);
        out.write_int(-1);
        // length prefix (bytes in string)
        out.write_int(str_bytes.len() as i32);
        // the bytes
        out.get_output_stream().extend_from_slice(str_bytes);

        // --- value (int == 42)
        out.write_byte(vos::INTVALUE);
        out.write_int(42);
        out.close().unwrap();

        // Now read the record, and assert that its key was constructed correctly.
        let mut input = ValueInputStream::new(&temp_file.0).unwrap();
        let value = input.read_external().unwrap();
        let Value::Record(value_rec) = &value else {
            panic!("expected a RecordValue, got {}", value)
        };
        assert_eq!(1, value_rec.names.len());
        // check the contents... now we can make a StringValue, because we read the
        // file already
        assert!(Value::Int(42)
            .equals(&value.apply(&Value::str(str)).unwrap())
            .unwrap());
        input.close();
    }
}

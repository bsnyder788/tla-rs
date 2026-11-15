//! Hand port of the Java JUnit test `test/tlc2/module/JsonNumberRangeTest.java`
//! (`tlc::json`, the port of `tlc2.module.Json`).

use std::path::PathBuf;

use tlc::value::Value;

/// `TemporaryFolder.newFile()` with the given content (deleted on drop).
struct TempFile(PathBuf);

impl TempFile {
    fn new(content: &str) -> TempFile {
        static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("junit-json-{}-{}.json", std::process::id(), n));
        std::fs::write(&p, content.as_bytes()).unwrap();
        TempFile(p)
    }
    /// `new StringValue(file.getAbsolutePath())`.
    fn path(&self) -> Value {
        Value::str(self.0.to_str().unwrap())
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

type Reader = fn(&Value) -> tlc::value::VResult<Value>;

fn deserialize(content: &str) -> Value {
    let f = TempFile::new(content);
    tlc::json::deserialize(&f.path()).unwrap()
}

fn nd_deserialize(content: &str) -> Value {
    let f = TempFile::new(content);
    tlc::json::nd_deserialize(&f.path()).unwrap()
}

/// `assertRejected`: the reader fails with an `IOException` whose message
/// mentions "32-bit integer".
fn assert_rejected(content: &str, reader: Reader) {
    let f = TempFile::new(content);
    match reader(&f.path()) {
        Ok(v) => panic!("Expected rejection of: {} (got {})", content, v),
        Err(e) => assert!(e.msg.contains("32-bit integer"), "{}", e.msg),
    }
}

fn int(i: i32) -> Value {
    Value::Int(i)
}

fn tuple_elems(v: &Value) -> Vec<Value> {
    match v {
        Value::Tuple(t) => (**t).clone(),
        _ => panic!("not a TupleValue: {}", v),
    }
}

/// `RecordValue.select(new StringValue(name))`.
fn select(v: &Value, name: &str) -> Value {
    match v {
        Value::Record(r) => {
            let i = r.names.iter().position(|n| n.as_str() == name).unwrap();
            r.values[i].clone()
        }
        _ => panic!("not a RecordValue: {}", v),
    }
}

fn assert_val(expected: Value, actual: Value) {
    assert!(
        expected.equals(&actual).unwrap(),
        "expected {} but was {}",
        expected,
        actual
    );
}

/// Java: `tlc2.module.JsonNumberRangeTest#plainInBounds`
#[test]
fn plain_in_bounds() {
    assert_val(int(i32::MAX), deserialize("2147483647"));
    assert_val(int(i32::MIN), deserialize("-2147483648"));
    assert_val(int(1), deserialize("1"));
}

/// Java: `tlc2.module.JsonNumberRangeTest#plainOutOfBounds`
#[test]
fn plain_out_of_bounds() {
    for n in [
        "4294967297",
        "2147483648",
        "-2147483649",
        "9007199254740993",
        "123456789012345678901234567890",
    ] {
        assert_rejected(n, tlc::json::deserialize);
    }
}

/// Java: `tlc2.module.JsonNumberRangeTest#nonInteger`
#[test]
fn non_integer() {
    for n in [
        "1.5",
        "-0.5",
        "0.1",
        "1.0",
        "1e-1",
        "1e2",
        "1E10",
        "[1,[2.5]]",
        "{\"a\":{\"b\":3.14}}",
    ] {
        assert_rejected(n, tlc::json::deserialize);
    }
    for n in ["1\n1.5\n", "{\"a\":0.25}\n", "[1]\n[2.0]\n"] {
        assert_rejected(n, tlc::json::nd_deserialize);
    }
}

/// Java: `tlc2.module.JsonNumberRangeTest#nestedArray`
#[test]
fn nested_array() {
    let v = deserialize("[1,[2147483647]]");
    assert_eq!(2, tuple_elems(&v).len());

    assert_rejected("[1,[4294967297]]", tlc::json::deserialize);
}

/// Java: `tlc2.module.JsonNumberRangeTest#nestedObject`
#[test]
fn nested_object() {
    let v = deserialize("{\"a\":{\"b\":-2147483648}}");
    let a = select(&v, "a");
    assert_val(int(i32::MIN), select(&a, "b"));

    assert_rejected("{\"a\":{\"b\":4294967297}}", tlc::json::deserialize);
}

/// Java: `tlc2.module.JsonNumberRangeTest#ndJsonInBounds`
#[test]
fn nd_json_in_bounds() {
    let v = tuple_elems(&nd_deserialize("1\n2147483647\n\n-2147483648\n"));
    assert_eq!(3, v.len());
    assert_val(int(i32::MAX), v[1].clone());
    assert_val(int(i32::MIN), v[2].clone());
}

/// Java: `tlc2.module.JsonNumberRangeTest#ndJsonOutOfBounds`
#[test]
fn nd_json_out_of_bounds() {
    for content in [
        "1\n4294967297\n",
        "{\"a\":1}\n{\"a\":2147483648}\n",
        "[1]\n[-2147483649]\n",
    ] {
        assert_rejected(content, tlc::json::nd_deserialize);
    }
}

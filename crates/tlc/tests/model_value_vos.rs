//! Hand port of `tlc2.tool.queue.ModelValueSerializationTest`: model values
//! are written to `.vos` streams as their index (`ModelValue.index`, a
//! short), so the 32768th model value still round-trips. A dedicated test
//! binary: the model values are registered process-wide, like Java's
//! `ModelValue.mvs`.

use std::sync::OnceLock;
use tlc::value::{Mv, Value};
use tlc::vos::{ValueInputStream, ValueOutputStream};

const INDICES: [usize; 5] = [0, 1, 255, 256, i16::MAX as usize];

/// `@BeforeClass setup()`: `ModelValue.make("T_" + i)` for i in
/// 0..=Short.MAX_VALUE (the model values of this binary, in creation order).
fn mvs() -> &'static [Mv] {
    static MVS: OnceLock<Vec<Mv>> = OnceLock::new();
    MVS.get_or_init(|| {
        (0..=i16::MAX as usize)
            .map(|i| Mv::new(&format!("T_{}", i)))
            .collect()
    })
}

/// `assertSame`: model values are unique per name.
fn same(a: Mv, b: &Value) -> bool {
    match b {
        Value::Model(y) => std::ptr::eq::<tlc::value::ModelValue>(&*a, &**y),
        _ => false,
    }
}

/// Java: `tlc2.tool.queue.ModelValueSerializationTest#testValueStreamRoundTrip`
#[test]
fn value_stream_round_trip() {
    let mvs = mvs();
    let dir = std::env::temp_dir().join(format!(
        "ModelValueSerializationTest-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("mvs.vos");
    for &i in &INDICES {
        // `assertEquals(i, original.index)` (testByteValueStreamRoundTrip).
        assert_eq!(i as i16, tlc::vos::model_value_index(&Value::Model(mvs[i])));
    }
    let mut out = ValueOutputStream::new(&file).unwrap();
    for &i in &INDICES {
        out.write_value(&Value::Model(mvs[i])).unwrap();
    }
    out.close().unwrap();

    let mut vis = ValueInputStream::new(&file).unwrap();
    for &i in &INDICES {
        assert!(
            same(mvs[i], &vis.read().unwrap()),
            "read() of model value {}",
            i
        );
    }
    let mut vis = ValueInputStream::new(&file).unwrap();
    for &i in &INDICES {
        assert!(
            same(mvs[i], &vis.read_external().unwrap()),
            "readExternal() of model value {}",
            i
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Java: `tlc2.tool.queue.ModelValueSerializationTest#testTooManyModelValues`
#[test]
#[ignore = "known divergence: the port does not enforce Java's limit of 32768 model values \
            (TLC_FEATURE_UNSUPPORTED from ModelValue's constructor); docs/PORTING.md"]
fn too_many_model_values() {
    let _ = mvs();
    let _ = Mv::new(&format!("T_{}", i16::MAX as usize + 1));
    panic!("expected TLC_FEATURE_UNSUPPORTED");
}

/// Java: `tlc2.tool.queue.ModelValueSerializationTest#testByteValueStreamRoundTrip`
#[test]
#[ignore = "not ported: DiskByteArrayQueue.ByteValueOutputStream, the encoding of the optional \
            DiskByteArrayQueue (-Dtlc2.tool.queue.IStateQueue=DiskByteArrayQueue), has no Rust \
            counterpart"]
fn byte_value_stream_round_trip() {}

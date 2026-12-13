//! Lazily represented values kept in states (TLC's `SubsetValue`,
//! `SetOfFcnsValue`, `SetOfRcdsValue`, `SetOfTuplesValue`, `UnionValue`,
//! `SetCupValue`, `SetCapValue`, `SetDiffValue`, `SetPredValue`,
//! `IntervalValue`): TLC stores them as they are, prints them with their
//! `toString` (e.g. `SUBSET (1..8)`), fingerprints them through their
//! normalized enumeration and writes their enumeration to `.vos`.
//!
//! The model-checking cases compare against the output of Java TLC recorded
//! in `tests/expected/lazy` (`<case>.out`: the normalized console output,
//! `<case>.exit`: the exit status, and the `-dump dot` (state labels and
//! fingerprints), `-dump` and `-dumpTrace json` files). The `.vos` bytes are
//! those Java's `ValueOutputStream` writes for the same values.
//! (Not generated: these are not ports of Java tests.)

use std::path::PathBuf;
use std::process::Command;

use tlc::fp64::Fp64;
use tlc::value::{intern, LazySet, Value};
use tlc::vos::{ValueInputStream, ValueOutputStream};

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("expected")
        .join("lazy")
}

/// Replace `yyyy-mm-dd hh:mm:ss` timestamps by `<TIME>`.
fn mask_times(line: &str) -> String {
    let b = line.as_bytes();
    let pat = b"dddd-dd-dd dd:dd:dd";
    let mut out = String::new();
    let mut i = 0;
    while i < b.len() {
        if i + pat.len() <= b.len()
            && pat.iter().zip(&b[i..i + pat.len()]).all(|(p, c)| {
                if *p == b'd' {
                    c.is_ascii_digit()
                } else {
                    p == c
                }
            })
        {
            out.push_str("<TIME>");
            i += pat.len();
        } else {
            let ch = line[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// The lines that both TLCs print alike (no versions, banners, SANY
/// chatter, durations or timestamps).
fn normalize(out: &str, dump: Option<&str>) -> String {
    const DROP: &[&str] = &[
        "TLC2 Version",
        "Running ",
        "Parsing file",
        "Semantic processing",
        "Linting of module",
        "Starting...",
        "Finished in ",
        "Starting SANY",
        "SANY finished",
    ];
    let out = match dump {
        Some(d) => out.replace(d, "<DUMP>"),
        None => out.to_string(),
    };
    out.lines()
        .filter(|l| !l.trim().is_empty() && !DROP.iter().any(|d| l.starts_with(d)))
        .map(mask_times)
        .collect::<Vec<_>>()
        .join("\n")
}

/// Which file a case dumps (and compares with `<case>.<ext>`).
#[derive(Clone, Copy)]
enum Dump {
    None,
    /// `-dump dot <file>`: state labels and fingerprints (node ids).
    Dot,
    /// `-dump <file>`.
    Plain,
    /// `-dumpTrace json <file>`.
    Json,
}

fn check(case: &str, spec: &str, cfg: &str, extra: &[&str], dump: Dump) {
    let d = dir();
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("lazy_state_values")
        .join(case);
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let meta = tmp.join("meta").to_string_lossy().to_string();
    let mut args: Vec<String> = [
        "-noGenerateSpecTE",
        "-metadir",
        &meta,
        "-fp",
        "0",
        "-seed",
        "1",
        "-workers",
        "1",
        "-config",
        cfg,
    ]
    .iter()
    .map(|s| s.to_string())
    .chain(extra.iter().map(|s| s.to_string()))
    .collect();
    let (dump_arg, dump_file, ext) = match dump {
        Dump::None => (None, None, None),
        Dump::Dot => {
            let f = tmp.join("states.dot").to_string_lossy().to_string();
            args.extend(["-dump".into(), "dot".into(), f.clone()]);
            (Some(f.clone()), Some(f), Some("dot"))
        }
        Dump::Plain => {
            let f = tmp.join("states").to_string_lossy().to_string();
            args.extend(["-dump".into(), f.clone()]);
            (Some(f.clone()), Some(f + ".dump"), Some("dump"))
        }
        Dump::Json => {
            let f = tmp.join("trace.json").to_string_lossy().to_string();
            args.extend(["-dumpTrace".into(), "json".into(), f.clone()]);
            (Some(f.clone()), Some(f), Some("json"))
        }
    };
    args.push(spec.to_string());
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(&args)
        .current_dir(&d)
        .output()
        .expect("run tlc");
    let text =
        String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    let expected_out = std::fs::read_to_string(d.join(format!("{}.out", case))).unwrap();
    assert_eq!(
        expected_out.trim_end(),
        normalize(&text, dump_arg.as_deref()),
        "console output of case {}",
        case
    );
    let expected_exit = std::fs::read_to_string(d.join(format!("{}.exit", case))).unwrap();
    assert_eq!(
        expected_exit.trim(),
        format!("exit {}", out.status.code().unwrap_or(-1)),
        "exit status of case {}",
        case
    );
    if let (Some(f), Some(ext)) = (dump_file, ext) {
        let expected = std::fs::read_to_string(d.join(format!("{}.{}", case, ext))).unwrap();
        let actual = std::fs::read_to_string(&f).unwrap_or_default();
        assert_eq!(expected, actual, "{} file of case {}", ext, case);
    }
    let _ = std::fs::remove_dir_all(&tmp);
}

// --------------------------------------------------------- model checking

/// The error trace prints every class as Java does (`SUBSET (1..7)`,
/// `[1..11 -> {FALSE, TRUE}]`, `[a: 1..50, b: 1..40]`, `(1..50 \X 1..40)`,
/// `0..3`, enumerated small sets, lazy sets nested in tuples, records,
/// sets and functions), also after `UNCHANGED`; the dot dump has Java's
/// fingerprints as node ids.
#[test]
fn trace_and_fingerprints() {
    check(
        "trace",
        "LazyState.tla",
        "LazyState.cfg",
        &["-deadlock"],
        Dump::Dot,
    );
}

/// `-terse` (`TLCGlobals.expand = false`): `UNION(...)` etc. print
/// symbolically.
#[test]
fn terse() {
    check(
        "terse",
        "LazyState.tla",
        "LazyState.cfg",
        &["-deadlock", "-terse"],
        Dump::None,
    );
}

/// `SetPredValue.toString` with `-terse`: the bound names (a tuple
/// pattern's separated by ", ") and `<expression LOCATION> }`.
#[test]
fn set_pred_terse() {
    check(
        "pred_terse",
        "LazyPred.tla",
        "LazyPred.cfg",
        &["-terse"],
        Dump::None,
    );
}

/// `SetPredValue.member`: an EvalException while deciding membership is
/// reported as "Cannot decide if element ...".
#[test]
fn set_pred_member_error() {
    check(
        "pred_member",
        "LazyPred.tla",
        "LazyPredMember.cfg",
        &[],
        Dump::None,
    );
}

#[test]
fn difftrace() {
    check(
        "difftrace",
        "LazyState.tla",
        "LazyState.cfg",
        &["-deadlock", "-difftrace"],
        Dump::None,
    );
}

/// An ALIAS over the stored lazy values.
#[test]
fn alias() {
    check(
        "alias",
        "LazyAlias.tla",
        "LazyAlias.cfg",
        &["-deadlock"],
        Dump::None,
    );
}

/// `TLCExt!CounterExample` / `ToTrace` in a POSTCONDITION.
#[test]
fn counter_example() {
    check("ce", "LazyCE.tla", "LazyCE.cfg", &["-deadlock"], Dump::None);
}

/// Symmetry reduction (`permute` converts lazy sets) and a liveness
/// counter-example.
#[test]
fn symmetry_and_liveness() {
    check("sym", "LazySym.tla", "LazySym.cfg", &[], Dump::None);
}

#[test]
fn simulation() {
    check(
        "simulate",
        "LazyState.tla",
        "LazyState.cfg",
        &["-deadlock", "-simulate", "num=3", "-depth", "6"],
        Dump::None,
    );
}

/// `-dumpTrace json` writes the enumerated sets.
#[test]
fn dump_trace_json() {
    check("json", "LazySmall.tla", "LazySmall.cfg", &[], Dump::Json);
}

/// `-dump` prints the states as TLC does.
#[test]
fn dump_states() {
    check(
        "dump",
        "LazyState.tla",
        "LazyState.cfg",
        &["-deadlock"],
        Dump::Plain,
    );
}

/// A lazy set enumerates in its own order until TLC has fingerprinted it
/// (`x \in s` of the initial predicate: `{0}` first) and in normalized order
/// afterwards (`x' \in s` in the next-state relation), which decides the
/// states found and the trace.
#[test]
fn enumeration_order_after_fingerprinting() {
    check("order", "LazyOrder.tla", "LazyOrder.cfg", &[], Dump::Dot);
}

// --------------------------------------------------------------- values

fn lazy(l: LazySet) -> Value {
    Value::lazy(l)
}

fn set(v: Vec<Value>) -> Value {
    Value::set_from(v).unwrap()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{:02x}", x)).collect()
}

fn vos_bytes(v: &Value) -> Vec<u8> {
    let mut out = ValueOutputStream::in_memory(false);
    out.write_value(v).unwrap();
    out.into_bytes()
}

/// `SUBSET (1..3)` (one object written twice, then an equal second object).
fn subset13() -> Value {
    lazy(LazySet::Subset(Value::Interval(1, 3)))
}

/// The lazy values of `LazyVos.java` and the bytes Java's
/// `ValueOutputStream` (uncompressed) writes for them: lazy sets write
/// their normalized enumeration (`convertAndCache().write(vos)`), an
/// interval writes itself, and the second write of the same object is a
/// handle.
fn java_vos_cases() -> Vec<(&'static str, Value, &'static str)> {
    let sub = subset13();
    vec![
        (
            "SubsetValue",
            sub.clone(),
            "050000000805000000000500000001010000000105000000010100000002050000000101000000030500000002010000000101000000020500000002010000000101000000030500000002010000000201000000030500000003010000000101000000020100000003",
        ),
        (
            "SetOfFcnsValue",
            lazy(LazySet::SetOfFcns(
                Value::Interval(1, 2),
                set(vec![Value::Bool(true), Value::Bool(false)]),
            )),
            "050000000409000200000000010000000200000000090002000000000100000002000000010900020000000001000000020001000009000200000000010000000200010001",
        ),
        (
            "SetOfTuplesValue",
            lazy(LazySet::SetOfTuples(vec![
                Value::Interval(1, 2),
                Value::Interval(3, 4),
            ])),
            "050000000407000201000000010100000003070002010000000101000000040700020100000002010000000307000201000000020100000004",
        ),
        (
            "UnionValue",
            lazy(LazySet::Union(set(vec![
                Value::Interval(1, 2),
                set(vec![Value::Int(7)]),
            ]))),
            "0500000003010000000101000000020100000007",
        ),
        (
            "SetCupValue",
            lazy(LazySet::Cup(Value::Interval(1, 2), set(vec![Value::Int(7)]))),
            "0500000003010000000101000000020100000007",
        ),
        (
            "SetCapValue",
            lazy(LazySet::Cap(Value::Interval(1, 5), Value::Interval(3, 9))),
            "0500000003010000000301000000040100000005",
        ),
        (
            "SetDiffValue",
            lazy(LazySet::Diff(Value::Interval(1, 5), set(vec![Value::Int(2)]))),
            "05000000040100000001010000000301000000040100000005",
        ),
        ("IntervalValue", Value::Interval(1, 5), "170000000100000005"),
        (
            "KSubsetValue",
            lazy(LazySet::KSubset(2, Value::Interval(1, 3))),
            "0500000003050000000201000000010100000002050000000201000000010100000003050000000201000000020100000003",
        ),
        (
            "TupleValue",
            Value::tuple(vec![sub.clone(), sub, subset13()]),
            "0700030500000008050000000005000000010100000001050000000101000000020500000001010000000305000000020100000001010000000205000000020100000001010000000305000000020100000002010000000305000000030100000001010000000201000000031a0001050000000805000000000500000001010000000105000000010100000002050000000101000000030500000002010000000101000000020500000002010000000101000000030500000002010000000201000000030500000003010000000101000000020100000003",
        ),
    ]
}

/// `.vos` (`-dumpTrace tlc`, checkpoints, the `.bin` of TE specs) writes
/// lazy sets enumerated, byte for byte like Java, and reads them back as
/// enumerated sets equal to the lazy ones.
#[test]
fn vos_writes_enumeration() {
    for (class, v, java) in java_vos_cases() {
        let bytes = vos_bytes(&v);
        assert_eq!(hex(&bytes), java, "{}", class);
        let back = ValueInputStream::from_bytes(bytes, false)
            .unwrap()
            .read()
            .unwrap();
        assert!(
            matches!(back, Value::Set(_) | Value::Interval(..) | Value::Tuple(_)),
            "{}: {:?}",
            class,
            back
        );
        assert!(back.equals(&v).unwrap(), "{}", class);
    }
    // A record set (field names are written with their intern tokens).
    let rcds = lazy(LazySet::SetOfRcds(
        vec![intern("a"), intern("b")],
        vec![Value::Interval(1, 2), set(vec![Value::str("s")])],
    ));
    let back = ValueInputStream::from_bytes(vos_bytes(&rcds), false)
        .unwrap()
        .read()
        .unwrap();
    assert!(matches!(back, Value::Set(_)));
    assert!(back.equals(&rcds).unwrap());
    assert_eq!(back.to_string(), rcds.to_string());
}

/// Distributed TLC's wire format keeps the structural form of the lazy
/// sets Java serialization keeps, and their conversion (the serialized
/// `pset`, ...); SetPredValue and FcnLambdaValue convert themselves in
/// `writeObject`, like `.vos`.
#[test]
fn wire_keeps_lazy_sets() {
    let mut values: Vec<Value> = java_vos_cases().into_iter().map(|c| c.1).collect();
    values.push(lazy(LazySet::SetOfRcds(
        vec![intern("a"), intern("b")],
        vec![Value::Interval(1, 50), Value::Interval(1, 40)],
    )));
    values.push(lazy(LazySet::Subset(Value::Interval(1, 20))));
    for (i, v) in values.into_iter().enumerate() {
        // A converted set (e.g. fingerprinted) arrives converted.
        if i % 2 == 0 && matches!(v, Value::Lazy(_)) {
            v.convert_and_cache().unwrap();
        }
        let mut out = ValueOutputStream::wire();
        out.write_value(&v).unwrap();
        let back = ValueInputStream::wire(out.into_bytes()).read().unwrap();
        assert_eq!(back.is_converted(), v.is_converted(), "{}", v);
        assert_eq!(
            back.is_converted(),
            i % 2 == 0 && matches!(v, Value::Lazy(_))
        );
        assert_eq!(
            std::mem::discriminant(&back),
            std::mem::discriminant(&v),
            "{}",
            v
        );
        assert_eq!(back.to_string(), v.to_string());
        let f = Fp64::new(0);
        assert_eq!(
            back.fingerprint(&f, f.new_fp()).unwrap(),
            v.fingerprint(&f, f.new_fp()).unwrap()
        );
    }
}

/// A lazy set fingerprints as its normalized enumeration (`SetEnumValue`),
/// repeatedly (the cached contribution) and under any polynomial.
#[test]
fn fingerprint_is_that_of_the_enumeration() {
    let mut values: Vec<Value> = java_vos_cases().into_iter().map(|c| c.1).collect();
    values.push(lazy(LazySet::SetOfRcds(
        vec![intern("a"), intern("b")],
        vec![Value::Interval(1, 50), Value::Interval(1, 40)],
    )));
    for idx in [0usize, 7] {
        let f = Fp64::new(idx);
        for v in &values {
            let explicit = match v {
                Value::Lazy(_) | Value::Interval(..) => Value::Set(v.to_set_vec().unwrap()),
                _ => continue,
            };
            let want = explicit.fingerprint(&f, f.new_fp()).unwrap();
            for _ in 0..3 {
                assert_eq!(v.fingerprint(&f, f.new_fp()).unwrap(), want, "{}", v);
            }
            // Inside a composite (the cache shifts the contribution).
            let t = Value::tuple(vec![Value::Int(1), v.clone()]);
            let te = Value::tuple(vec![Value::Int(1), explicit.clone()]);
            assert_eq!(
                t.fingerprint(&f, 42).unwrap(),
                te.fingerprint(&f, 42).unwrap(),
                "{}",
                v
            );
        }
    }
}

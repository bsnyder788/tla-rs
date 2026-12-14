//! Port of `tlc2.tool.DumpLoadTraceTest`: run TLC with `-dumpTrace <format>
//! <file>`, then again with `-loadTrace <format> <file>`, and check that the
//! second run reproduces the counterexample of the first.
//!
//! Java isolates the two runs with separate class loaders; the port runs the
//! `tlc` binary in two processes (each with a fresh intern table) in `-tool`
//! mode and reads the recorded messages from its output.
//! (Hand-written: the generator does not port this test class.)

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use tlc::ec;

fn base_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("test-model")
}

/// The messages of a `-tool` run: (EC code, text) in order.
struct TlcResult {
    exit_code: i32,
    msgs: Vec<(i32, String)>,
}

impl TlcResult {
    fn recorded(&self, code: i32) -> bool {
        self.msgs.iter().any(|(c, _)| *c == code)
    }
    /// TLC_STATE_PRINT2 records: (state number, state text).
    fn trace(&self) -> Vec<(String, String)> {
        self.msgs
            .iter()
            .filter(|(c, t)| *c == ec::TLC_STATE_PRINT2 && !t.trim().is_empty())
            .map(|(_, t)| {
                let (first, rest) = t.split_once('\n').unwrap_or((t, ""));
                let num = first.split(':').next().unwrap_or("").to_string();
                (num, rest.trim().to_string())
            })
            .collect()
    }
}

fn parse_tool_output(out: &str) -> Vec<(i32, String)> {
    let mut msgs = vec![];
    let mut cur: Option<(i32, String)> = None;
    for line in out.lines() {
        if let Some(rest) = line.strip_prefix("@!@!@STARTMSG ") {
            if let Some(c) = cur.take() {
                msgs.push(c);
            }
            let code = rest
                .split(':')
                .next()
                .and_then(|c| c.trim().parse().ok())
                .unwrap_or(0);
            cur = Some((code, String::new()));
        } else if line.starts_with("@!@!@ENDMSG ") {
            if let Some(c) = cur.take() {
                msgs.push(c);
            }
        } else if let Some((_, t)) = cur.as_mut() {
            t.push_str(line);
            t.push('\n');
        }
    }
    if let Some(c) = cur.take() {
        msgs.push(c);
    }
    msgs
}

fn run_tlc(
    working_dir: &Path,
    meta_dir: &Path,
    spec_file: &str,
    workers: &str,
    extra: &[&str],
    trace_args: &[&str],
) -> TlcResult {
    let mut args: Vec<String> = vec![
        "-tool".into(),
        "-metadir".into(),
        meta_dir.to_string_lossy().into(),
        "-workers".into(),
        workers.into(),
        "-noGenerateSpecTE".into(),
        "-fp".into(),
        "4".into(),
    ];
    args.extend(extra.iter().map(|s| s.to_string()));
    args.extend(trace_args.iter().map(|s| s.to_string()));
    args.push(spec_file.into());
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(&args)
        .current_dir(working_dir)
        .output()
        .expect("run tlc");
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    TlcResult {
        exit_code: out.status.code().unwrap_or(-1),
        msgs: parse_tool_output(&text),
    }
}

/// `parseStateString`: variable name -> value of a printed state.
fn parse_state(s: &str) -> HashMap<String, String> {
    let mut vars = HashMap::new();
    for line in s.split('\n') {
        let mut line = line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(r) = line.strip_prefix("/\\") {
            line = r.trim();
        }
        if let Some(i) = line.find('=') {
            if i > 0 {
                vars.insert(
                    line[..i].trim().to_string(),
                    line[i + 1..].trim().to_string(),
                );
            }
        }
    }
    vars
}

fn assert_states_equal_on_intersection(s1: &str, s2: &str, i: usize) {
    let (v1, v2) = (parse_state(s1), parse_state(s2));
    let common: HashSet<&String> = v1.keys().filter(|k| v2.contains_key(*k)).collect();
    assert!(
        !common.is_empty(),
        "At state {}: No common variables found",
        i
    );
    for k in common {
        assert_eq!(
            v1[k], v2[k],
            "At state {}, variable '{}' values differ",
            i, k
        );
    }
}

fn assert_traces(
    longer: &[(String, String)],
    other: &[(String, String)],
    prefix: bool,
    intersect: bool,
) {
    if prefix {
        assert!(!other.is_empty(), "Prefix trace must not be empty");
        assert!(
            other.len() <= longer.len(),
            "Prefix trace length ({}) should not exceed longer trace length ({})",
            other.len(),
            longer.len()
        );
    } else {
        assert_eq!(longer.len(), other.len(), "Traces must have same length");
    }
    for (i, (a, b)) in longer.iter().zip(other.iter()).enumerate() {
        assert_eq!(a.0, b.0, "State numbers should match at position {}", i);
        if intersect {
            assert_states_equal_on_intersection(&a.1, &b.1, i);
        } else {
            assert_eq!(a.1, b.1, "States should be identical at position {}", i);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn test_dump_load_trace(
    dump_spec: &str,
    load_spec: &str,
    path: &str,
    dump_extra: &[&str],
    load_extra: &[&str],
    format: &str,
    expected_exit_status: i32,
    dump_workers: &str,
    load_workers: &str,
) {
    let name = std::thread::current()
        .name()
        .unwrap_or("t")
        .rsplit("::")
        .next()
        .unwrap_or("t")
        .to_string();
    let temp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("dump-load-test")
        .join(&name);
    let _ = std::fs::remove_dir_all(&temp);
    std::fs::create_dir_all(&temp).unwrap();
    let meta_dump = temp.join("meta_dump");
    let meta_load = temp.join("meta_load");
    let trace_file = temp.join(format!("{}.{}", dump_spec, format));
    let working_dir = if path.is_empty() {
        base_path()
    } else {
        base_path().join(path)
    };
    let tf = trace_file.to_string_lossy().to_string();

    // Phase 1: -dumpTrace
    let dump = run_tlc(
        &working_dir,
        &meta_dump,
        &format!("{}.tla", dump_spec),
        dump_workers,
        dump_extra,
        &["-dumpTrace", format, &tf],
    );
    assert!(
        trace_file.exists(),
        "Trace file should exist after dump phase"
    );
    assert!(
        std::fs::metadata(&trace_file).map(|m| m.len()).unwrap_or(0) > 0,
        "Trace file should not be empty"
    );
    assert!(
        dump.recorded(ec::TLC_FINISHED),
        "Dump phase should have recorded TLC_FINISHED"
    );

    // Phase 2: -loadTrace
    let load = run_tlc(
        &working_dir,
        &meta_load,
        &format!("{}.tla", load_spec),
        load_workers,
        load_extra,
        &["-loadTrace", format, &tf],
    );
    assert!(
        load.recorded(ec::TLC_FINISHED),
        "Load phase should have recorded TLC_FINISHED"
    );

    assert_eq!(
        expected_exit_status, dump.exit_code,
        "Dump phase should produce expected exit status"
    );
    assert_eq!(
        dump.exit_code, load.exit_code,
        "Load phase should reproduce the same exit status"
    );
    if expected_exit_status == ec::exit_status::VIOLATION_SAFETY {
        assert_eq!(
            dump.recorded(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR),
            load.recorded(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR),
            "Both runs should record same safety violation"
        );
    } else if expected_exit_status == ec::exit_status::VIOLATION_LIVENESS {
        assert_eq!(
            dump.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED),
            load.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED),
            "Both runs should record same liveness violation"
        );
    }
    assert!(
        dump.recorded(ec::TLC_STATE_PRINT2),
        "Dump phase should have recorded error trace"
    );
    assert!(
        load.recorded(ec::TLC_STATE_PRINT2),
        "Load phase should have recorded error trace"
    );
    let different_specs = dump_spec != load_spec;
    let prefix = dump_workers != load_workers;
    assert_traces(&dump.trace(), &load.trace(), prefix, different_specs);
    let _ = std::fs::remove_dir_all(&temp);
}

fn simple(spec: &str, path: &str, extra: &[&str], format: &str, status: i32, dw: &str, lw: &str) {
    test_dump_load_trace(spec, spec, path, extra, extra, format, status, dw, lw);
}

use ec::exit_status::{VIOLATION_LIVENESS, VIOLATION_SAFETY};

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessMCDumpLoadTraceJSON`
#[test]
fn test_liveness_mc_dump_load_trace_json() {
    simple(
        "MC",
        "CodePlexBug08",
        &["-deadlock"],
        "json",
        VIOLATION_LIVENESS,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessMCDumpLoadTraceTLC`
#[test]
fn test_liveness_mc_dump_load_trace_tlc() {
    simple(
        "MC",
        "CodePlexBug08",
        &["-deadlock"],
        "tlc",
        VIOLATION_LIVENESS,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessMCDumpLoadTraceJSONAutoWorkers`
#[test]
fn test_liveness_mc_dump_load_trace_json_auto_workers() {
    simple(
        "MC",
        "CodePlexBug08",
        &["-deadlock"],
        "json",
        VIOLATION_LIVENESS,
        "auto",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessMCDumpLoadTraceTLCAutoWorkers`
#[test]
fn test_liveness_mc_dump_load_trace_tlc_auto_workers() {
    simple(
        "MC",
        "CodePlexBug08",
        &["-deadlock"],
        "tlc",
        VIOLATION_LIVENESS,
        "auto",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessEWD840MC3DumpLoadTraceJSON`
#[test]
#[ignore = "ignored in Java: JSON trace serialization is garbled because of limited types"]
fn test_liveness_ewd840_mc3_dump_load_trace_json() {
    simple(
        "EWD840MC3",
        "CodePlexBug08",
        &["-deadlock"],
        "json",
        VIOLATION_LIVENESS,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessEWD840MC3DumpLoadTraceTLC`
#[test]
fn test_liveness_ewd840_mc3_dump_load_trace_tlc() {
    simple(
        "EWD840MC3",
        "CodePlexBug08",
        &["-deadlock"],
        "tlc",
        VIOLATION_LIVENESS,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessEWD840MC3DumpLoadTraceTLCAutoWorkers`
#[test]
fn test_liveness_ewd840_mc3_dump_load_trace_tlc_auto_workers() {
    simple(
        "EWD840MC3",
        "CodePlexBug08",
        &["-deadlock"],
        "tlc",
        VIOLATION_LIVENESS,
        "auto",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDumpLoadTraceJSON`
#[test]
fn test_safety_dump_load_trace_json() {
    simple("DieHard", "", &[], "json", VIOLATION_SAFETY, "1", "1");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDumpLoadTraceTLC`
#[test]
fn test_safety_dump_load_trace_tlc() {
    simple("DieHard", "", &[], "tlc", VIOLATION_SAFETY, "1", "1");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDumpLoadTraceJSONAutoWorkers`
#[test]
fn test_safety_dump_load_trace_json_auto_workers() {
    simple("DieHard", "", &[], "json", VIOLATION_SAFETY, "auto", "1");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDumpLoadTraceTLCAutoWorkers`
#[test]
fn test_safety_dump_load_trace_tlc_auto_workers() {
    simple("DieHard", "", &[], "tlc", VIOLATION_SAFETY, "auto", "1");
}

const BIDI: &[&str] = &["-config", "BidirectionalTransitions1Bx.cfg"];

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessBidirectionalDumpLoadTraceJSON`
#[test]
fn test_liveness_bidirectional_dump_load_trace_json() {
    simple(
        "BidirectionalTransitions",
        "",
        BIDI,
        "json",
        VIOLATION_LIVENESS,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessBidirectionalDumpLoadTraceTLC`
#[test]
fn test_liveness_bidirectional_dump_load_trace_tlc() {
    simple(
        "BidirectionalTransitions",
        "",
        BIDI,
        "tlc",
        VIOLATION_LIVENESS,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessBidirectionalDumpLoadTraceJSONAutoWorkers`
#[test]
fn test_liveness_bidirectional_dump_load_trace_json_auto_workers() {
    simple(
        "BidirectionalTransitions",
        "",
        BIDI,
        "json",
        VIOLATION_LIVENESS,
        "auto",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessBidirectionalDumpLoadTraceTLCAutoWorkers`
#[test]
fn test_liveness_bidirectional_dump_load_trace_tlc_auto_workers() {
    simple(
        "BidirectionalTransitions",
        "",
        BIDI,
        "tlc",
        VIOLATION_LIVENESS,
        "auto",
        "1",
    );
}

const TESPEC: &[&str] = &["-config", "TESpecEqAliasSafetyTest.cfg"];

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyTESpecEqAliasDumpLoadTraceJSON`
#[test]
fn test_safety_te_spec_eq_alias_dump_load_trace_json() {
    simple(
        "TESpecTest",
        "TESpecTest",
        TESPEC,
        "json",
        VIOLATION_SAFETY,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyTESpecEqAliasDumpLoadTraceTLC`
#[test]
fn test_safety_te_spec_eq_alias_dump_load_trace_tlc() {
    simple(
        "TESpecTest",
        "TESpecTest",
        TESPEC,
        "tlc",
        VIOLATION_SAFETY,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyTESpecEqAliasDumpLoadTraceJSONAutoWorkers`
#[test]
fn test_safety_te_spec_eq_alias_dump_load_trace_json_auto_workers() {
    simple(
        "TESpecTest",
        "TESpecTest",
        TESPEC,
        "json",
        VIOLATION_SAFETY,
        "auto",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyTESpecEqAliasDumpLoadTraceTLCAutoWorkers`
#[test]
fn test_safety_te_spec_eq_alias_dump_load_trace_tlc_auto_workers() {
    simple(
        "TESpecTest",
        "TESpecTest",
        TESPEC,
        "tlc",
        VIOLATION_SAFETY,
        "auto",
        "1",
    );
}

const EX1: &[&str] = &["-config", "Example1.cfg"];

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessExample1DumpLoadTraceJSON`
#[test]
fn test_liveness_example1_dump_load_trace_json() {
    simple(
        "Example1",
        "simulation",
        EX1,
        "json",
        VIOLATION_LIVENESS,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessExample1DumpLoadTraceTLC`
#[test]
fn test_liveness_example1_dump_load_trace_tlc() {
    simple(
        "Example1",
        "simulation",
        EX1,
        "tlc",
        VIOLATION_LIVENESS,
        "1",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessExample1DumpLoadTraceJSONAutoWorkers`
#[test]
fn test_liveness_example1_dump_load_trace_json_auto_workers() {
    simple(
        "Example1",
        "simulation",
        EX1,
        "json",
        VIOLATION_LIVENESS,
        "auto",
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testLivenessExample1DumpLoadTraceTLCAutoWorkers`
#[test]
fn test_liveness_example1_dump_load_trace_tlc_auto_workers() {
    simple(
        "Example1",
        "simulation",
        EX1,
        "tlc",
        VIOLATION_LIVENESS,
        "auto",
        "1",
    );
}

fn alias(cfg: &str, format: &str, dw: &str) {
    test_dump_load_trace(
        "DieHardAlias",
        "DieHard",
        "",
        &["-config", cfg],
        &["-config", "DieHard.cfg"],
        format,
        VIOLATION_SAFETY,
        dw,
        "1",
    );
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSubDumpLoadTraceJSON`
#[test]
fn test_safety_die_hard_alias_sub_dump_load_trace_json() {
    alias("DieHardAliasSub.cfg", "json", "1");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSubDumpLoadTraceTLC`
#[test]
fn test_safety_die_hard_alias_sub_dump_load_trace_tlc() {
    alias("DieHardAliasSub.cfg", "tlc", "1");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSubDumpLoadTraceJSONAutoWorkers`
#[test]
#[ignore = "ignored in Java: Multi-worker BFS + ALIAS variable subsetting: non-shortest counterexample breaks level-indexed trace constraint"]
fn test_safety_die_hard_alias_sub_dump_load_trace_json_auto_workers() {
    alias("DieHardAliasSub.cfg", "json", "auto");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSubDumpLoadTraceTLCAutoWorkers`
#[test]
#[ignore = "ignored in Java: Multi-worker BFS + ALIAS variable subsetting: non-shortest counterexample breaks level-indexed trace constraint"]
fn test_safety_die_hard_alias_sub_dump_load_trace_tlc_auto_workers() {
    alias("DieHardAliasSub.cfg", "tlc", "auto");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSub2DumpLoadTraceJSON`
#[test]
fn test_safety_die_hard_alias_sub2_dump_load_trace_json() {
    alias("DieHardAliasSub2.cfg", "json", "1");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSub2DumpLoadTraceTLC`
#[test]
fn test_safety_die_hard_alias_sub2_dump_load_trace_tlc() {
    alias("DieHardAliasSub2.cfg", "tlc", "1");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSub2DumpLoadTraceJSONAutoWorkers`
#[test]
fn test_safety_die_hard_alias_sub2_dump_load_trace_json_auto_workers() {
    alias("DieHardAliasSub2.cfg", "json", "auto");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSub2DumpLoadTraceTLCAutoWorkers`
#[test]
fn test_safety_die_hard_alias_sub2_dump_load_trace_tlc_auto_workers() {
    alias("DieHardAliasSub2.cfg", "tlc", "auto");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSupDumpLoadTraceJSON`
#[test]
fn test_safety_die_hard_alias_sup_dump_load_trace_json() {
    alias("DieHardAliasSup.cfg", "json", "1");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSupDumpLoadTraceTLC`
#[test]
fn test_safety_die_hard_alias_sup_dump_load_trace_tlc() {
    alias("DieHardAliasSup.cfg", "tlc", "1");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSupDumpLoadTraceJSONAutoWorkers`
#[test]
fn test_safety_die_hard_alias_sup_dump_load_trace_json_auto_workers() {
    alias("DieHardAliasSup.cfg", "json", "auto");
}

/// Java: `tlc2.tool.DumpLoadTraceTest#testSafetyDieHardAliasSupDumpLoadTraceTLCAutoWorkers`
#[test]
fn test_safety_die_hard_alias_sup_dump_load_trace_tlc_auto_workers() {
    alias("DieHardAliasSup.cfg", "tlc", "auto");
}

/// Regression (not a Java test): the trace file's `vars` set of strings was
/// normalized under the dump run's intern tokens. The load run interns the
/// variable names in the opposite order, so that set is not sorted there;
/// trusting the writer's isNorm made `vars \cap DOMAIN _TLCState(level)` drop
/// variables and the replay pinned only some of them (state 2 then came out
/// as `aa = 0, bb = 0`). Every variable of every state must be replayed.
#[test]
fn load_trace_tlc_with_different_intern_order() {
    let temp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("dump-load-test")
        .join("load_trace_tlc_with_different_intern_order");
    let _ = std::fs::remove_dir_all(&temp);
    std::fs::create_dir_all(&temp).unwrap();
    let spec = |name: &str, vars: &str, next: &str| {
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES {vars}\n\
             Init == aa = 0 /\\ bb = 0 /\\ nn = 0\n\
             Next == nn < 3 /\\ nn' = nn + 1 /\\ {next}\n\
             Inv == ~(nn = 3 /\\ aa = 1 /\\ bb = 1)\n====\n"
        );
        std::fs::write(temp.join(format!("{name}.tla")), text).unwrap();
        std::fs::write(
            temp.join(format!("{name}.cfg")),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .unwrap();
    };
    // The dump spec only allows the alternating behavior; the load spec
    // allows any values, so only the trace constraint forces the dump's path.
    spec("DumpOrd", "nn, bb, aa", "aa' = 1 - aa /\\ bb' = 1 - bb");
    spec(
        "LoadOrd",
        "aa, bb, nn",
        "aa' \\in {0, 1} /\\ bb' \\in {0, 1}",
    );
    let tf = temp.join("DumpOrd.tlc").to_string_lossy().to_string();
    let dump = run_tlc(
        &temp,
        &temp.join("meta_dump"),
        "DumpOrd.tla",
        "1",
        &[],
        &["-dumpTrace", "tlc", &tf],
    );
    let load = run_tlc(
        &temp,
        &temp.join("meta_load"),
        "LoadOrd.tla",
        "1",
        &[],
        &["-loadTrace", "tlc", &tf],
    );
    assert_eq!(dump.exit_code, ec::exit_status::VIOLATION_SAFETY);
    assert_eq!(load.exit_code, ec::exit_status::VIOLATION_SAFETY);
    let (d, l) = (dump.trace(), load.trace());
    assert_eq!(d.len(), 4);
    assert_eq!(parse_state(&d[1].1)["aa"], "1");
    for (i, (a, b)) in d.iter().zip(l.iter()).enumerate() {
        assert_eq!(parse_state(&a.1), parse_state(&b.1), "state {}", i + 1);
    }
    assert_eq!(d.len(), l.len());
    let _ = std::fs::remove_dir_all(&temp);
}

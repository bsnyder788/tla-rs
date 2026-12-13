//! Model checking with several workers (`-workers N`): results that do not
//! depend on the interleaving of the workers must equal those of a single
//! worker, errors are reported once, and error traces are behaviors of the
//! spec. (Not generated: these are not ports of Java tests.)
mod common;
use common::*;
use std::path::PathBuf;
use tlc::ec;

/// Write `files` into a fresh directory for one test.
fn spec_dir(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let d = std::env::temp_dir().join(format!("tlc-workers-{}-{}", test, std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    for (name, text) in files {
        std::fs::write(d.join(name), text).unwrap();
    }
    d
}

fn setup(spec: &str, dir: Option<&PathBuf>, workers: usize) -> Setup {
    let mut s = Setup::new(spec)
        .workers(workers)
        .coverage(false)
        .no_generate_spec();
    s.spec_dir = dir.cloned();
    s
}

/// The statistics that do not depend on the workers' interleaving when the
/// whole state space is explored: (generated, distinct, left) and the exit
/// status. (The depth and the out-degree depend on which worker discovers a
/// state first, with several workers in Java as well.)
fn summary(t: &ModelCheckerTestCase) -> (Vec<Vec<String>>, i32) {
    (t.recorder.get_records(ec::TLC_STATS), t.exit_status)
}

const RECORDS: &str = r#"---- MODULE Records ----
EXTENDS Naturals, FiniteSets
CONSTANT Procs
VARIABLES pc, msgs, cnt
Init == pc = [p \in Procs |-> "idle"] /\ msgs = {} /\ cnt = 0
Send(p) == /\ pc[p] = "idle"
           /\ pc' = [pc EXCEPT ![p] = "sent"]
           /\ msgs' = msgs \cup {[from |-> p, n |-> cnt]}
           /\ cnt' = (cnt + 1) % 3
Recv(p) == /\ \E m \in msgs : m.from = p
           /\ pc' = [pc EXCEPT ![p] = "idle"]
           /\ msgs' = {m \in msgs : m.from # p}
           /\ UNCHANGED cnt
Next == \E p \in Procs : Send(p) \/ Recv(p)
Spec == Init /\ [][Next]_<<pc, msgs, cnt>> /\ WF_<<pc, msgs, cnt>>(Next)
TypeOK == /\ pc \in [Procs -> {"idle", "sent"}]
          /\ Cardinality(msgs) <= Cardinality(Procs)
Live == /\ \A p \in Procs : [](pc[p] \in {"idle", "sent"})
        /\ <>[](cnt \in 0..2)
====
"#;

const RECORDS_CFG: &str =
    "CONSTANT Procs = {p1, p2, p3, p4, p5}\nSPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Live\n";

#[test]
fn counts_match_single_worker() {
    let dir = spec_dir(
        "counts",
        &[("Records.tla", RECORDS), ("Records.cfg", RECORDS_CFG)],
    );
    let bench = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../benchmarks/specs");
    let cases: Vec<(&str, Option<PathBuf>)> = vec![
        ("Records", Some(dir.clone())),
        ("Hanoi", Some(bench.clone())),
        ("DieHardTLA", None),
    ];
    for (spec, d) in &cases {
        let one = setup(spec, d.as_ref(), 1).run();
        assert_eq!(
            one.exit_status,
            ec::exit_status::SUCCESS,
            "{}",
            one.summary()
        );
        for n in [2, 4] {
            let many = setup(spec, d.as_ref(), n).run();
            assert_eq!(
                summary(&one),
                summary(&many),
                "{} with {} workers:\n{}",
                spec,
                n,
                many.summary()
            );
        }
    }
}

const COUNTER: &str = r#"---- MODULE Counter ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' = x + 1 /\ y' = y
B == y' = y + 2 /\ x' = x
C == x < y /\ x' = y /\ y' = x
Next == A \/ B \/ C
Inv == x + y < 40
Bound == x < 50 /\ y < 50
====
"#;

/// Parse the variable assignments of a printed state (`/\ x = 1`).
fn parse_state(text: &str) -> Vec<(String, i64)> {
    text.lines()
        .filter_map(|l| {
            let l = l.trim().trim_start_matches("/\\").trim();
            let (k, v) = l.split_once(" = ")?;
            Some((k.trim().to_string(), v.trim().parse().ok()?))
        })
        .collect()
}

/// Check that the printed error trace is a behavior of `Counter`.
fn check_counter_trace(t: &ModelCheckerTestCase) -> Vec<(i64, i64)> {
    let states: Vec<(i64, i64)> = t
        .recorder
        .get_records(ec::TLC_STATE_PRINT2)
        .iter()
        .map(|p| {
            let s = parse_state(&p[2]);
            let get = |n: &str| {
                s.iter()
                    .find(|(k, _)| k == n)
                    .map(|x| x.1)
                    .expect("variable")
            };
            (get("x"), get("y"))
        })
        .collect();
    assert!(!states.is_empty(), "no trace:\n{}", t.summary());
    assert_eq!(states[0], (0, 0), "not an initial state:\n{}", t.summary());
    for w in states.windows(2) {
        let ((x, y), (x1, y1)) = (w[0], w[1]);
        let step =
            (x1 == x + 1 && y1 == y) || (y1 == y + 2 && x1 == x) || (x < y && x1 == y && y1 == x);
        assert!(
            step,
            "{:?} -> {:?} is not a step:\n{}",
            w[0],
            w[1],
            t.summary()
        );
    }
    states
}

#[test]
fn violation_trace_is_a_behavior() {
    let dir = spec_dir(
        "violation",
        &[
            ("Counter.tla", COUNTER),
            (
                "Counter.cfg",
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Bound\n",
            ),
        ],
    );
    for n in [1, 3, 8] {
        for _ in 0..3 {
            let t = setup("Counter", Some(&dir), n).run();
            assert!(
                t.recorder.recorded(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR),
                "{}",
                t.summary()
            );
            assert_eq!(
                t.exit_status,
                ec::exit_status::VIOLATION_SAFETY,
                "{}",
                t.summary()
            );
            // Reported once (the first worker wins), with one trace.
            assert_eq!(
                t.recorder
                    .get_records(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR)
                    .len(),
                1
            );
            assert_eq!(
                t.recorder
                    .get_records(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT)
                    .len(),
                1
            );
            let states = check_counter_trace(&t);
            let (x, y) = *states.last().unwrap();
            assert!(
                x + y >= 40,
                "the last state does not violate Inv:\n{}",
                t.summary()
            );
            // BFS: the trace is a shortest path to a violating state, but with
            // several workers not necessarily to the first one found by one.
            assert!(t.recorder.recorded(ec::TLC_STATS));
        }
    }
}

#[test]
fn continue_reports_every_violation_once() {
    let dir = spec_dir(
        "continue",
        &[
            ("Counter.tla", COUNTER),
            (
                "Counter.cfg",
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Bound\n",
            ),
        ],
    );
    let run = |n: usize| setup("Counter", Some(&dir), n).args(&["-continue"]).run();
    let one = run(1);
    let expected = one
        .recorder
        .get_records(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR)
        .len();
    assert!(expected > 1);
    for n in [2, 4] {
        let t = run(n);
        assert_eq!(
            t.recorder
                .get_records(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR)
                .len(),
            expected
        );
        assert_eq!(
            t.recorder
                .get_records(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT)
                .len(),
            expected
        );
        assert_eq!(summary(&one), summary(&t), "{}", t.summary());
    }
}

#[test]
fn deadlock_reported_once() {
    let spec = "---- MODULE Dead ----\nEXTENDS Naturals\nVARIABLE x, y\nInit == x = 0 /\\ y = 0\nNext == \\/ x < 30 /\\ x' = x + 1 /\\ y' = y\n        \\/ y < 30 /\\ y' = y + 1 /\\ x' = x\n====\n";
    let dir = spec_dir(
        "deadlock",
        &[("Dead.tla", spec), ("Dead.cfg", "INIT Init\nNEXT Next\n")],
    );
    for n in [1, 4] {
        let t = setup("Dead", Some(&dir), n).check_deadlock().run();
        assert_eq!(
            t.recorder.get_records(ec::TLC_DEADLOCK_REACHED).len(),
            1,
            "{}",
            t.summary()
        );
        assert_eq!(
            t.recorder
                .get_records(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT)
                .len(),
            1
        );
        let states = t.recorder.get_records(ec::TLC_STATE_PRINT2);
        // The deadlocked state (30, 30) is at depth 61.
        assert_eq!(states.len(), 61, "{}", t.summary());
        assert_eq!(t.exit_status, ec::exit_status::VIOLATION_DEADLOCK);
    }
}

#[test]
fn liveness_violation_found() {
    let cfg = "CONSTANT Procs = {p1, p2, p3}\nSPECIFICATION Spec\nPROPERTY Bad\n";
    let spec = RECORDS.replace("====", "Bad == <>[](cnt = 0)\n====");
    let dir = spec_dir("liveness", &[("Records.tla", &spec), ("Records.cfg", cfg)]);
    for n in [1, 4] {
        let t = setup("Records", Some(&dir), n).run();
        assert!(
            t.recorder.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED),
            "{}",
            t.summary()
        );
        assert_eq!(t.exit_status, ec::exit_status::VIOLATION_LIVENESS);
    }
}

#[test]
fn trace_operator_sees_shared_trace() {
    // TLCExt!Trace rebuilds the behavior from the trace records of all workers.
    let spec = "---- MODULE Tr ----\nEXTENDS Naturals, Sequences, TLC, TLCExt\nVARIABLE x, y\nInit == x = 0 /\\ y = 0\nNext == \\/ x < 6 /\\ x' = x + 1 /\\ y' = y\n        \\/ y < 6 /\\ y' = y + 1 /\\ x' = x\nInv == /\\ Len(Trace) = TLCGet(\"level\")\n       /\\ Trace[Len(Trace)] = [x |-> x, y |-> y]\n       /\\ Trace[1] = [x |-> 0, y |-> 0]\n====\n";
    let dir = spec_dir(
        "trace",
        &[
            ("Tr.tla", spec),
            ("Tr.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        ],
    );
    for n in [1, 4] {
        let t = setup("Tr", Some(&dir), n).run();
        assert_eq!(t.exit_status, ec::exit_status::SUCCESS, "{}", t.summary());
        assert!(
            t.recorder
                .recorded_with_string_values(ec::TLC_STATS, &["85", "49", "0"]),
            "{}",
            t.summary()
        );
    }
}

#[test]
fn registers_are_per_worker() {
    // Each worker counts the states it explores in its own register; the
    // main thread's TLCSet (ASSUME) initializes all of them.
    let spec = "---- MODULE Reg ----\nEXTENDS Naturals, Sequences, TLC\nASSUME TLCSet(1, 0)\nVARIABLE x\nInit == x = 0\nNext == TLCSet(1, TLCGet(1) + 1) /\\ x < 99 /\\ x' = x + 1\nSum(s) == LET F[i \\in 0..Len(s)] == IF i = 0 THEN 0 ELSE s[i] + F[i-1] IN F[Len(s)]\nPost == /\\ Len(TLCGet(\"all\")[1]) = TLCGet(\"config\").worker\n        /\\ Sum(TLCGet(\"all\")[1]) = 100\n====\n";
    let dir = spec_dir(
        "registers",
        &[
            ("Reg.tla", spec),
            ("Reg.cfg", "INIT Init\nNEXT Next\nPOSTCONDITION Post\n"),
        ],
    );
    for n in [1, 3] {
        let t = setup("Reg", Some(&dir), n).run();
        assert_eq!(t.exit_status, ec::exit_status::SUCCESS, "{}", t.summary());
        assert!(!t.recorder.recorded(ec::TLC_POSTCONDITION_FALSE));
    }
}

/// Github866 (test-model) keeps generating states until every worker has
/// evaluated `Next`, on a one-state frontier: a worker that takes back the
/// successor it just enqueued (instead of leaving it to the waiting worker
/// that was notified, as Java's `StateQueue` does) makes it run forever
/// (regression of the fused `StateQueue::exchange_batch`).
#[test]
fn one_state_frontier_reaches_every_worker() {
    for workers in [2, 4, 8] {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let t = setup("Github866", None, workers)
                .args(&["-config", "Github866.tla"])
                .dump_dot(false)
                .dump_trace(false)
                .run();
            let _ = tx.send(t);
        });
        let t = rx
            .recv_timeout(std::time::Duration::from_secs(60))
            .unwrap_or_else(|_| panic!("Github866 with {} workers does not terminate", workers));
        assert_eq!(t.exit_status, ec::exit_status::SUCCESS, "{}", t.output);
        assert!(t.recorder.recorded(ec::TLC_FINISHED), "{}", t.output);
        assert!(
            !t.recorder.recorded(ec::TLC_POSTCONDITION_FALSE),
            "{}",
            t.output
        );
        // Java: worker 1 explores the initial state (both `\E w` cases hold
        // there) and hands each new state to a waiting worker: with 2
        // workers always 4 generated / 3 distinct; with 4 (8) workers
        // usually 5 (9-11) distinct, up to about 70 (80) or more under load.
        let stats = t.recorder.get_records(ec::TLC_STATS);
        let num = |i: usize| -> u64 { stats[0][i].replace(',', "").parse().unwrap() };
        let (generated, distinct) = (num(0), num(1));
        match workers {
            2 => assert_eq!((generated, distinct), (4, 3), "{:?}", stats),
            _ => assert!(
                (workers as u64 + 1..=80).contains(&distinct),
                "{} workers: {:?}",
                workers,
                stats
            ),
        }
    }
}

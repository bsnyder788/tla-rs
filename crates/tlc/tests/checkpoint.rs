//! Checkpoints and recovery (`-checkpoint`, `-recover`).
//!
//! Hand ports of the Java tests that do not run TLC through
//! `ModelCheckerTestCase` (`CheckpointSettingsTest`,
//! `CheckpointRecoverySettingsTest`, `DiskStateQueueCheckpointTest`), and
//! tests of our own: a run is interrupted with a checkpoint and recovered,
//! and the recovered run must end like an uninterrupted one; checkpoints of
//! Java TLC are recovered by the port (and, if `TLA2TOOLS_JAR` names a
//! `tla2tools.jar`, the port's checkpoints by Java TLC).
mod common;
use common::*;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use tlc::checkpoint::{self as cp, CheckpointSettings, SettingsValues};
use tlc::ec;
use tlc::mp::{self, Recorder};

// ------------------------------------------------------------- helpers

struct Run {
    rec: Arc<Recorder>,
    code: i32,
    output: String,
}

impl Run {
    fn recorded(&self, code: i32) -> bool {
        self.rec.recorded(code)
    }
    fn stats(&self) -> Vec<String> {
        self.rec.get_records(ec::TLC_STATS)[0].clone()
    }
    fn depth(&self) -> String {
        self.rec.get_records(ec::TLC_SEARCH_DEPTH)[0][0].clone()
    }
    /// The output from the first error (or the success report) to the
    /// statistics, i.e. the violation and its trace.
    fn result(&self) -> String {
        let lines: Vec<&str> = self.output.lines().collect();
        let start = lines
            .iter()
            .position(|l| l.starts_with("Error:") || l.starts_with("Model checking completed"))
            .unwrap_or(lines.len());
        let end = lines
            .iter()
            .position(|l| l.contains("states generated,") && !l.starts_with("Progress"))
            .unwrap_or(lines.len());
        lines[start..end.max(start)]
            .iter()
            .filter(|l| !l.contains(" at (") && !l.starts_with("Finished checking temporal"))
            .copied()
            .collect::<Vec<_>>()
            .join("\n")
    }
    fn summary(&self) -> String {
        format!("exit {}\n{}", self.code, tail(&self.output, 60))
    }
}

/// Run TLC in-process with `args` (without the program name). The caller
/// holds [`lock`].
fn tlc(args: &[String]) -> Run {
    let args = args.to_vec();
    let rec = Recorder::new_arc();
    let rec2 = rec.clone();
    let h = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            mp::set_thread_recorder(rec2.clone());
            mp::begin_capture();
            let code = tlc::driver::main_with_args(&args);
            let output = mp::end_capture();
            mp::unsubscribe_thread_recorder(&rec2);
            (code, output)
        })
        .unwrap();
    let (code, output) = h.join().expect("TLC panicked");
    Run { rec, code, output }
}

fn args(a: &[&str]) -> Vec<String> {
    a.iter().map(|s| s.to_string()).collect()
}

/// A fresh scratch directory.
fn scratch(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("checkpoint-tests")
        .join(format!("{}-{}", name, std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Write `files` into a fresh directory.
fn spec_dir(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let d = scratch(&format!("spec-{}", name));
    for (n, text) in files {
        std::fs::write(d.join(n), text).unwrap();
    }
    d
}

fn copy_dir(src: &Path, dest: &Path) {
    std::fs::create_dir_all(dest).unwrap();
    for e in std::fs::read_dir(src).unwrap().flatten() {
        let p = e.path();
        if p.is_dir() {
            copy_dir(&p, &dest.join(e.file_name()));
        } else {
            std::fs::copy(&p, dest.join(e.file_name())).unwrap();
        }
    }
}

fn sole_child(parent: &Path) -> PathBuf {
    let dirs: Vec<PathBuf> = std::fs::read_dir(parent)
        .unwrap_or_else(|e| panic!("{}: {}", parent.display(), e))
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.is_dir())
        .collect();
    assert_eq!(dirs.len(), 1, "{}: {:?}", parent.display(), dirs);
    dirs[0].clone()
}

fn s(p: &Path) -> String {
    p.to_string_lossy().to_string()
}

/// Restores the test hooks and properties of a checkpoint test.
struct Hooks;

impl Hooks {
    fn new() -> Hooks {
        Hooks::reset();
        Hooks
    }
    fn reset() {
        cp::set_test_stop_after_distinct(0, false);
        cp::set_test_stop_after_checkpoint(false);
        cp::set_test_periodic_ms(None);
        cp::set_stop_after(None);
        std::env::remove_var("tlc2.TLCGlobals.chkpt");
        std::env::remove_var("tlc2.tool.ModelChecker.vetoCleanup");
        tlc::liveness::set_liveness_threshold(f64::INFINITY);
    }
}

impl Drop for Hooks {
    fn drop(&mut self) {
        Hooks::reset();
        tlc::liveness::set_liveness_threshold(tlc::liveness::DEFAULT_LIVENESS_THRESHOLD);
    }
}

// ------------------------------------------- CheckpointSettingsTest (port)

const SEED: i64 = 42;
const FP: usize = 2;

fn install(seed: i64, fp: usize) {
    tlc::modules::set_random_seed(seed);
    tlc::modules::set_fp_index(fp);
}

fn settings_text(revision: &str, seed: i64, fp_index: i64, fp: i64, workers: i64) -> String {
    format!(
        "revision={}\nseed={}\nfpIndex={}\nfp={}\nworkers={}\n",
        revision, seed, fp_index, fp, workers
    )
}

fn poly(i: usize) -> i64 {
    tlc::fp64::POLYS[i] as i64
}

fn text(seed: i64, fp: usize, workers: i64) -> String {
    settings_text(cp::revision_or_dev(), seed, fp as i64, poly(fp), workers)
}

fn settings_file(dir: &Path, ext: &str) -> PathBuf {
    dir.join(if ext == "tmp" {
        "settings.tmp.chkpt".to_string()
    } else {
        format!("settings.{}", ext)
    })
}

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap()
}

/// Run `f` with a recorder subscribed on this thread.
fn recording<T>(f: impl FnOnce() -> T) -> (T, Arc<Recorder>) {
    let rec = Recorder::new_arc();
    mp::set_thread_recorder(rec.clone());
    let r = f();
    mp::unsubscribe_thread_recorder(&rec);
    (r, rec)
}

fn assert_no_settings_warning(rec: &Recorder) {
    assert!(!rec.recorded(ec::TLC_CHECKPOINT_RECOVER_REVISION_MISMATCH));
    assert!(!rec.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH));
    assert!(!rec.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE));
}

fn assert_values(v: Option<SettingsValues>, seed: i64, fp: usize, workers: i32) {
    let v = v.expect("settings");
    assert_eq!(v.seed, seed);
    assert_eq!(v.fp_index, fp as i32);
    assert_eq!(v.fp, poly(fp));
    assert_eq!(v.workers, workers);
}

/// Java: `CheckpointSettingsTest#testRoundTrip`
#[test]
fn settings_round_trip() {
    let _g = lock();
    let dir = scratch("settings-round-trip");
    install(SEED, FP);
    let settings = CheckpointSettings::same_dir(&dir, 3);
    let (_, rec) = recording(|| {
        settings.begin_chkpt().unwrap();
        assert!(settings_file(&dir, "tmp").is_file());
        assert!(!settings_file(&dir, "chkpt").exists());
        // An uncommitted temporary sidecar is not recovered.
        assert!(settings.recover().unwrap().is_none());

        settings.commit_chkpt().unwrap();
        assert!(!settings_file(&dir, "tmp").exists());
        assert_eq!(text(SEED, FP, 3), read(&settings_file(&dir, "chkpt")));

        assert_values(settings.recover().unwrap(), SEED, FP, 3);
        assert_eq!(SEED, tlc::modules::random_seed());
        assert_eq!(FP, tlc::modules::fp_index());

        // commit replaces the previous sidecar.
        install(99, FP + 1);
        settings.begin_chkpt().unwrap();
        settings.commit_chkpt().unwrap();
        assert_eq!(text(99, FP + 1, 3), read(&settings_file(&dir, "chkpt")));
        assert_values(settings.recover().unwrap(), 99, FP + 1, 3);
    });
    assert_no_settings_warning(&rec);
}

/// Java: `CheckpointSettingsTest#testFailedCommitKeepsPreviousSettings`
#[test]
fn settings_failed_commit_keeps_previous_settings() {
    let _g = lock();
    let dir = scratch("settings-failed-commit");
    install(SEED, FP);
    let settings = CheckpointSettings::same_dir(&dir, 3);
    settings.begin_chkpt().unwrap();
    settings.commit_chkpt().unwrap();
    // No temporary sidecar is left to move, so this commit fails.
    assert!(settings.commit_chkpt().is_err());
    assert_eq!(text(SEED, FP, 3), read(&settings_file(&dir, "chkpt")));
}

/// Java: `CheckpointSettingsTest#testRecoverDoesNotChangeRequestedSettings`
#[test]
fn settings_recover_does_not_change_requested_settings() {
    let _g = lock();
    let dir = scratch("settings-requested");
    install(SEED, FP);
    let original = CheckpointSettings::same_dir(&dir, 3);
    original.begin_chkpt().unwrap();
    original.commit_chkpt().unwrap();
    let committed = read(&settings_file(&dir, "chkpt"));

    install(7, FP + 1);
    let current = CheckpointSettings::same_dir(&dir, 5);
    let (recovered, rec) = recording(|| current.recover().unwrap());
    assert_values(recovered, SEED, FP, 3);
    assert_eq!(7, tlc::modules::random_seed());
    assert_eq!(FP + 1, tlc::modules::fp_index());
    assert_eq!(committed, read(&settings_file(&dir, "chkpt")));
    let (p_fp, p_cur) = (poly(FP).to_string(), poly(FP + 1).to_string());
    assert!(rec.recorded_with_string_values(
        ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH,
        &[
            "42",
            "2",
            "3",
            &p_fp,
            "7",
            "3",
            "5",
            &p_cur,
            "seed, fingerprint, workers"
        ],
    ));
    assert!(!rec.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE));
}

/// Java: `CheckpointSettingsTest#testRecoverReadsTheRecoveryDirectory`
#[test]
fn settings_recover_reads_the_recovery_directory() {
    let _g = lock();
    let written = scratch("settings-written");
    let other = scratch("settings-other");
    install(SEED, FP);
    let checkpoint = CheckpointSettings::new(&written, &other, 3);
    checkpoint.begin_chkpt().unwrap();
    checkpoint.commit_chkpt().unwrap();
    let (r, rec) = recording(|| checkpoint.recover().unwrap());
    assert!(r.is_none());
    assert_no_settings_warning(&rec);
    assert!(settings_file(&written, "chkpt").is_file());
    assert!(!settings_file(&other, "chkpt").exists());
    let same_dir = CheckpointSettings::same_dir(&written, 3);
    assert_values(same_dir.recover().unwrap(), SEED, FP, 3);
}

/// Java: `CheckpointSettingsTest#testDifferentRevision`
#[test]
fn settings_different_revision() {
    let _g = lock();
    let dir = scratch("settings-revision");
    install(SEED, FP);
    let settings = CheckpointSettings::same_dir(&dir, 4);
    let t = text(SEED, FP, 3);
    let other = format!("revision=other-build{}", &t[t.find('\n').unwrap()..]);
    std::fs::write(settings_file(&dir, "chkpt"), other).unwrap();
    let (r, rec) = recording(|| settings.recover().unwrap());
    assert!(r.is_none());
    assert!(rec.recorded_with_string_values(
        ec::TLC_CHECKPOINT_RECOVER_REVISION_MISMATCH,
        &["other-build", cp::revision_or_dev()],
    ));
    // The other fields belong to the other revision's layout and are not compared.
    assert!(!rec.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH));
    assert!(!rec.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE));
}

/// Java: `CheckpointSettingsTest#testDifferentRevisionIsReportedForUnparsableSettings`
#[test]
fn settings_different_revision_is_reported_for_unparsable_settings() {
    let _g = lock();
    let dir = scratch("settings-revision-unparsable");
    install(SEED, FP);
    let settings = CheckpointSettings::same_dir(&dir, 3);
    std::fs::write(
        settings_file(&dir, "chkpt"),
        "revision=other-build\nformat=from-the-future\n",
    )
    .unwrap();
    let (r, rec) = recording(|| settings.recover().unwrap());
    assert!(r.is_none());
    assert!(rec.recorded_with_string_values(
        ec::TLC_CHECKPOINT_RECOVER_REVISION_MISMATCH,
        &["other-build", cp::revision_or_dev()],
    ));
    assert!(!rec.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE));
}

/// Java: `CheckpointSettingsTest#testRevisionIsMandatory`
#[test]
fn settings_revision_is_mandatory() {
    let _g = lock();
    let dir = scratch("settings-revision-mandatory");
    install(SEED, FP);
    let settings = CheckpointSettings::same_dir(&dir, 3);
    let t = text(SEED, FP, 3);
    let without_revision = t[t.find('\n').unwrap() + 1..].to_string();
    let f = settings_file(&dir, "chkpt");
    let (_, rec) = recording(|| {
        std::fs::write(&f, "").unwrap();
        assert!(settings.recover().unwrap().is_none());
        std::fs::write(&f, &without_revision).unwrap();
        assert!(settings.recover().unwrap().is_none());
        std::fs::write(&f, format!("revision=\n{}", without_revision)).unwrap();
        assert!(settings.recover().unwrap().is_none());
        std::fs::write(&f, format!("revision={}\n", cp::revision_or_dev())).unwrap();
        assert!(settings.recover().unwrap().is_none());
    });
    let records = rec.get_records(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE);
    assert_eq!(4, records.len());
    assert_eq!("truncated", records[0][0]);
    assert_eq!("malformed", records[1][0]);
    assert_eq!("malformed", records[2][0]);
    assert_eq!("truncated", records[3][0]);
    assert!(!rec.recorded(ec::TLC_CHECKPOINT_RECOVER_REVISION_MISMATCH));
}

// ------------------------------------- DiskStateQueueCheckpointTest (port)

fn assert_recovers_queue_length(length: i64) {
    let dir = scratch(&format!("queue-length-{}", length));
    // A state without variables (DummyTLCState) with uid 42; the queue length
    // is set without allocating billions of states.
    let state: &[tlc::value::Value] = &[];
    let pools = cp::queue_begin_chkpt(
        &dir,
        length,
        std::iter::once((state, 0, 42i64, 1)),
        1,
        Default::default(),
    )
    .unwrap();
    cp::queue_commit_chkpt(&dir, Default::default()).unwrap();
    let _ = pools;
    let (len, states, _) = cp::queue_recover(&dir, 0).unwrap();
    assert_eq!(length, len);
    assert_eq!(42, states[0].uid);
}

/// Java: `DiskStateQueueCheckpointTest#testRecoverIntLength`
#[test]
fn queue_recover_int_length() {
    assert_recovers_queue_length(i32::MAX as i64);
}

/// Java: `DiskStateQueueCheckpointTest#testRecoverLongLength`
#[test]
fn queue_recover_long_length() {
    assert_recovers_queue_length(i32::MAX as i64 + 1);
}

/// Pool files: a queue larger than the two buffers is spread over pool
/// files `loPool - 1 .. hiPool - 1` (Java's layout), in queue order.
#[test]
fn queue_pool_files_round_trip() {
    let dir = scratch("queue-pools");
    let n = 3 * cp::QUEUE_BUF_SIZE + 17;
    let states: Vec<Vec<tlc::value::Value>> = (0..n)
        .map(|i| {
            vec![
                tlc::value::Value::Int(i as i32),
                tlc::value::Value::str("s"),
            ]
        })
        .collect();
    let it = states
        .iter()
        .enumerate()
        .map(|(i, v)| (&v[..], (i % 3) as i32, i as i64 * 13, (i % 100) as i32));
    let p1 = cp::queue_begin_chkpt(&dir, n as i64, it, n, Default::default()).unwrap();
    cp::queue_commit_chkpt(&dir, Default::default()).unwrap();
    assert_eq!((p1.lo, p1.hi), (0, 2));
    let (len, got, p) = cp::queue_recover(&dir, 2).unwrap();
    assert_eq!(n as i64, len);
    assert_eq!(n, got.len());
    for (i, q) in got.iter().enumerate() {
        assert!(matches!(q.values[0], tlc::value::Value::Int(x) if x == i as i32));
        assert_eq!(q.worker, (i % 3) as i32);
        assert_eq!(q.uid, i as i64 * 13);
        assert_eq!(q.level, (i % 100) as i32);
    }
    // The next checkpoint numbers its pool files after these and deletes
    // them once committed.
    let it = states[..cp::QUEUE_BUF_SIZE * 2 + 1]
        .iter()
        .map(|v| (&v[..], 0, 0i64, 1));
    let p2 = cp::queue_begin_chkpt(&dir, 0, it, cp::QUEUE_BUF_SIZE * 2 + 1, p).unwrap();
    cp::queue_commit_chkpt(&dir, p).unwrap();
    assert_eq!((p2.lo, p2.hi), (2, 3));
    assert!(!dir.join("0").exists() && !dir.join("1").exists() && dir.join("2").exists());
    let (_, got, _) = cp::queue_recover(&dir, 2).unwrap();
    assert_eq!(got.len(), cp::QUEUE_BUF_SIZE * 2 + 1);
}

// ----------------------------- CheckpointRecoverySettingsTest (port)

/// `CheckpointRecoverySettingsTest.baseArgs`.
fn base_args(seed: i64, fp: usize, workers: usize) -> Vec<String> {
    args(&[
        "-deadlock",
        "-noGenerateSpecTE",
        "-lncheck",
        "off",
        "-workers",
        &workers.to_string(),
        "-fp",
        &fp.to_string(),
        "-seed",
        &seed.to_string(),
        "-checkpoint",
        &((i32::MAX / 60000).to_string()),
    ])
}

fn diehard() -> String {
    s(&base_path().join("DieHard"))
}

fn run_diehard(
    meta_parent: Option<&Path>,
    recover: Option<&Path>,
    seed: i64,
    fp: usize,
    workers: usize,
) -> Run {
    let mut a = base_args(seed, fp, workers);
    match recover {
        Some(r) => a.extend(["-recover".into(), s(r)]),
        None => a.extend(["-metadir".into(), s(meta_parent.unwrap())]),
    }
    a.push(diehard());
    tlc(&a)
}

fn trace(r: &Run) -> Vec<Vec<String>> {
    r.rec.get_records(ec::TLC_STATE_PRINT2)
}

fn assert_committed_settings(dir: &Path, seed: i64, fp: usize, workers: i64) {
    assert_eq!(
        text(seed, fp, workers).trim(),
        read(&settings_file(dir, "chkpt")).trim()
    );
}

fn assert_mismatch(r: &Run, orig: (i64, usize, usize), cur: (i64, usize, usize), changed: &str) {
    let v = [
        orig.0.to_string(),
        orig.1.to_string(),
        orig.2.to_string(),
        poly(orig.1).to_string(),
        cur.0.to_string(),
        cur.1.to_string(),
        cur.2.to_string(),
        poly(cur.1).to_string(),
        changed.to_string(),
    ];
    let v: Vec<&str> = v.iter().map(|x| x.as_str()).collect();
    assert!(
        r.rec
            .recorded_with_string_values(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH, &v),
        "{}",
        r.summary()
    );
    assert!(!r.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE));
    assert!(r.recorded(ec::TLC_CHECKPOINT_RECOVER_START));
}

/// Java: `CheckpointRecoverySettingsTest#testRecoverySettings`
#[test]
fn recovery_settings() {
    let _g = lock();
    let _h = Hooks::new();
    let root = scratch("recovery-settings");
    let create = root.join("create");
    let created = run_diehard(Some(&create), None, SEED, FP, 1);
    let checkpoint = sole_child(&create);
    assert_eq!(
        ec::exit_status::VIOLATION_SAFETY,
        created.code,
        "{}",
        created.summary()
    );
    assert!(created.recorded(ec::TLC_CHECKPOINT_END));
    assert!(created.recorded(ec::TLC_STATE_PRINT2));
    assert!(!created.recorded(ec::TLC_CHECKPOINT_RECOVER_REVISION_MISMATCH));
    assert_committed_settings(&checkpoint, SEED, FP, 1);
    assert!(!settings_file(&checkpoint, "tmp").exists());
    let stats = created.stats();

    let mut seq = 0;
    let mut recover_copy =
        |name: &str, seed: i64, fp: usize, workers: usize, edit: &dyn Fn(&Path)| {
            let copy = root.join(format!("{}-{}", name, seq));
            seq += 1;
            copy_dir(&checkpoint, &copy);
            edit(&copy);
            run_diehard(None, Some(&copy), seed, fp, workers)
        };
    let none = |_: &Path| {};

    let matching = recover_copy("matching", SEED, FP, 1, &none);
    assert_no_settings_warning(&matching.rec);
    assert_eq!(
        ec::exit_status::VIOLATION_SAFETY,
        matching.code,
        "{}",
        matching.summary()
    );
    assert!(matching
        .rec
        .recorded_with_string_values(ec::TLC_CHECKPOINT_RECOVER_END, &[&stats[1], &stats[2]]));
    // The checkpoint is taken after the first counterexample, so recovery
    // continues and reports the next violation rather than that same trace.
    assert!(!trace(&matching).is_empty());

    assert_mismatch(
        &recover_copy("seed", 99, FP, 1, &none),
        (SEED, FP, 1),
        (99, FP, 1),
        "seed",
    );
    assert_mismatch(
        &recover_copy("fp", SEED, FP + 1, 1, &none),
        (SEED, FP, 1),
        (SEED, FP + 1, 1),
        "fingerprint",
    );
    assert_mismatch(
        &recover_copy("workers", SEED, FP, 2, &none),
        (SEED, FP, 1),
        (SEED, FP, 2),
        "workers",
    );
    let all = recover_copy("all", 7, FP + 1, 3, &none);
    assert_mismatch(
        &all,
        (SEED, FP, 1),
        (7, FP + 1, 3),
        "seed, fingerprint, workers",
    );
    let recs = all
        .rec
        .get_records(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH);
    assert_eq!(1, recs.len());
    let diagnostic = mp::get_message(
        mp::WARNING,
        ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH,
        &recs[0],
    );
    assert!(diagnostic.contains("Results may be unreliable."));
    assert!(diagnostic.contains("-seed 42 -fp 2 -workers 1"));
    assert!(diagnostic.contains("-seed 7 -fp 3 -workers 3"));

    let legacy = recover_copy("legacy", SEED, FP, 1, &|d: &Path| {
        std::fs::remove_file(settings_file(d, "chkpt")).unwrap();
        // A temporary settings file must not be treated as committed metadata.
        std::fs::write(
            settings_file(d, "tmp"),
            settings_text("development", 777, 0, poly(0), 9),
        )
        .unwrap();
    });
    assert_no_settings_warning(&legacy.rec);
    assert!(legacy
        .rec
        .recorded_with_string_values(ec::TLC_CHECKPOINT_RECOVER_END, &[&stats[1], &stats[2]]));
    assert_eq!(trace(&matching), trace(&legacy));
    assert_eq!(matching.code, legacy.code);

    let rev = cp::revision_or_dev();
    let mut unverifiable = |reason: &str, body: String| {
        let r = recover_copy(
            &format!("bad-{}", reason.replace(' ', "-")),
            SEED,
            FP,
            1,
            &|d: &Path| {
                std::fs::write(settings_file(d, "chkpt"), &body).unwrap();
            },
        );
        assert!(
            r.rec.recorded_with_string_value(
                ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE,
                reason
            ),
            "{}: {}",
            reason,
            r.summary()
        );
        assert_eq!(
            1,
            r.rec
                .get_records(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE)
                .len()
        );
        assert!(!r.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH));
        assert!(r.recorded(ec::TLC_CHECKPOINT_RECOVER_END));
        let m = mp::get_message(
            mp::WARNING,
            ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE,
            &[reason.to_string()],
        );
        assert!(m.contains(&format!("could not be verified ({})", reason)));
        assert!(m.contains("Results may be unreliable."));
    };
    let good = settings_text(rev, SEED, FP as i64, poly(FP), 1);
    unverifiable("truncated", format!("revision={}\nseed={}\n", rev, SEED));
    unverifiable("malformed", good.replace("seed=42", "seed=nope"));
    unverifiable(
        "malformed",
        good.replace(&format!("revision={}\n", rev), ""),
    );
    unverifiable(
        "invalid fingerprint",
        settings_text(rev, SEED, FP as i64, poly(FP + 1), 1),
    );
    unverifiable(
        "invalid fingerprint",
        settings_text(rev, SEED, 100000, poly(FP), 1),
    );
    unverifiable(
        "invalid workers",
        settings_text(rev, SEED, FP as i64, poly(FP), 0),
    );
    unverifiable(
        "invalid workers",
        settings_text(rev, SEED, FP as i64, poly(FP), -1),
    );

    let other = recover_copy("other-revision", SEED, FP, 1, &|d: &Path| {
        std::fs::write(
            settings_file(d, "chkpt"),
            settings_text("other-build", SEED, FP as i64, poly(FP), 1),
        )
        .unwrap();
    });
    assert!(other.rec.recorded_with_string_values(
        ec::TLC_CHECKPOINT_RECOVER_REVISION_MISMATCH,
        &["other-build", rev]
    ));
    assert!(!other.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH));
    assert!(!other.recorded(ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE));
    assert!(other
        .rec
        .recorded_with_string_values(ec::TLC_CHECKPOINT_RECOVER_END, &[&stats[1], &stats[2]]));
}

/// Java: `CheckpointRecoverySettingsTest#testPeriodicAndCleanupCheckpoints`.
/// Java forces the periodic checkpoint with `TLCGlobals.chkptDuration = 1`
/// and a direct `doPeriodicWork()` call; the port sets the same interval
/// (the system property `tlc2.TLCGlobals.chkpt`) and shortens the periodic
/// work's schedule, and stops the run with `tlc2.TLC.stopAfter`.
#[test]
fn periodic_and_cleanup_checkpoints() {
    let _g = lock();
    let _h = Hooks::new();
    let root = scratch("periodic");
    let meta = root.join("meta");
    std::env::set_var("tlc2.TLCGlobals.chkpt", "1");
    cp::set_test_periodic_ms(Some(200));
    cp::set_stop_after(Some(2));
    let mut a = base_args(SEED, FP, 1);
    // TLCGlobals.chkptDuration = 1 replaces the -checkpoint interval.
    let i = a.iter().position(|x| x == "-checkpoint").unwrap();
    a.drain(i..i + 2);
    a.extend([
        "-metadir".into(),
        s(&meta),
        s(&base_path().join("checkpoint").join("InfiniteStateSpace")),
    ]);
    let m2 = meta.clone();
    // While TLC runs: once a checkpoint has been committed, an in-progress
    // settings file must not become the committed sidecar.
    let watcher = std::thread::spawn(move || {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(20);
        while std::time::Instant::now() < deadline {
            if let Some(d) = std::fs::read_dir(&m2)
                .ok()
                .and_then(|mut r| r.next())
                .and_then(|e| e.ok())
                .map(|e| e.path())
            {
                if settings_file(&d, "chkpt").is_file() {
                    std::fs::write(
                        settings_file(&d, "tmp"),
                        settings_text("development", 777, 0, poly(0), 9),
                    )
                    .unwrap();
                    return true;
                }
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        false
    });
    let r = tlc(&a);
    assert!(watcher.join().unwrap(), "no checkpoint was committed");
    let checkpoint = sole_child(&meta);
    assert_eq!(ec::exit_status::SUCCESS, r.code, "{}", r.summary());
    assert!(
        r.rec.get_records(ec::TLC_CHECKPOINT_END).len() >= 2,
        "{}",
        r.summary()
    );
    assert_committed_settings(&checkpoint, SEED, FP, 1);
    assert!(!settings_file(&checkpoint, "tmp").is_file());
    assert_no_settings_warning(&r.rec);
}

// --------------------------------------------- round trips (own tests)

const SAFETY: &str = r#"---- MODULE CkptSafety ----
EXTENDS Naturals, Sequences
CONSTANTS Procs, N
VARIABLES pc, cnt, log
vars == <<pc, cnt, log>>
Init == pc = [p \in Procs |-> "idle"] /\ cnt = 0 /\ log = <<>>
Start(p) == /\ pc[p] = "idle"
            /\ pc' = [pc EXCEPT ![p] = "busy"]
            /\ cnt' = (cnt + 1) % N
            /\ UNCHANGED log
Stop(p) == /\ pc[p] = "busy"
           /\ pc' = [pc EXCEPT ![p] = "idle"]
           /\ log' = IF Len(log) < 4 THEN Append(log, [who |-> p, at |-> cnt])
                     ELSE Append(Tail(log), [who |-> p, at |-> cnt])
           /\ UNCHANGED cnt
Next == \E p \in Procs : Start(p) \/ Stop(p)
Spec == Init /\ [][Next]_vars
Inv == ~(Len(log) = 4 /\ log[1].at = 1 /\ log[2].at = 3 /\ log[3].at = 5 /\ log[4].at = 6)
Live == <>(cnt = N + 1)
====
"#;

const SAFETY_CFG: &str =
    "CONSTANTS Procs = {p1, p2, p3}\nN = 7\nSPECIFICATION Spec\nINVARIANT Inv\n";
const NO_INV_CFG: &str = "CONSTANTS Procs = {p1, p2, p3}\nN = 5\nSPECIFICATION Spec\n";

/// A spec whose queue holds more than two buffers (pool files).
const WIDE: &str = r#"---- MODULE CkptWide ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..19999 /\ y = 0
Next == y < 3 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][Next]_<<x, y>>
====
"#;

/// [`WIDE`] with a longer search (620000 states), so that the periodic
/// work comes before the end even with several (fast) workers.
const WIDE_LONG: &str = r#"---- MODULE CkptWide ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..19999 /\ y = 0
Next == y < 30 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][Next]_<<x, y>>
====
"#;

const WIDE_CFG: &str = "SPECIFICATION Spec\n";

/// EWD840 with a liveness property violated on the complete graph (from
/// test-model/CodePlexBug08) and a weakly fair variant.
const LIVE_CFG: &str = "CONSTANT\nN <- const_123\nSPECIFICATION\nSpec\nPROPERTY\nFalseLiveness2\n";

fn base(workers: usize) -> Vec<String> {
    args(&[
        "-deadlock",
        "-noGenerateSpecTE",
        "-fp",
        "0",
        "-seed",
        "1",
        "-workers",
        &workers.to_string(),
    ])
}

/// Run `spec` uninterrupted, then again until the test hook stops it at
/// `stop` distinct states (time-bound: a checkpoint is taken), and recover
/// that checkpoint. Returns (uninterrupted, interrupted, recovered).
fn interrupted(
    dir: &Path,
    spec: &str,
    workers: usize,
    stop: u64,
    extra: &[&str],
) -> (Run, Run, Run) {
    let spec = s(&dir.join(spec));
    let mut a = base(workers);
    a.extend(args(extra));
    let full = tlc(&[a.clone(), args(&["-checkpoint", "0", &spec])].concat());
    let meta = dir.join("meta");
    let _ = std::fs::remove_dir_all(&meta);
    cp::set_test_stop_after_distinct(stop, true);
    let first = tlc(&[
        a.clone(),
        args(&["-checkpoint", "1000", "-metadir", &s(&meta), &spec]),
    ]
    .concat());
    cp::set_test_stop_after_distinct(0, false);
    assert!(
        first.recorded(ec::TLC_CHECKPOINT_END),
        "{}",
        first.summary()
    );
    let chk = sole_child(&meta);
    let rec = tlc(&[a, args(&["-checkpoint", "0", "-recover", &s(&chk), &spec])].concat());
    assert!(
        rec.recorded(ec::TLC_CHECKPOINT_RECOVER_END),
        "{}",
        rec.summary()
    );
    (full, first, rec)
}

/// The recovered run counts the states of the checkpoint as initial states
/// (Java: `numberOfInitialStates = theFPSet.size()`): generated =
/// distinct at the checkpoint + states generated after it.
fn assert_generated(full: &Run, first: &Run, rec: &Run) {
    let g = |r: &Run, i: usize| r.stats()[i].parse::<u64>().unwrap();
    assert_eq!(
        g(rec, 0),
        g(first, 1) + g(full, 0) - g(first, 0),
        "{}",
        rec.summary()
    );
}

#[test]
fn round_trip_safety_violation_one_worker() {
    let _g = lock();
    let _h = Hooks::new();
    let dir = spec_dir(
        "safety1",
        &[("CkptSafety.tla", SAFETY), ("CkptSafety.cfg", SAFETY_CFG)],
    );
    for gzip in [false, true] {
        let extra: &[&str] = if gzip { &["-gzip"] } else { &[] };
        let (full, first, rec) = interrupted(&dir, "CkptSafety", 1, 1500, extra);
        assert_eq!(ec::exit_status::VIOLATION_SAFETY, full.code);
        assert_eq!(ec::exit_status::SUCCESS, first.code, "{}", first.summary());
        let fs = first.stats();
        assert!(fs[1].parse::<u64>().unwrap() < full.stats()[1].parse::<u64>().unwrap());
        assert!(rec
            .rec
            .recorded_with_string_values(ec::TLC_CHECKPOINT_RECOVER_END, &[&fs[1], &fs[2]]));
        assert_eq!(full.code, rec.code, "{}", rec.summary());
        assert_eq!(full.result(), rec.result());
        assert_eq!(full.stats()[1..], rec.stats()[1..]);
        assert_eq!(full.depth(), rec.depth());
        assert_generated(&full, &first, &rec);
    }
}

#[test]
fn round_trip_pool_files_one_worker() {
    let _g = lock();
    let _h = Hooks::new();
    let dir = spec_dir(
        "wide",
        &[("CkptWide.tla", WIDE), ("CkptWide.cfg", WIDE_CFG)],
    );
    let (full, first, rec) = interrupted(&dir, "CkptWide", 1, 20100, &[]);
    assert!(first.stats()[2].parse::<u64>().unwrap() > 2 * cp::QUEUE_BUF_SIZE as u64);
    assert_eq!(ec::exit_status::SUCCESS, full.code);
    assert_eq!(ec::exit_status::SUCCESS, rec.code, "{}", rec.summary());
    assert_eq!(full.stats()[1..], rec.stats()[1..]);
    assert_eq!(full.depth(), rec.depth());
    assert_generated(&full, &first, &rec);
}

#[test]
fn round_trip_workers() {
    let _g = lock();
    let _h = Hooks::new();
    let dir = spec_dir(
        "workers",
        &[("CkptSafety.tla", SAFETY), ("CkptSafety.cfg", NO_INV_CFG)],
    );
    let (full, _first, rec) = interrupted(&dir, "CkptSafety", 3, 3000, &[]);
    assert_eq!(ec::exit_status::SUCCESS, full.code);
    assert_eq!(ec::exit_status::SUCCESS, rec.code, "{}", rec.summary());
    assert_eq!(full.stats()[1..], rec.stats()[1..]);
    // A safety violation with several workers: some counterexample.
    let dir = spec_dir(
        "workers-inv",
        &[("CkptSafety.tla", SAFETY), ("CkptSafety.cfg", SAFETY_CFG)],
    );
    let (_full, _first, rec) = interrupted(&dir, "CkptSafety", 3, 1500, &[]);
    assert_eq!(
        ec::exit_status::VIOLATION_SAFETY,
        rec.code,
        "{}",
        rec.summary()
    );
    assert!(rec.recorded(ec::TLC_STATE_PRINT2));
}

/// Periodic checkpoints with the workers suspended (`doPeriodicWork`):
/// the run stops without a final checkpoint (not time-bound) and keeps its
/// metadata directory (`vetoCleanup`); recovering the last periodic
/// checkpoint completes the search.
#[test]
fn round_trip_periodic_checkpoints_workers() {
    let _g = lock();
    let _h = Hooks::new();
    let dir = spec_dir(
        "periodic-workers",
        &[("CkptWide.tla", WIDE_LONG), ("CkptWide.cfg", WIDE_CFG)],
    );
    let spec = s(&dir.join("CkptWide"));
    let full = tlc(&[base(3), args(&["-checkpoint", "0", &spec])].concat());
    for workers in [1, 3] {
        let meta = dir.join(format!("meta{}", workers));
        std::env::set_var("tlc2.TLCGlobals.chkpt", "1");
        std::env::set_var("tlc2.tool.ModelChecker.vetoCleanup", "true");
        cp::set_test_periodic_ms(Some(5));
        cp::set_test_stop_after_distinct(60000, false);
        // The first periodic tick (5 ms) can come after 60000 states with
        // several workers: stop only once the periodic checkpoint is done
        // (the spec is long enough for the tick to come before the end).
        cp::set_test_stop_after_checkpoint(true);
        let first = tlc(&[base(workers), args(&["-metadir", &s(&meta), &spec])].concat());
        Hooks::reset();
        assert!(
            first.recorded(ec::TLC_CHECKPOINT_END),
            "{}",
            first.summary()
        );
        let chk = sole_child(&meta);
        let rec = tlc(&[
            base(workers),
            args(&["-checkpoint", "0", "-recover", &s(&chk), &spec]),
        ]
        .concat());
        assert_eq!(ec::exit_status::SUCCESS, rec.code, "{}", rec.summary());
        assert_eq!(full.stats()[1..], rec.stats()[1..], "{}", rec.summary());
    }
}

#[test]
fn round_trip_liveness() {
    let _g = lock();
    let _h = Hooks::new();
    let dir = live_spec_dir("liveness");
    let (full, first, rec) = interrupted(&dir, "EWD840MC2", 1, 700, &[]);
    assert_eq!(
        ec::exit_status::VIOLATION_LIVENESS,
        full.code,
        "{}",
        full.summary()
    );
    assert!(first.recorded(ec::TLC_CHECKPOINT_END));
    assert_eq!(full.code, rec.code, "{}", rec.summary());
    assert_eq!(full.result(), rec.result());
    assert_eq!(full.stats()[1..], rec.stats()[1..]);
    assert_eq!(full.depth(), rec.depth());
    assert_generated(&full, &first, &rec);
    // Several workers: the same verdict.
    let (_full, _first, rec) = interrupted(&dir, "EWD840MC2", 3, 700, &[]);
    assert_eq!(
        ec::exit_status::VIOLATION_LIVENESS,
        rec.code,
        "{}",
        rec.summary()
    );
    assert!(rec.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED));
    // A property checked without a tableau (`<>P`).
    std::fs::write(
        dir.join("EWD840MC2.cfg"),
        LIVE_CFG.replace("FalseLiveness2", "FalseLiveness3"),
    )
    .unwrap();
    let (full, first, rec) = interrupted(&dir, "EWD840MC2", 1, 700, &[]);
    assert_eq!(full.code, rec.code, "{}", rec.summary());
    assert_eq!(full.result(), rec.result());
    assert_eq!(full.stats()[1..], rec.stats()[1..]);
    assert_generated(&full, &first, &rec);
    // Periodic checkpoints of the behavior graph with several workers.
    std::fs::write(dir.join("EWD840MC2.cfg"), LIVE_CFG).unwrap();
    let meta = dir.join("meta-periodic");
    std::env::set_var("tlc2.TLCGlobals.chkpt", "1");
    std::env::set_var("tlc2.tool.ModelChecker.vetoCleanup", "true");
    cp::set_test_periodic_ms(Some(2));
    cp::set_test_stop_after_distinct(1200, false);
    let spec = s(&dir.join("EWD840MC2"));
    let first = tlc(&[base(3), args(&["-metadir", &s(&meta), &spec])].concat());
    Hooks::reset();
    assert!(
        first.recorded(ec::TLC_CHECKPOINT_END),
        "{}",
        first.summary()
    );
    // (The violation is found only if the checkpointed graph holds it.)
    let full = full_live_stats(&dir);
    assert_live_recovery(&dir, &sole_child(&meta), 3, &spec, &full, "periodic");
}

/// Periodic checkpoints of the behavior graph with several workers, many
/// times over (2-4 workers, ticks of 1-3 ms, stops after 600-1200 distinct
/// states): every recovery is checked with [`assert_live_recovery`].
/// `TLC_CKPT_STRESS_ROUNDS` sets the number of rounds (default 10).
#[test]
fn periodic_liveness_checkpoints_workers_repeated() {
    let _g = lock();
    let _h = Hooks::new();
    let dir = live_spec_dir("liveness-periodic");
    let full = full_live_stats(&dir);
    let spec = s(&dir.join("EWD840MC2"));
    let rounds: usize = std::env::var("TLC_CKPT_STRESS_ROUNDS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(10);
    let mut checked = 0;
    for round in 0..rounds {
        let workers = 2 + round % 3;
        let meta = dir.join(format!("meta-{}", round));
        std::env::set_var("tlc2.TLCGlobals.chkpt", "1");
        std::env::set_var("tlc2.tool.ModelChecker.vetoCleanup", "true");
        cp::set_test_periodic_ms(Some(1 + (round % 3) as u64));
        cp::set_test_stop_after_distinct(600 + 100 * (round % 7) as u64, false);
        let first = tlc(&[base(workers), args(&["-metadir", &s(&meta), &spec])].concat());
        Hooks::reset();
        if !first.recorded(ec::TLC_CHECKPOINT_END) {
            // The run outpaced the first tick (rare): nothing to recover.
            continue;
        }
        let what = format!("round {} ({} workers)", round, workers);
        assert_live_recovery(&dir, &sole_child(&meta), workers, &spec, &full, &what);
        checked += 1;
        let _ = std::fs::remove_dir_all(&meta);
    }
    assert!(
        checked > 0 || rounds == 0,
        "no periodic checkpoint was taken"
    );
}

/// Recover the behavior-graph checkpoint `chk` of EWD840MC2 (FalseLiveness2)
/// twice (from two copies). The recovered runs end with the full run's
/// distinct states and states left; the verdict is the violation, or none
/// (Java loses the violation when the checkpointed behavior graph does not
/// hold it yet, see `round_trip_liveness_lost_after_recovery`), the same
/// both times.
fn assert_live_recovery(
    dir: &Path,
    chk: &Path,
    workers: usize,
    spec: &str,
    full: &[String],
    what: &str,
) {
    // A successful run deletes its metadir (the checkpoint's parent): copy
    // the checkpoint into a metadir of its own first.
    let again = dir.join("again");
    let _ = std::fs::remove_dir_all(&again);
    let copy = again.join(chk.file_name().unwrap());
    copy_dir(chk, &copy);
    let recover = |c: &Path| {
        tlc(&[
            base(workers),
            args(&["-checkpoint", "0", "-recover", &s(c), spec]),
        ]
        .concat())
    };
    let rec = recover(chk);
    let rec2 = recover(&copy);
    let _ = std::fs::remove_dir_all(&again);
    for r in [&rec, &rec2] {
        assert!(
            r.code == ec::exit_status::VIOLATION_LIVENESS || r.code == ec::exit_status::SUCCESS,
            "{}: {}",
            what,
            r.summary()
        );
        assert_eq!(
            r.code == ec::exit_status::VIOLATION_LIVENESS,
            r.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED),
            "{}: {}",
            what,
            r.summary()
        );
        assert_eq!(full, &r.stats()[1..], "{}: {}", what, r.summary());
    }
    assert_eq!(
        rec.code,
        rec2.code,
        "{}: the verdict depends only on the checkpoint\n{}\n{}",
        what,
        rec.summary(),
        rec2.summary()
    );
}

/// EWD840MC2 (FalseLiveness2) of CodePlexBug08 in a fresh directory.
fn live_spec_dir(name: &str) -> PathBuf {
    let m = base_path().join("CodePlexBug08");
    let files: Vec<(String, String)> = ["EWD840.tla", "EWD840MC2.tla"]
        .iter()
        .map(|f| (f.to_string(), std::fs::read_to_string(m.join(f)).unwrap()))
        .collect();
    let mut fs: Vec<(&str, &str)> = files
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    fs.push(("EWD840MC2.cfg", LIVE_CFG));
    spec_dir(name, &fs)
}

/// Java (`ModelChecker.recover`, `AbstractDiskGraph.recover`) restores only
/// the behavior-graph nodes written before the checkpoint (`ptrs_N` up to
/// the checkpointed length) and re-adds the initial states; the successors
/// recorded in memory (`TableauDiskGraph.recordNode`) are lost. A queued
/// non-initial state then has no tableau node after recovery, so exploring
/// it adds nothing to the graph. Stopping (time-bound, so a checkpoint is
/// taken) at a fixed number of distinct states with one worker makes the
/// checkpoint deterministic. The two points and outcomes were verified
/// against tla2tools.jar with the same spec, constraint and flags: at
/// 1155 distinct / 125 queued Java's recovered run reports no error (and
/// writes no behavior-graph node), at 1165 / 92 the violating cycle is
/// already in the checkpoint and the recovered run finds it.
#[test]
fn round_trip_liveness_lost_after_recovery() {
    let _g = lock();
    let _h = Hooks::new();
    let m = base_path().join("CodePlexBug08");
    let files: Vec<(String, String)> = ["EWD840.tla", "EWD840MC2.tla"]
        .iter()
        .map(|f| (f.to_string(), std::fs::read_to_string(m.join(f)).unwrap()))
        .collect();
    let mut fs: Vec<(&str, &str)> = files
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    let cfg = format!("{LIVE_CFG}CONSTRAINT\nStop\n");
    fs.push(("EWD840MC2X.cfg", &cfg));
    let dir = spec_dir("liveness-lost", &fs);
    let spec = s(&dir.join("EWD840MC2X"));
    let module = |k: u64| {
        format!(
            "---- MODULE EWD840MC2X ----\nEXTENDS EWD840MC2\n\
             Stop == IF TLCGet(\"distinct\") >= {k} THEN TLCSet(\"exit\", TRUE) ELSE TRUE\n====\n"
        )
    };
    let a = [base(1), args(&["-lncheck", "final", "-checkpoint", "1000"])].concat();
    for (k, distinct, queued, code) in [
        (1155, "1155", "125", ec::exit_status::SUCCESS),
        (1165, "1165", "92", ec::exit_status::VIOLATION_LIVENESS),
    ] {
        std::fs::write(dir.join("EWD840MC2X.tla"), module(k)).unwrap();
        let meta = dir.join(format!("meta{k}"));
        let _ = std::fs::remove_dir_all(&meta);
        // Time-bound (never reached): ModelChecker.cleanup checkpoints when
        // TLCSet("exit") stops the search.
        cp::set_stop_after(Some(100_000));
        let first = tlc(&[a.clone(), args(&["-metadir", &s(&meta), &spec])].concat());
        cp::set_stop_after(None);
        assert!(
            first.recorded(ec::TLC_CHECKPOINT_END),
            "{}",
            first.summary()
        );
        std::fs::write(dir.join("EWD840MC2X.tla"), module(100_000)).unwrap();
        let chk = sole_child(&meta);
        let rec = tlc(&[
            a.clone(),
            args(&["-checkpoint", "0", "-recover", &s(&chk), &spec]),
        ]
        .concat());
        assert!(
            rec.rec
                .recorded_with_string_values(ec::TLC_CHECKPOINT_RECOVER_END, &[distinct, queued]),
            "{}",
            rec.summary()
        );
        assert_eq!(code, rec.code, "{}", rec.summary());
        assert_eq!(
            rec.recorded(ec::TLC_TEMPORAL_PROPERTY_VIOLATED),
            code == ec::exit_status::VIOLATION_LIVENESS
        );
        // The search itself completes either way.
        assert_eq!(&rec.stats()[1..], &["1566", "0"], "{}", rec.summary());
    }
}

/// Distinct states and states left of EWD840MC2 (FalseLiveness2).
fn full_live_stats(dir: &Path) -> Vec<String> {
    let r = tlc(&[
        base(1),
        args(&["-checkpoint", "0", &s(&dir.join("EWD840MC2"))]),
    ]
    .concat());
    r.stats()[1..].to_vec()
}

/// A run without a checkpoint deletes nothing; a successful run deletes its
/// checkpoint directory (`FileUtil.deleteDir(metadir, true)`).
#[test]
fn metadir_cleanup() {
    let _g = lock();
    let _h = Hooks::new();
    let dir = spec_dir(
        "cleanup",
        &[("CkptWide.tla", WIDE), ("CkptWide.cfg", WIDE_CFG)],
    );
    let meta = dir.join("meta");
    std::env::set_var("tlc2.TLCGlobals.chkpt", "1");
    cp::set_test_periodic_ms(Some(5));
    let r = tlc(&[
        base(1),
        args(&["-metadir", &s(&meta), &s(&dir.join("CkptWide"))]),
    ]
    .concat());
    assert_eq!(ec::exit_status::SUCCESS, r.code);
    assert!(r.recorded(ec::TLC_CHECKPOINT_END), "{}", r.summary());
    assert_eq!(0, std::fs::read_dir(&meta).map(|d| d.count()).unwrap_or(0));
}

// ------------------------------------------------ Java interoperability

/// The port recovers a checkpoint written by Java TLC
/// (`tests/expected/checkpoint/java-diehard`: DieHard with `-fp 0 -seed 1
/// -workers 1 -checkpoint 35791`) and continues exactly like Java does
/// (`java-diehard-recover.out`).
#[test]
fn recover_java_checkpoint() {
    let _g = lock();
    let _h = Hooks::new();
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/expected/checkpoint");
    let chk = scratch("java-diehard");
    copy_dir(&fixture.join("java-diehard"), &chk);
    let r = tlc(&[
        base(1),
        args(&[
            "-checkpoint",
            "0",
            "-nowarning",
            "-recover",
            &s(&chk),
            &diehard(),
        ]),
    ]
    .concat());
    // Java's revision is not the port's.
    assert!(r.rec.recorded_with_string_values(
        ec::TLC_CHECKPOINT_RECOVER_REVISION_MISMATCH,
        &["d8fb231", cp::revision_or_dev()]
    ));
    let expected = std::fs::read_to_string(fixture.join("java-diehard-recover.out")).unwrap();
    let got: Vec<&str> = r
        .output
        .lines()
        .skip_while(|l| !l.starts_with("Starting recovery"))
        .skip(1)
        .filter(|l| !l.starts_with("Finished in"))
        .collect();
    assert_eq!(
        expected.trim_end(),
        got.join("\n").trim_end(),
        "{}",
        r.summary()
    );
    assert_eq!(ec::exit_status::VIOLATION_SAFETY, r.code);
}

/// Recovery errors are reported like Java's exceptions.
#[test]
fn recover_errors() {
    let _g = lock();
    let _h = Hooks::new();
    let missing = scratch("missing").join("nonexistent");
    let r = tlc(&[base(1), args(&["-recover", &s(&missing), &diehard()])].concat());
    assert_eq!(ec::exit_status::ERROR, r.code);
    let msg = format!(
        "Error: TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\n\
See the User Output or TLC Console for clues to what happened.\nThe exception was a java.io.FileNotFoundException\n\
: {} (No such file or directory)",
        s(&missing.join("vars.chkpt"))
    );
    assert!(r.output.contains(&msg), "{}", r.output);
    // More workers than the checkpoint has trace files.
    let fixture =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/expected/checkpoint/java-diehard");
    let chk = scratch("java-diehard-2");
    copy_dir(&fixture, &chk);
    let r = tlc(&[base(2), args(&["-recover", &s(&chk), &diehard()])].concat());
    assert!(
        r.output.contains(&format!(
            "java.io.FileNotFoundException\n: {} (No such file or directory)",
            s(&chk.join("DieHard-1.chkpt"))
        )),
        "{}",
        r.output
    );
    assert!(r.recorded(ec::TLC_CHECKPOINT_RECOVER_START));
    assert!(!r.recorded(ec::TLC_STATS));
}

/// Java TLC recovers the port's checkpoints (only if `TLA2TOOLS_JAR` is
/// set; `JAVA` names the java executable, default `java`).
#[test]
fn java_recovers_port_checkpoint() {
    let Ok(jar) = std::env::var("TLA2TOOLS_JAR") else {
        eprintln!("TLA2TOOLS_JAR not set: skipped");
        return;
    };
    let java = std::env::var("JAVA").unwrap_or_else(|_| "java".into());
    let _g = lock();
    let _h = Hooks::new();
    let liveness: Vec<(String, String)> = ["EWD840.tla", "EWD840MC2.tla"]
        .iter()
        .map(|f| {
            (
                f.to_string(),
                std::fs::read_to_string(base_path().join("CodePlexBug08").join(f)).unwrap(),
            )
        })
        .collect();
    let mut lfs: Vec<(&str, &str)> = liveness
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    lfs.push(("EWD840MC2.cfg", LIVE_CFG));
    let cases: Vec<(PathBuf, &str, usize, u64, &[&str])> = vec![
        (
            spec_dir(
                "j-safety",
                &[("CkptSafety.tla", SAFETY), ("CkptSafety.cfg", SAFETY_CFG)],
            ),
            "CkptSafety",
            1,
            1500,
            &[],
        ),
        (
            spec_dir(
                "j-wide",
                &[("CkptWide.tla", WIDE), ("CkptWide.cfg", WIDE_CFG)],
            ),
            "CkptWide",
            1,
            20100,
            &["-gzip"],
        ),
        (spec_dir("j-live", &lfs), "EWD840MC2", 1, 700, &[]),
        (spec_dir("j-live3", &lfs), "EWD840MC2", 3, 700, &[]),
    ];
    for (dir, spec, workers, stop, extra) in cases {
        let mut a = base(workers);
        a.extend(args(extra));
        let meta = dir.join("meta");
        cp::set_test_stop_after_distinct(stop, true);
        let first = tlc(&[
            a.clone(),
            args(&[
                "-checkpoint",
                "1000",
                "-metadir",
                &s(&meta),
                &s(&dir.join(spec)),
            ]),
        ]
        .concat());
        cp::set_test_stop_after_distinct(0, false);
        assert!(
            first.recorded(ec::TLC_CHECKPOINT_END),
            "{}",
            first.summary()
        );
        let chk = sole_child(&meta);
        let (jchk, rchk) = (dir.join("java-chk"), dir.join("rust-chk"));
        copy_dir(&chk, &jchk);
        copy_dir(&chk, &rchk);
        let rec = tlc(&[
            a.clone(),
            args(&[
                "-checkpoint",
                "0",
                "-recover",
                &s(&rchk),
                &s(&dir.join(spec)),
            ]),
        ]
        .concat());
        let mut cmd = std::process::Command::new(&java);
        cmd.arg("-cp").arg(&jar).arg("tlc2.TLC").args(&a).args([
            "-checkpoint",
            "0",
            "-nowarning",
            "-recover",
            &s(&jchk),
            spec,
        ]);
        cmd.current_dir(&dir);
        let out = cmd.output().expect("run java");
        let jout = String::from_utf8_lossy(&out.stdout).to_string();
        let java_run = Run {
            rec: Recorder::new_arc(),
            code: out.status.code().unwrap_or(-1),
            output: jout.clone(),
        };
        assert_eq!(
            rec.code,
            java_run.code,
            "{}\n--- java:\n{}",
            rec.summary(),
            jout
        );
        let stats = |o: &str| {
            o.lines()
                .filter(|l| {
                    l.starts_with("Recovery completed")
                        || (l.contains("distinct states found,") && !l.starts_with("Progress"))
                })
                .map(|l| l.to_string())
                .collect::<Vec<_>>()
        };
        assert_eq!(stats(&rec.output), stats(&jout), "--- java:\n{}", jout);
        if workers == 1 {
            assert_eq!(rec.result(), java_run.result(), "--- java:\n{}", jout);
        }
    }
}

// ------------------------------------------------ FileUtilTest (port)

/// Java: `FileUtilTest#testReturnFromCheckpoint`: with `-recover`, the
/// checkpoint directory is the metadata directory (even if it does not exist).
#[test]
fn metadir_return_from_checkpoint() {
    let m = cp::MetaDir::recovered("abc".into());
    assert_eq!("abc", m.path);
}

/// Java: `FileUtilTest#testDuplicateStateDirCreation`
#[test]
fn metadir_duplicate_state_dir_creation() {
    let tmp = scratch("metadir-duplicate");
    let now = std::time::SystemTime::now();
    let mut m1 = cp::MetaDir::new(cp::meta_dir_name(now, &tmp, None));
    let mut m2 = cp::MetaDir::new(cp::meta_dir_name(now, &tmp, None));
    m1.ensure().unwrap();
    m2.ensure().unwrap();
    // Both succeed with different directories in tmp/states.
    assert_ne!(m1.path, m2.path);
    assert_eq!(tmp.join("states"), Path::new(&m1.path).parent().unwrap());
    assert_eq!(tmp.join("states"), Path::new(&m2.path).parent().unwrap());
}

/// Java: `FileUtilTest#testUseDifferentMetaDir`
#[test]
fn metadir_use_different_metadir() {
    let tmp = scratch("metadir-different");
    let meta = tmp.join("fizz").join("buzz");
    let mut m = cp::MetaDir::new(cp::meta_dir_name(
        std::time::SystemTime::now(),
        &tmp,
        Some(&s(&meta)),
    ));
    m.ensure().unwrap();
    assert_eq!(meta, Path::new(&m.path).parent().unwrap());
    assert!(Path::new(&m.path).is_dir());
}

/// The behavior-graph files (`nodes_N`, `ptrs_N`, `dgraph_N.chkpt`, cf.
/// `DiskGraphTest#testLookupExistingNode`): nodes come back in file order
/// with their successors and check bits.
#[test]
fn graph_files_round_trip() {
    let dir = scratch("graph");
    let nodes = vec![
        cp::DiskNode {
            fp: 1,
            tidx: 0,
            succ: vec![(2, 0), (u64::MAX - 5, 3)],
            checks: vec![true, false, true, false, false, true],
        },
        cp::DiskNode {
            fp: 0x8000_0000_0000_0001,
            tidx: -1,
            succ: vec![],
            checks: (0..130).map(|i| i % 7 == 0).collect(),
        },
    ];
    let expect: Vec<(u64, i32, Vec<(u64, i32)>, Vec<bool>)> = nodes
        .iter()
        .map(|n| (n.fp, n.tidx, n.succ.clone(), n.checks.clone()))
        .collect();
    cp::graph_begin_chkpt(&dir, 0, nodes.into_iter()).unwrap();
    cp::graph_commit_chkpt(&dir, 0).unwrap();
    let got = cp::graph_recover(&dir, 0).unwrap();
    assert_eq!(got.len(), expect.len());
    for (g, (fp, tidx, succ, checks)) in got.iter().zip(expect) {
        assert_eq!((g.fp, g.tidx, &g.succ), (fp, tidx, &succ));
        for (i, c) in checks.iter().enumerate() {
            assert_eq!(g.checks.get(i).copied().unwrap_or(false), *c, "bit {}", i);
        }
        assert!(g.checks.iter().skip(checks.len()).all(|b| !b));
    }
}

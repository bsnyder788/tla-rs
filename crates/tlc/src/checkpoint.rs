//! Checkpoints and recovery of breadth-first model checking: a port of
//! `ModelChecker.checkpoint`/`recover`, `TLCGlobals.doCheckPoint`,
//! `CheckpointSettings`, `InternTable.beginChkpt`/`recover`,
//! `DiskStateQueue.beginChkpt`/`recover`, `Worker.beginChkpt`/`recover`
//! (the trace files of `ConcurrentTLCTrace`), `DiskFPSet.recover(TLCTrace)`
//! and `AbstractDiskGraph.beginChkpt`/`recover`.
//!
//! The files are written in Java's formats and with Java's names, so that
//! Java TLC can recover from a checkpoint of the port and vice versa:
//!
//! | file | Java | content |
//! |---|---|---|
//! | `vars.chkpt` | `InternTable` | token counter, then every interned string (`UniqueString.write`) |
//! | `<root>-<w>.st` | `Worker.raf` | trace records `(LongNat predecessor ptr, ShortNat worker, long fp)` |
//! | `<root>-<w>.chkpt` | `Worker.beginChkpt` | length of the trace file, last record pointer |
//! | `<root>.st.chkpt` | `ConcurrentTLCTrace.commitChkpt` | empty marker (Toolbox) |
//! | `queue.chkpt`, `<n>` | `DiskStateQueue` | queue length and buffers, pool files of 8192 states (`.vos` streams) |
//! | `nodes_<i>`, `ptrs_<i>`, `dgraph_<i>.chkpt` | `AbstractDiskGraph` | behavior graph of liveness checking |
//! | `settings.chkpt` | `CheckpointSettings` | revision, seed, fingerprint polynomial, workers |
//!
//! Like Java's `DiskFPSet`, the fingerprint set is not written: recovery
//! re-inserts the fingerprints of the trace files.
//!
//! The port keeps the trace, the queue and the behavior graph in memory, so
//! a checkpoint appends the trace records added since the previous one,
//! writes all queued states (Java: only its two in-memory buffers, the rest
//! is already in pool files) and rewrites the behavior graph files.

use crate::value::Value;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::Mutex;

// ------------------------------------------------------------- TLCGlobals

/// `TLCGlobals.DEFAULT_CHECKPOINT_DURATION`: 30 minutes (and 42 ms, which
/// tells an explicit `-checkpoint 30` apart).
pub const DEFAULT_CHECKPOINT_DURATION: i64 = 30 * 60 * 1000 + 42;

static DURATION: AtomicI64 = AtomicI64::new(DEFAULT_CHECKPOINT_DURATION);
static FORCE: AtomicBool = AtomicBool::new(false);
static LAST: Mutex<Option<std::time::Instant>> = Mutex::new(None);
/// Test override of the `tlc2.TLC.stopAfter` system property (`i64::MIN`:
/// not overridden).
static STOP_AFTER: AtomicI64 = AtomicI64::new(i64::MIN);

/// A Java system property (`-Dname=value`): the port reads the environment
/// variable of the same name (also what `TLCGet("-Dname")` returns).
pub fn system_property(name: &str) -> Option<String> {
    std::env::var(name).ok()
}

/// `Integer.getInteger("tlc2.TLCGlobals.chkpt", DEFAULT_CHECKPOINT_DURATION)`:
/// the checkpoint interval (ms) without `-checkpoint`.
pub fn default_duration() -> i64 {
    system_property("tlc2.TLCGlobals.chkpt")
        .and_then(|v| v.trim().parse::<i32>().ok())
        .map_or(DEFAULT_CHECKPOINT_DURATION, |v| v as i64)
}

/// Set `TLCGlobals.chkptDuration` (ms; 0 disables checkpoints) and restart
/// the interval (`lastChkpt`).
pub fn set_duration(ms: i64) {
    DURATION.store(ms, Ordering::SeqCst);
    FORCE.store(false, Ordering::SeqCst);
    *LAST.lock().unwrap_or_else(|e| e.into_inner()) = Some(std::time::Instant::now());
}

/// `TLCGlobals.chkptDuration`.
pub fn duration() -> i64 {
    DURATION.load(Ordering::SeqCst)
}

/// `TLCGlobals.chkptExplicitlyEnabled()`.
pub fn explicitly_enabled() -> bool {
    let d = duration();
    d > 0 && d != DEFAULT_CHECKPOINT_DURATION
}

/// `TLCGlobals.forceChkpt()`: take a checkpoint at the next periodic work
/// (Java: requested through JMX).
pub fn force_checkpoint() {
    FORCE.store(true, Ordering::SeqCst);
}

/// `TLCGlobals.doCheckPoint()`: true iff a checkpoint should be taken now.
pub fn do_checkpoint() -> bool {
    if FORCE.swap(false, Ordering::SeqCst) {
        return true;
    }
    let d = duration();
    if d == 0 {
        return false;
    }
    let mut last = LAST.lock().unwrap_or_else(|e| e.into_inner());
    let now = std::time::Instant::now();
    let l = *last.get_or_insert(now);
    if now.duration_since(l).as_millis() as i64 >= d {
        *last = Some(now);
        return true;
    }
    false
}

/// `Long.getLong("tlc2.TLC.stopAfter", -1)`: stop model checking after this
/// many seconds (a developer feature of Java TLC, configured by a system
/// property).
pub fn stop_after() -> i64 {
    let o = STOP_AFTER.load(Ordering::SeqCst);
    if o != i64::MIN {
        return o;
    }
    system_property("tlc2.TLC.stopAfter")
        .and_then(|v| v.trim().parse::<i64>().ok())
        .unwrap_or(-1)
}

/// Override `tlc2.TLC.stopAfter` (tests; `None` restores the property).
pub fn set_stop_after(secs: Option<i64>) {
    STOP_AFTER.store(secs.unwrap_or(i64::MIN), Ordering::SeqCst);
}

/// `AbstractChecker.isTimeBound()`.
pub fn is_time_bound() -> bool {
    stop_after() != -1
}

/// `Boolean.getBoolean("tlc2.tool.ModelChecker.vetoCleanup")`: keep the
/// metadata directory after a successful run.
pub fn veto_cleanup() -> bool {
    system_property("tlc2.tool.ModelChecker.vetoCleanup")
        .is_some_and(|v| v.eq_ignore_ascii_case("true"))
}

/// `TLCGlobals.Version.revisionOrDev()`: the port has no build manifest.
pub fn revision_or_dev() -> &'static str {
    "development"
}

// ------------------------------------------------------------- metadir

/// `FileUtil.makeMetaDir`: the directory of a new run is
/// `<metadir or specDir/states>/<yy-MM-dd-HH-mm-ss.SSS>` (only its name; the
/// port creates it when the first checkpoint is taken, see [`MetaDir`]).
pub fn meta_dir_name(
    start: std::time::SystemTime,
    spec_dir: &Path,
    metadir: Option<&str>,
) -> String {
    let d = start
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default();
    // yyyy-MM-dd HH:mm:ss
    let local = crate::mp::format_local_timestamp(d.as_secs() as i64);
    let stamp = format!(
        "{}.{:03}",
        local.get(2..).unwrap_or("").replace([' ', ':'], "-"),
        d.subsec_millis()
    );
    let parent = match metadir {
        Some(m) => PathBuf::from(m),
        None => spec_dir.join("states"),
    };
    parent.join(stamp).to_string_lossy().to_string()
}

/// The metadata directory of a run (`AbstractChecker.metadir`).
#[derive(Clone)]
pub struct MetaDir {
    /// The path as Java prints it (`TLC_CHECKPOINT_START`).
    pub path: String,
    /// The directory exists (recovery, or a checkpoint has been taken).
    pub created: bool,
}

impl MetaDir {
    /// A new run's directory, created on first use.
    pub fn new(path: String) -> MetaDir {
        MetaDir {
            path,
            created: false,
        }
    }

    /// `-recover dir`: the checkpoint's directory (with Java's trailing
    /// separator).
    pub fn recovered(path: String) -> MetaDir {
        MetaDir {
            path,
            created: true,
        }
    }

    pub fn dir(&self) -> PathBuf {
        PathBuf::from(&self.path)
    }

    /// `FileUtil.createExclusiveDirectoryWithApproximateName`.
    pub fn ensure(&mut self) -> io::Result<()> {
        if self.created {
            return Ok(());
        }
        let p = PathBuf::from(&self.path);
        if let Some(parent) = p.parent().filter(|x| !x.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent)?;
        }
        match std::fs::create_dir(&p) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
                // Files.createTempDirectory(parent, name): the name plus a
                // random number.
                let mut n = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_nanos() as u64)
                    .unwrap_or(0);
                loop {
                    n = n
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    let q = PathBuf::from(format!("{}{}", self.path, n >> 1));
                    match std::fs::create_dir(&q) {
                        Ok(()) => {
                            self.path = q.to_string_lossy().to_string();
                            break;
                        }
                        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                        Err(e) => return Err(e),
                    }
                }
            }
            Err(e) => return Err(e),
        }
        self.created = true;
        Ok(())
    }

    /// `ModelChecker.cleanup`: `FileUtil.deleteDir(metadir, success)`. A
    /// successful run deletes the directory; otherwise only an empty
    /// directory is removed (`File.delete`).
    pub fn cleanup(&self, success: bool) {
        if !self.created {
            return;
        }
        let p = self.dir();
        if success {
            let _ = std::fs::remove_dir_all(&p);
        } else {
            let _ = std::fs::remove_dir(&p);
        }
    }
}

// ------------------------------------------------------------- data streams

/// A `DataOutputStream` / `BufferedRandomAccessFile` writer (big-endian,
/// with TLC's variable-length naturals).
#[derive(Default)]
pub struct DataOut {
    pub buf: Vec<u8>,
}

impl DataOut {
    pub fn write_byte(&mut self, b: u8) {
        self.buf.push(b);
    }
    pub fn write_short(&mut self, x: i16) {
        self.buf.extend_from_slice(&x.to_be_bytes());
    }
    pub fn write_int(&mut self, x: i32) {
        self.buf.extend_from_slice(&x.to_be_bytes());
    }
    pub fn write_long(&mut self, x: i64) {
        self.buf.extend_from_slice(&x.to_be_bytes());
    }
    /// `writeShortNat`.
    pub fn write_short_nat(&mut self, x: i32) {
        if x <= 0x7f {
            self.write_byte(x as u8);
        } else {
            self.write_short((x as i16).wrapping_neg());
        }
    }
    /// `writeNat`.
    pub fn write_nat(&mut self, x: i32) {
        if x <= 0x7fff {
            self.write_short(x as i16);
        } else {
            self.write_int(x.wrapping_neg());
        }
    }
    /// `writeLongNat`.
    pub fn write_long_nat(&mut self, x: i64) {
        if x <= 0x7fffffff {
            self.write_int(x as i32);
        } else {
            self.write_long(x.wrapping_neg());
        }
    }
}

/// Size of `writeLongNat(x)`.
pub fn long_nat_len(x: i64) -> u64 {
    if x <= 0x7fffffff {
        4
    } else {
        8
    }
}

/// Size of `writeShortNat(x)`.
pub fn short_nat_len(x: i32) -> u64 {
    if x <= 0x7f {
        1
    } else {
        2
    }
}

/// The reading counterpart of [`DataOut`].
pub struct DataIn<'a> {
    b: &'a [u8],
    pub pos: usize,
}

impl<'a> DataIn<'a> {
    pub fn new(b: &'a [u8]) -> Self {
        DataIn { b, pos: 0 }
    }
    pub fn at_eof(&self) -> bool {
        self.pos >= self.b.len()
    }
    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        if self.pos + n > self.b.len() {
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, ""));
        }
        let r = &self.b[self.pos..self.pos + n];
        self.pos += n;
        Ok(r)
    }
    pub fn read_byte(&mut self) -> io::Result<i8> {
        Ok(self.take(1)?[0] as i8)
    }
    pub fn read_short(&mut self) -> io::Result<i16> {
        Ok(i16::from_be_bytes(self.take(2)?.try_into().unwrap()))
    }
    pub fn read_int(&mut self) -> io::Result<i32> {
        Ok(i32::from_be_bytes(self.take(4)?.try_into().unwrap()))
    }
    pub fn read_long(&mut self) -> io::Result<i64> {
        Ok(i64::from_be_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub fn read_bytes(&mut self, n: usize) -> io::Result<&'a [u8]> {
        self.take(n)
    }
    pub fn read_short_nat(&mut self) -> io::Result<i32> {
        let res = self.read_byte()? as i32;
        if res >= 0 {
            return Ok(res);
        }
        let res = ((res << 8) | (self.read_byte()? as i32 & 0xFF)) as i16;
        Ok(res.wrapping_neg() as i32)
    }
    pub fn read_nat(&mut self) -> io::Result<i32> {
        let res = self.read_short()? as i32;
        if res >= 0 {
            return Ok(res);
        }
        let res = (res << 16) | (self.read_short()? as i32 & 0xFFFF);
        Ok(res.wrapping_neg())
    }
    pub fn read_long_nat(&mut self) -> io::Result<i64> {
        let res = self.read_int()? as i64;
        if res >= 0 {
            return Ok(res);
        }
        let res = (res << 32) | (self.read_int()? as i64 & 0xFFFFFFFF);
        Ok(res.wrapping_neg())
    }
}

// ------------------------------------------------------------- file helpers

/// `java.io.FileNotFoundException`'s message for a missing file.
pub fn not_found(path: &Path) -> io::Error {
    io::Error::new(
        io::ErrorKind::NotFound,
        format!("{} (No such file or directory)", path.display()),
    )
}

/// Read a file (`new FileInputStream(file)`).
pub fn read_file(path: &Path) -> io::Result<Vec<u8>> {
    std::fs::read(path).map_err(|e| {
        if e.kind() == io::ErrorKind::NotFound {
            not_found(path)
        } else {
            io::Error::new(e.kind(), format!("{} ({})", path.display(), e))
        }
    })
}

fn write_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut f = std::fs::File::create(path)?;
    f.write_all(bytes)?;
    Ok(())
}

/// `(oldChkpt.exists() && !oldChkpt.delete()) || !newChkpt.renameTo(oldChkpt)`.
fn commit(tmp: &Path, chkpt: &Path, what: &str) -> io::Result<()> {
    std::fs::rename(tmp, chkpt).map_err(|_| {
        io::Error::other(format!(
            "{}.commitChkpt: cannot delete {}",
            what,
            chkpt.display()
        ))
    })
}

/// The Java exception class and message of an I/O error during
/// checkpointing or recovery (`MP.printError(EC.GENERAL, e)`).
pub fn java_exception(e: &io::Error) -> (&'static str, String) {
    let class = match e.kind() {
        io::ErrorKind::NotFound => "java.io.FileNotFoundException",
        io::ErrorKind::UnexpectedEof => "java.io.EOFException",
        _ => "java.io.IOException",
    };
    (class, e.to_string())
}

// ------------------------------------------------------------- settings

/// `CheckpointSettings.Values`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SettingsValues {
    pub seed: i64,
    pub fp_index: i32,
    pub fp: i64,
    pub workers: i32,
}

const SETTINGS_LINES: usize = 5;
const SETTINGS_MAX_BYTES: usize = 4096;

/// `tlc2.tool.CheckpointSettings`: `settings.chkpt`, the seed, fingerprint
/// polynomial and number of workers of the run that wrote a checkpoint.
pub struct CheckpointSettings {
    metadir: PathBuf,
    from_chkpt: PathBuf,
    workers: usize,
}

impl CheckpointSettings {
    pub fn new(
        metadir: impl Into<PathBuf>,
        from_chkpt: impl Into<PathBuf>,
        workers: usize,
    ) -> Self {
        CheckpointSettings {
            metadir: metadir.into(),
            from_chkpt: from_chkpt.into(),
            workers,
        }
    }

    /// `CheckpointSettings(directory, workers)`.
    pub fn same_dir(dir: impl Into<PathBuf>, workers: usize) -> Self {
        let d = dir.into();
        Self::new(d.clone(), d, workers)
    }

    fn file(dir: &Path, ext: &str) -> PathBuf {
        dir.join(if ext == "tmp" {
            "settings.tmp.chkpt".to_string()
        } else {
            format!("settings.{}", ext)
        })
    }

    fn text(&self) -> String {
        let idx = crate::modules::fp_index();
        let poly = crate::fp64::POLYS[idx] as i64;
        format!(
            "revision={}\nseed={}\nfpIndex={}\nfp={}\nworkers={}\n",
            revision_or_dev(),
            crate::modules::random_seed(),
            fingerprint_index(poly),
            poly,
            self.workers
        )
    }

    /// `beginChkpt`: write the temporary sidecar.
    pub fn begin_chkpt(&self) -> io::Result<()> {
        let tmp = Self::file(&self.metadir, "tmp");
        let r = write_file(&tmp, self.text().as_bytes());
        if r.is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
        r
    }

    /// `commitChkpt`: atomically replace `settings.chkpt`.
    pub fn commit_chkpt(&self) -> io::Result<()> {
        let tmp = Self::file(&self.metadir, "tmp");
        let chkpt = Self::file(&self.metadir, "chkpt");
        std::fs::rename(&tmp, &chkpt).map_err(|e| {
            if e.kind() == io::ErrorKind::NotFound {
                io::Error::new(io::ErrorKind::NotFound, tmp.display().to_string())
            } else {
                e
            }
        })
    }

    /// `recover`: compare the stored settings with this run's, warning about
    /// differences. None if there is no sidecar (a legacy checkpoint) or it
    /// could not be checked.
    pub fn recover(&self) -> io::Result<Option<SettingsValues>> {
        let file = Self::file(&self.from_chkpt, "chkpt");
        if !file.is_file() {
            return Ok(None);
        }
        let bytes = match std::fs::read(&file) {
            Ok(b) => b,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        if bytes.len() > SETTINGS_MAX_BYTES {
            warn_unverifiable("malformed");
            return Ok(None);
        }
        let Ok(text) = String::from_utf8(bytes) else {
            warn_unverifiable("malformed");
            return Ok(None);
        };
        let Some(v) = self.parse(&text) else {
            return Ok(None);
        };
        self.warn_if_differ(&v);
        Ok(Some(v))
    }

    fn parse(&self, text: &str) -> Option<SettingsValues> {
        let mut raw: Vec<&str> = text.split('\n').collect();
        if raw.last().is_some_and(|l| l.is_empty()) {
            raw.pop();
        }
        let lines: Vec<&str> = raw
            .iter()
            .map(|l| l.strip_suffix('\r').unwrap_or(l))
            .collect();
        if lines.is_empty() {
            warn_unverifiable("truncated");
            return None;
        }
        let Some(revision) = settings_string(lines[0], "revision") else {
            warn_unverifiable("malformed");
            return None;
        };
        let current = revision_or_dev();
        if revision != current {
            let _ = crate::mp::print_warning(
                crate::ec::TLC_CHECKPOINT_RECOVER_REVISION_MISMATCH,
                &[revision.to_string(), current.to_string()],
            );
            return None;
        }
        if lines.len() < SETTINGS_LINES {
            warn_unverifiable("truncated");
            return None;
        }
        if lines.len() > SETTINGS_LINES {
            warn_unverifiable("malformed");
            return None;
        }
        let seed = settings_long(lines[1], "seed");
        let fp_index = settings_int(lines[2], "fpIndex");
        let fp = settings_long(lines[3], "fp");
        let workers = settings_int(lines[4], "workers");
        let (Some(seed), Some(fp_index), Some(fp), Some(workers)) = (seed, fp_index, fp, workers)
        else {
            warn_unverifiable("malformed");
            return None;
        };
        if workers < 1 {
            warn_unverifiable("invalid workers");
            return None;
        }
        if fp_index < 0
            || fp_index as usize >= crate::fp64::POLYS.len()
            || crate::fp64::POLYS[fp_index as usize] as i64 != fp
        {
            warn_unverifiable("invalid fingerprint");
            return None;
        }
        Some(SettingsValues {
            seed,
            fp_index,
            fp,
            workers,
        })
    }

    fn warn_if_differ(&self, original: &SettingsValues) {
        let idx = crate::modules::fp_index();
        let poly = crate::fp64::POLYS[idx] as i64;
        let current_fp_index = fingerprint_index(poly);
        let seed = crate::modules::random_seed();
        let workers = self.workers as i32;
        let mut changed: Vec<&str> = vec![];
        if original.seed != seed {
            changed.push("seed");
        }
        if original.fp_index != current_fp_index || original.fp != poly {
            changed.push("fingerprint");
        }
        if original.workers != workers {
            changed.push("workers");
        }
        if changed.is_empty() {
            return;
        }
        let _ = crate::mp::print_warning(
            crate::ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH,
            &[
                original.seed.to_string(),
                original.fp_index.to_string(),
                original.workers.to_string(),
                original.fp.to_string(),
                seed.to_string(),
                current_fp_index.to_string(),
                workers.to_string(),
                poly.to_string(),
                changed.join(", "),
            ],
        );
    }
}

fn warn_unverifiable(reason: &str) {
    let _ = crate::mp::print_warning(
        crate::ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE,
        &[reason.to_string()],
    );
}

/// The `FP64.Polys` index of `poly` (-1 if not in the table).
fn fingerprint_index(poly: i64) -> i32 {
    crate::fp64::POLYS
        .iter()
        .position(|p| *p as i64 == poly)
        .map_or(-1, |i| i as i32)
}

fn settings_string<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let v = line.strip_prefix(key)?.strip_prefix('=')?;
    (!v.is_empty()).then_some(v)
}

/// `Long.valueOf`: an optional sign and decimal digits.
fn java_parse_long(s: &str) -> Option<i64> {
    let digits = s.strip_prefix(['-', '+']).unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse::<i64>().ok()
}

fn settings_long(line: &str, key: &str) -> Option<i64> {
    java_parse_long(settings_string(line, key)?)
}

fn settings_int(line: &str, key: &str) -> Option<i32> {
    let v = settings_long(line, key)?;
    i32::try_from(v).ok()
}

// ------------------------------------------------------------- intern table

/// `InternTable.beginChkpt`: write `vars.tmp`.
pub fn intern_begin_chkpt(dir: &Path) -> io::Result<()> {
    let (cnt, entries) = tla_front::intern::snapshot();
    let mut out = DataOut::default();
    out.write_int(cnt as i32);
    for (tok, s) in entries {
        let b = crate::vos::java_low_bytes(s);
        out.write_int(tok as i32);
        // UniqueString.getVarLoc(): the port does not attach variable
        // locations to strings (Java assigns them again when it processes
        // the spec).
        out.write_int(-1);
        out.write_int(b.len() as i32);
        out.buf.extend_from_slice(&b);
    }
    write_file(&dir.join("vars.tmp"), &out.buf)
}

/// `InternTable.commitChkpt`.
pub fn intern_commit_chkpt(dir: &Path) -> io::Result<()> {
    commit(
        &dir.join("vars.tmp"),
        &dir.join("vars.chkpt"),
        "InternTable",
    )
}

/// `InternTable.recover`: enter the strings of `vars.chkpt` with their
/// tokens (before the spec is parsed).
pub fn intern_recover(dir: &Path) -> io::Result<()> {
    let bytes = read_file(&dir.join("vars.chkpt"))?;
    let mut d = DataIn::new(&bytes);
    let cnt = d.read_int()?;
    let mut entries = vec![];
    while !d.at_eof() {
        let tok = d.read_int()?;
        let _loc = d.read_int()?;
        let len = d.read_int()?;
        if len < 0 {
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, ""));
        }
        let s = crate::vos::java_chars_of_bytes(d.read_bytes(len as usize)?);
        entries.push((tok as u32, s));
    }
    tla_front::intern::recover(cnt.max(0) as u32, &entries);
    Ok(())
}

// ------------------------------------------------------------- trace files

/// A trace record (`Worker.writeState`): the predecessor's trace index
/// (`u64::MAX` for an initial state) and the state's fingerprint. A trace
/// index holds the worker in its top bits, see
/// [`crate::parallel::TRACE_WORKER_SHIFT`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rec {
    pub parent: u64,
    pub fp: u64,
}

/// `Worker.raf` of each worker: the Java file position of each record
/// written so far.
#[derive(Default)]
pub struct TraceFiles {
    pub offsets: Vec<Vec<u64>>,
    /// `raf.getFilePointer()`.
    pub len: Vec<u64>,
    /// `Worker.lastPtr`.
    pub last_ptr: Vec<u64>,
}

fn split_index(idx: u64) -> (usize, usize) {
    (
        (idx >> crate::parallel::TRACE_WORKER_SHIFT) as usize,
        (idx & crate::parallel::TRACE_INDEX_MASK) as usize,
    )
}

impl TraceFiles {
    pub fn new(workers: usize) -> Self {
        TraceFiles {
            offsets: vec![vec![]; workers],
            len: vec![0; workers],
            last_ptr: vec![0; workers],
        }
    }

    fn grow(&mut self, workers: usize) {
        while self.offsets.len() < workers {
            self.offsets.push(vec![]);
            self.len.push(0);
            self.last_ptr.push(0);
        }
    }

    /// `(workerId, uid)` of the state with trace index `idx`
    /// (`TLCState.workerId`/`uid`).
    pub fn java_ptr(&self, idx: u64) -> (i32, i64) {
        let (w, i) = split_index(idx);
        let p = self
            .offsets
            .get(w)
            .and_then(|o| o.get(i))
            .copied()
            .unwrap_or(0);
        (w as i32, p as i64)
    }

    /// `Worker.beginChkpt` of every worker: append the records added since
    /// the last checkpoint to `<root>-<w>.st` and write `<root>-<w>.tmp`.
    /// `traces[w]` holds all records of worker `w`.
    pub fn begin_chkpt(&mut self, dir: &Path, root: &str, traces: &[&[Rec]]) -> io::Result<()> {
        self.grow(traces.len());
        let n = traces.len();
        let mut bufs: Vec<DataOut> = (0..n).map(|_| DataOut::default()).collect();
        // A record's size depends on its predecessor's position, which may
        // be in another worker's file: write in causal order.
        loop {
            let mut progress = false;
            let mut done = true;
            for w in 0..n {
                let t = traces[w];
                while self.offsets[w].len() < t.len() {
                    let r = t[self.offsets[w].len()];
                    let (pptr, pw) = if r.parent == u64::MAX {
                        (1i64, w)
                    } else {
                        let (pw, pi) = split_index(r.parent);
                        match self.offsets.get(pw).and_then(|o| o.get(pi)) {
                            Some(p) => (*p as i64, pw),
                            None if pw < n && pi < traces[pw].len() => break,
                            // A predecessor that is not in this run's trace
                            // (recovered with fewer workers): an initial state.
                            None => (1i64, w),
                        }
                    };
                    let pos = self.len[w];
                    let b = &mut bufs[w];
                    b.write_long_nat(pptr);
                    b.write_short_nat(pw as i32);
                    b.write_long(r.fp as i64);
                    self.len[w] = pos + long_nat_len(pptr) + short_nat_len(pw as i32) + 8;
                    self.last_ptr[w] = pos;
                    self.offsets[w].push(pos);
                    progress = true;
                }
                if self.offsets[w].len() < t.len() {
                    done = false;
                }
            }
            if done {
                break;
            }
            if !progress {
                return Err(io::Error::other("Trace.beginChkpt: inconsistent trace"));
            }
        }
        for (w, b) in bufs.iter().enumerate() {
            let st = dir.join(format!("{}-{}.st", root, w));
            let start = self.len[w] - b.buf.len() as u64;
            let mut f = std::fs::OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(false)
                .open(&st)?;
            use std::io::Seek;
            f.seek(io::SeekFrom::Start(start))?;
            f.write_all(&b.buf)?;
            f.set_len(self.len[w])?;
            let mut c = DataOut::default();
            c.write_long(self.len[w] as i64);
            c.write_long(self.last_ptr[w] as i64);
            write_file(&dir.join(format!("{}-{}.tmp", root, w)), &c.buf)?;
        }
        Ok(())
    }

    /// `ConcurrentTLCTrace.commitChkpt`.
    pub fn commit_chkpt(&self, dir: &Path, root: &str) -> io::Result<()> {
        for w in 0..self.offsets.len() {
            commit(
                &dir.join(format!("{}-{}.tmp", root, w)),
                &dir.join(format!("{}-{}.chkpt", root, w)),
                "Trace",
            )?;
        }
        // The (empty) files of TLCTrace that the Toolbox looks for.
        for f in [format!("{}.st", root), format!("{}.st.chkpt", root)] {
            let p = dir.join(f);
            if !p.exists() {
                write_file(&p, &[])?;
            }
        }
        Ok(())
    }

    /// `ConcurrentTLCTrace.recover`: the records of the trace files of
    /// workers `0..workers` up to their checkpointed length.
    pub fn recover(
        dir: &Path,
        root: &str,
        workers: usize,
    ) -> io::Result<(TraceFiles, Vec<Vec<Rec>>)> {
        let mut tf = TraceFiles::new(workers);
        let mut raw: Vec<Vec<(i64, i32, u64)>> = vec![];
        for w in 0..workers {
            let c = read_file(&dir.join(format!("{}-{}.chkpt", root, w)))?;
            let mut d = DataIn::new(&c);
            let pos = d.read_long()?;
            let last = d.read_long()?;
            let st = dir.join(format!("{}-{}.st", root, w));
            let bytes = read_file(&st)?;
            if (bytes.len() as u64) < pos as u64 {
                return Err(io::Error::new(io::ErrorKind::UnexpectedEof, ""));
            }
            let mut d = DataIn::new(&bytes[..pos as usize]);
            let mut recs = vec![];
            while !d.at_eof() {
                tf.offsets[w].push(d.pos as u64);
                let prev = d.read_long_nat()?;
                let pw = d.read_short_nat()?;
                let fp = d.read_long()? as u64;
                recs.push((prev, pw, fp));
            }
            tf.len[w] = pos as u64;
            tf.last_ptr[w] = last as u64;
            raw.push(recs);
        }
        let mut out: Vec<Vec<Rec>> = Vec::with_capacity(workers);
        for recs in &raw {
            let mut v = Vec::with_capacity(recs.len());
            for &(prev, pw, fp) in recs {
                let parent = if prev == 1 {
                    u64::MAX
                } else {
                    match tf
                        .offsets
                        .get(pw as usize)
                        .and_then(|o| o.binary_search(&(prev as u64)).ok())
                    {
                        Some(i) => ((pw as u64) << crate::parallel::TRACE_WORKER_SHIFT) | i as u64,
                        None => u64::MAX,
                    }
                };
                v.push(Rec { parent, fp });
            }
            out.push(v);
        }
        Ok((tf, out))
    }

    /// The trace index of the record at Java position `(worker, ptr)`.
    pub fn index_of(&self, worker: i32, ptr: i64) -> Option<u64> {
        let i = self
            .offsets
            .get(worker as usize)?
            .binary_search(&(ptr as u64))
            .ok()?;
        Some(((worker as u64) << crate::parallel::TRACE_WORKER_SHIFT) | i as u64)
    }
}

// ------------------------------------------------------------- state queue

/// `DiskStateQueue.BufSize`: states per buffer and pool file.
pub const QUEUE_BUF_SIZE: usize = 8192;

/// A state of the queue as written by `TLCState.write`.
#[derive(Clone, Debug)]
pub struct QState {
    pub values: Vec<Value>,
    pub worker: i32,
    pub uid: i64,
    pub level: i32,
}

/// The pool files of the committed queue checkpoint (`lastLoPool` ..
/// `hiPool - 1`), deleted when the next checkpoint is committed.
#[derive(Default, Clone, Copy)]
pub struct QueuePools {
    pub lo: i32,
    pub hi: i32,
}

fn write_state(
    vos: &mut crate::vos::ValueOutputStream,
    values: &[Value],
    worker: i32,
    uid: i64,
    level: i32,
) -> io::Result<()> {
    if level > i16::MAX as i32 {
        return Err(io::Error::other("TLC_TRACE_TOO_LONG"));
    }
    vos.write_short_nat(worker as i16);
    vos.write_long_nat(uid);
    vos.write_short_nat(level as i16);
    for v in values {
        vos.write_value(v)?;
    }
    Ok(())
}

fn read_state(vis: &mut crate::vos::ValueInputStream, nvars: usize) -> io::Result<QState> {
    let worker = vis.read_short_nat()? as i32;
    let uid = vis.read_long_nat()?;
    let level = vis.read_short_nat()? as i32;
    let mut values = Vec::with_capacity(nvars);
    for _ in 0..nvars {
        values.push(vis.read_external()?);
    }
    Ok(QState {
        values,
        worker,
        uid,
        level,
    })
}

/// `DiskStateQueue.beginChkpt`: write `queue.tmp` (and pool files) for the
/// states `states` (in queue order), reporting `len` as the queue length.
/// The first [`QUEUE_BUF_SIZE`] states go to the dequeue buffer, full pool
/// files follow (numbered after the previous checkpoint's), the rest goes to
/// the enqueue buffer. Returns the pool files written.
pub fn queue_begin_chkpt<'a, I>(
    dir: &Path,
    len: i64,
    states: I,
    count: usize,
    prev: QueuePools,
) -> io::Result<QueuePools>
where
    I: Iterator<Item = (&'a [Value], i32, i64, i32)>,
{
    let b = QUEUE_BUF_SIZE;
    let deq = count.min(b);
    let rest = count - deq;
    let pools = rest / b;
    let enq = rest - pools * b;
    let base = prev.hi.max(0);
    let lo_pool = base + 1;
    let hi_pool = base + pools as i32;
    let mut it = states;
    // queue.tmp: header, enqueue buffer, dequeue buffer.
    let mut deq_states = Vec::with_capacity(deq);
    for _ in 0..deq {
        deq_states.push(it.next().ok_or_else(|| io::Error::other("queue changed"))?);
    }
    for p in 0..pools {
        let mut vos = crate::vos::ValueOutputStream::new(dir.join((base + p as i32).to_string()))?;
        for _ in 0..b {
            let (v, w, u, l) = it.next().ok_or_else(|| io::Error::other("queue changed"))?;
            write_state(&mut vos, v, w, u, l)?;
        }
        vos.close()?;
    }
    let mut vos = crate::vos::ValueOutputStream::new(dir.join("queue.tmp"))?;
    vos.write_long_nat(len);
    vos.write_int(lo_pool);
    vos.write_int(hi_pool);
    vos.write_int(enq as i32);
    vos.write_int((b - deq) as i32);
    for _ in 0..enq {
        let (v, w, u, l) = it.next().ok_or_else(|| io::Error::other("queue changed"))?;
        write_state(&mut vos, v, w, u, l)?;
    }
    for (v, w, u, l) in deq_states {
        write_state(&mut vos, v, w, u, l)?;
    }
    vos.close()?;
    Ok(QueuePools {
        lo: base,
        hi: hi_pool,
    })
}

/// `DiskStateQueue.commitChkpt`: publish `queue.chkpt` and delete the pool
/// files of the previous checkpoint.
pub fn queue_commit_chkpt(dir: &Path, prev: QueuePools) -> io::Result<()> {
    commit(
        &dir.join("queue.tmp"),
        &dir.join("queue.chkpt"),
        "DiskStateQueue",
    )?;
    for i in prev.lo..prev.hi {
        let _ = std::fs::remove_file(dir.join(i.to_string()));
    }
    Ok(())
}

/// `DiskStateQueue.recover`: the queue length and states of `queue.chkpt`
/// (dequeue buffer, pool files `loPool - 1 .. hiPool - 1`, enqueue buffer).
pub fn queue_recover(dir: &Path, nvars: usize) -> io::Result<(i64, Vec<QState>, QueuePools)> {
    let path = dir.join("queue.chkpt");
    let raw = read_file(&path)?;
    let mut vis = crate::vos::ValueInputStream::from_bytes(raw, crate::vos::use_gzip())?;
    let len = vis.read_long_nat()?;
    let lo_pool = vis.read_int()?;
    let hi_pool = vis.read_int()?;
    let enq_index = vis.read_int()?;
    let deq_index = vis.read_int()?;
    let b = QUEUE_BUF_SIZE as i32;
    if !(0..=b).contains(&enq_index) || !(0..=b).contains(&deq_index) {
        return Err(io::Error::other(format!(
            "{}: bad queue buffers",
            path.display()
        )));
    }
    let mut enq = Vec::with_capacity(enq_index as usize);
    for _ in 0..enq_index {
        enq.push(read_state(&mut vis, nvars)?);
    }
    let mut states = Vec::new();
    for _ in deq_index..b {
        states.push(read_state(&mut vis, nvars)?);
    }
    let last_lo = lo_pool - 1;
    for p in last_lo.max(0)..hi_pool {
        let f = dir.join(p.to_string());
        let raw = read_file(&f)?;
        let mut v = crate::vos::ValueInputStream::from_bytes(raw, crate::vos::use_gzip())?;
        for _ in 0..b {
            states.push(read_state(&mut v, nvars)?);
        }
    }
    states.extend(enq);
    Ok((
        len,
        states,
        QueuePools {
            lo: last_lo.max(0),
            hi: hi_pool.max(last_lo.max(0)),
        },
    ))
}

// ------------------------------------------------------------- behavior graph

/// A node of the behavior graph as stored in `nodes_<i>` (`GraphNode`).
pub struct DiskNode {
    pub fp: u64,
    pub tidx: i32,
    /// Successors (fingerprint, tableau index).
    pub succ: Vec<(u64, i32)>,
    /// `checks`: `slen` state bits, then `alen` action bits per transition.
    pub checks: Vec<bool>,
}

/// `AbstractDiskGraph.beginChkpt`: write the graph `soln` (Java appends to
/// these files as nodes are added; the port rewrites them) and
/// `dgraph_<soln>.chkpt.tmp`.
pub fn graph_begin_chkpt(
    dir: &Path,
    soln: usize,
    nodes: impl Iterator<Item = DiskNode>,
) -> io::Result<()> {
    let mut nf = DataOut::default();
    let mut pf = DataOut::default();
    for n in nodes {
        let ptr = nf.buf.len() as i64;
        pf.write_long(n.fp as i64);
        pf.write_int(n.tidx);
        pf.write_long_nat(ptr);
        nf.write_nat((n.succ.len() * 3) as i32);
        for (fp, t) in &n.succ {
            nf.write_int((fp >> 32) as i32);
            nf.write_int(*fp as u32 as i32);
            nf.write_int(*t);
        }
        // BitVector.write: the words that hold a set bit.
        let words = n.checks.iter().rposition(|b| *b).map_or(0, |i| i / 64 + 1);
        nf.write_nat(words as i32);
        for w in 0..words {
            let mut x = 0u64;
            for bit in 0..64 {
                if n.checks.get(w * 64 + bit).copied().unwrap_or(false) {
                    x |= 1 << bit;
                }
            }
            nf.write_long(x as i64);
        }
    }
    write_file(&dir.join(format!("nodes_{}.tmp", soln)), &nf.buf)?;
    write_file(&dir.join(format!("ptrs_{}.tmp", soln)), &pf.buf)?;
    let mut c = DataOut::default();
    c.write_long(nf.buf.len() as i64);
    c.write_long(pf.buf.len() as i64);
    write_file(&dir.join(format!("dgraph_{}.chkpt.tmp", soln)), &c.buf)
}

/// `AbstractDiskGraph.commitChkpt`.
pub fn graph_commit_chkpt(dir: &Path, soln: usize) -> io::Result<()> {
    for f in ["nodes", "ptrs"] {
        commit(
            &dir.join(format!("{}_{}.tmp", f, soln)),
            &dir.join(format!("{}_{}", f, soln)),
            "DiskGraph",
        )?;
    }
    commit(
        &dir.join(format!("dgraph_{}.chkpt.tmp", soln)),
        &dir.join(format!("dgraph_{}.chkpt", soln)),
        "DiskGraph",
    )
}

/// `AbstractDiskGraph.recover`: the nodes in the order of the node-pointer
/// file (`makeNodePtrTbl`), each as last written. `slen`/`alen` give the
/// number of check bits.
pub fn graph_recover(dir: &Path, soln: usize) -> io::Result<Vec<DiskNode>> {
    let c = read_file(&dir.join(format!("dgraph_{}.chkpt", soln)))?;
    let mut d = DataIn::new(&c);
    let node_pos = d.read_long()? as usize;
    let ptr_pos = d.read_long()? as usize;
    let nodes = read_file(&dir.join(format!("nodes_{}", soln)))?;
    let ptrs = read_file(&dir.join(format!("ptrs_{}", soln)))?;
    if nodes.len() < node_pos || ptrs.len() < ptr_pos {
        return Err(io::Error::new(io::ErrorKind::UnexpectedEof, ""));
    }
    let mut p = DataIn::new(&ptrs[..ptr_pos]);
    let mut out = vec![];
    while !p.at_eof() {
        let fp = p.read_long()? as u64;
        let tidx = p.read_int()?;
        let loc = p.read_long_nat()? as usize;
        if loc > node_pos {
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, ""));
        }
        let mut n = DataIn::new(&nodes[loc..]);
        let cnt = n.read_nat()? as usize;
        let mut ints = Vec::with_capacity(cnt);
        for _ in 0..cnt {
            ints.push(n.read_int()?);
        }
        let words = n.read_nat()? as usize;
        let mut checks = Vec::with_capacity(words * 64);
        for _ in 0..words {
            let x = n.read_long()? as u64;
            for bit in 0..64 {
                checks.push(x & (1 << bit) != 0);
            }
        }
        let succ = ints
            .chunks(3)
            .filter(|c| c.len() == 3)
            .map(|c| ((((c[0] as u32 as u64) << 32) | c[1] as u32 as u64), c[2]))
            .collect();
        out.push(DiskNode {
            fp,
            tidx,
            succ,
            checks,
        });
    }
    Ok(out)
}

// ------------------------------------------------------------- run state

/// The checkpointing state of a model-checking run (`ModelChecker`'s
/// metadir, `fromChkpt` and the positions of its checkpoint files).
pub struct Run {
    pub meta: MetaDir,
    /// `tool.getRootName()`: names the trace files.
    pub root: String,
    /// `-recover`: the checkpoint to recover from (`fromChkpt`).
    pub from: Option<String>,
    pub trace: TraceFiles,
    pub pools: QueuePools,
}

impl Run {
    pub fn new(meta: MetaDir, root: String, from: Option<String>) -> Run {
        Run {
            meta,
            root,
            from,
            trace: TraceFiles::default(),
            pools: QueuePools::default(),
        }
    }

    /// `CheckpointSettings(metadir, fromChkpt, workers)`.
    pub fn settings(&self, workers: usize) -> CheckpointSettings {
        let from = self.from.clone().unwrap_or_else(|| self.meta.path.clone());
        CheckpointSettings::new(self.meta.dir(), PathBuf::from(from), workers)
    }
}

/// Test hook (not a Java setting): stop the search like `ModelChecker.stop()`
/// once at least this many distinct states were found (checked every 64
/// states, so the point is deterministic with one worker). If `time_bound`,
/// the run is treated as time-bound (`tlc2.TLC.stopAfter`): a checkpoint is
/// taken when it ends. 0 disables.
static TEST_STOP_AFTER_DISTINCT: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
static TEST_STOP_TIME_BOUND: AtomicBool = AtomicBool::new(false);
/// Test hook: the interval (ms) of the periodic work (Java: 3 s, then
/// `TLCGlobals.progressInterval`, 60 s). 0: not overridden.
static TEST_PERIODIC_MS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

pub fn set_test_stop_after_distinct(n: u64, time_bound: bool) {
    TEST_STOP_TIME_BOUND.store(time_bound, Ordering::SeqCst);
    TEST_STOP_AFTER_CHECKPOINT.store(false, Ordering::SeqCst);
    TEST_STOP_AFTER_DISTINCT.store(n, Ordering::SeqCst);
}

/// Test hook: [`set_test_stop_after_distinct`]'s stop is delayed until a
/// checkpoint has completed (so a test of periodic checkpoints doesn't
/// depend on how many states the workers explore before the first periodic
/// tick). Call after `set_test_stop_after_distinct`.
static TEST_STOP_AFTER_CHECKPOINT: AtomicBool = AtomicBool::new(false);
static TEST_CHECKPOINT_TAKEN: AtomicBool = AtomicBool::new(false);

pub fn set_test_stop_after_checkpoint(on: bool) {
    TEST_CHECKPOINT_TAKEN.store(false, Ordering::SeqCst);
    TEST_STOP_AFTER_CHECKPOINT.store(on, Ordering::SeqCst);
}

/// A checkpoint was completed (for [`set_test_stop_after_checkpoint`]).
pub fn note_test_checkpoint() {
    TEST_CHECKPOINT_TAKEN.store(true, Ordering::SeqCst);
}

/// Is [`set_test_stop_after_distinct`]'s hook armed?
#[inline]
pub fn test_stop_armed() -> bool {
    TEST_STOP_AFTER_DISTINCT.load(Ordering::Relaxed) != 0
}

/// Has the search reached [`set_test_stop_after_distinct`]'s bound?
#[inline]
pub fn test_stop_due(distinct: u64) -> bool {
    let n = TEST_STOP_AFTER_DISTINCT.load(Ordering::Relaxed);
    n != 0
        && distinct >= n
        && (!TEST_STOP_AFTER_CHECKPOINT.load(Ordering::Relaxed)
            || TEST_CHECKPOINT_TAKEN.load(Ordering::Relaxed))
}

/// Disarm the stop hook; returns whether the stop counts as time-bound.
pub fn take_test_stop() -> bool {
    TEST_STOP_AFTER_DISTINCT.store(0, Ordering::SeqCst);
    TEST_STOP_TIME_BOUND.load(Ordering::SeqCst)
}

pub fn set_test_periodic_ms(ms: Option<u64>) {
    TEST_PERIODIC_MS.store(ms.unwrap_or(0), Ordering::SeqCst);
}

pub fn test_periodic_ms() -> Option<u64> {
    match TEST_PERIODIC_MS.load(Ordering::Relaxed) {
        0 => None,
        n => Some(n),
    }
}

/// `AbstractChecker.scheduleTermination`: stop the search after
/// `tlc2.TLC.stopAfter` seconds (sets the flag of `TLCSet("exit", TRUE)`,
/// i.e. `ModelChecker.stop()`). Cancelled when dropped.
pub struct StopTimer {
    cancel: std::sync::Arc<(Mutex<bool>, std::sync::Condvar)>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl StopTimer {
    pub fn start() -> Option<StopTimer> {
        let secs = stop_after();
        if secs <= 0 {
            return None;
        }
        let cancel = std::sync::Arc::new((Mutex::new(false), std::sync::Condvar::new()));
        let c = cancel.clone();
        let handle = std::thread::Builder::new()
            .name("TLCStopAfterTimer".into())
            .spawn(move || {
                let deadline =
                    std::time::Instant::now() + std::time::Duration::from_secs(secs as u64);
                let (m, cv) = &*c;
                let mut g = m.lock().unwrap_or_else(|e| e.into_inner());
                while !*g {
                    let now = std::time::Instant::now();
                    if now >= deadline {
                        crate::modules::EXIT_REQUESTED.store(true, Ordering::SeqCst);
                        return;
                    }
                    g = cv
                        .wait_timeout(g, deadline - now)
                        .unwrap_or_else(|e| e.into_inner())
                        .0;
                }
            })
            .ok()?;
        Some(StopTimer {
            cancel,
            handle: Some(handle),
        })
    }
}

impl Drop for StopTimer {
    fn drop(&mut self) {
        let (m, cv) = &*self.cancel;
        *m.lock().unwrap_or_else(|e| e.into_inner()) = true;
        cv.notify_all();
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

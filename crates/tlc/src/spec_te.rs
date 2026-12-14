//! Trace exploration (TE) spec generation: port of `tlc2.TraceExplorationSpec`,
//! `tlc2.output.ErrorTraceMessagePrinterRecorder`,
//! `tlc2.output.SpecTraceExpressionWriter` (the parts used for SpecTE),
//! `tlc2.output.AbstractSpecWriter`, `tlc2.output.SpecWriterUtilities` and
//! `tlc2.model.{MCError, MCState, MCVariable}`.
//!
//! When TLC finds an error trace (and SpecTE generation is enabled, see
//! [`TeArgs::enabled`]), a monolithic spec `<Spec>_TTrace_<secs>.tla` (or the
//! file given with `-teSpecOutDir`) is written after `TLC_FINISHED`. The spec
//! re-creates the error trace (`_init`, `_next` over `_TETrace`) and carries
//! its own configuration in a `---- CONFIG ... ----` section; it is checked
//! with `-config <Spec>_TTrace_<secs>.tla`.
//!
//! The binary trace (`<name>.bin`, written in Java by the
//! `_TLCTrace!_TLCTraceSilent` post-condition that `TraceExplorationSpec`
//! adds unless `-noGenerateSpecTEBin`) is not generated, in model checking or
//! simulation: the port does not add that post-condition (the `.vos`
//! serialization it would need exists, `crate::vos`, and is used by
//! `-dumpTrace tlc`). `-noGenerateSpecTEBin` is accepted and has no effect.
//! The generated spec only refers to the file in a commented-out module. See
//! "Known divergences" in docs/PORTING.md.

use crate::compile::Spec;
use crate::config::ModelConfig;
use crate::ec;
use crate::fp64::Fp64;
use crate::mp;
use crate::value::Value;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};

// ---------------------------------------------------------------------------
// Command line (TLC.handleParameters)
// ---------------------------------------------------------------------------

/// SpecTE related command-line parameters of `tlc2.TLC`.
#[derive(Clone, Debug)]
pub struct TeArgs {
    /// `!-noGenerateSpecTE` (default true).
    pub generate: bool,
    /// `!-noGenerateSpecTEBin`.
    pub generate_bin: bool,
    /// `-generateSpecTE`: generate even in `-tool` / `-continue` mode.
    pub force: bool,
    /// `-teSpecOutDir`: a directory, or a `.tla` file naming the TE spec.
    pub out: Option<PathBuf>,
    /// `-recover`: TLC starts from a checkpoint (`isRecovery()`), in which
    /// case no TE spec is generated.
    pub recover: bool,
}

impl Default for TeArgs {
    fn default() -> Self {
        TeArgs {
            generate: true,
            generate_bin: true,
            force: false,
            out: None,
            recover: false,
        }
    }
}

impl TeArgs {
    /// `TLC.handleParameters`: whether a TE spec is generated for an error
    /// trace of a run on `spec` (the main `.tla` file).
    pub fn enabled(&self, spec: &Path, tool: bool, cont: bool) -> bool {
        self.force || (self.generate && !tool && !cont && !is_te_spec_file(&main_file(spec)))
    }
}

/// `TLC.mainFile`: the spec argument without its `.tla` extension.
fn main_file(spec: &Path) -> String {
    let s = spec.to_string_lossy().to_string();
    match s.strip_suffix(".tla") {
        Some(x) => x.to_string(),
        None => s,
    }
}

/// `TraceExplorationSpec.isTESpecFile`: the file name matches
/// `^.*_TTrace.*(.tla)?$`.
pub fn is_te_spec_file(path: &str) -> bool {
    let name = Path::new(path)
        .file_name()
        .map(|f| f.to_string_lossy().to_string())
        .unwrap_or_default();
    name.contains(&format!("_{}", TRACE_EXPRESSION_MODULE_NAME))
}

// ---------------------------------------------------------------------------
// Constants (util.TLAConstants)
// ---------------------------------------------------------------------------

const TRACE_EXPRESSION_MODULE_NAME: &str = "TTrace";
const EXPLORATION_MODULE_NAME: &str = "TEExpression";
const SPEC_TE_TRACE_EXPRESSION: &str = "expression";
const SPEC_TE_TTRACE_EXPRESSION: &str = "_expression";
const SPEC_TETRACE_TRACE_DEF: &str = "trace";
const SPEC_TETRACE_TRACE: &str = "_trace";
const SPEC_TETRACE_NAME: &str = "TETrace";
const SPEC_TECONSTANTS_NAME: &str = "TEConstants";
const SPEC_TE_INIT: &str = "_init";
const SPEC_TE_NEXT: &str = "_next";
const SPEC_TETRACE_LASSO_START: &str = "_TTraceLassoStart";
const SPEC_TETRACE_LASSO_END: &str = "_TTraceLassoEnd";
const TE_VIEW: &str = "_view";
const TE_TRACE: &str = "_TETrace";

const INDENT: &str = "    ";
const CR: &str = "\n";
const SEP: &str = "----";
const EQ: &str = " = ";
const ARROW: &str = " <- ";
const RECORD_ARROW: &str = " |-> ";
const DEFINES: &str = " == ";
const DEFINES_CR: &str = " ==\n";
const COMMENT: &str = "\\* ";
const TLA_AND: &str = "/\\";
const TLA_OR: &str = "\\/";
const INDENTED_CONJUNCTIVE: &str = "    /\\ ";
const CLOSING_SEP: &str = "\n----\n";
const CHECK_DEADLOCK: &str = "CHECK_DEADLOCK";

// ---------------------------------------------------------------------------
// Error trace recording (ErrorTraceMessagePrinterRecorder, MCError, MCState)
// ---------------------------------------------------------------------------

/// `MCState`: the variable values are kept in declaration order (`None` if
/// the successor state is not completely specified by the next-state
/// relation); `MCState(TLCStateInfo)` orders them like the `HashMap` returned
/// by `TLCState.getVals()`, which is done when the spec is written.
#[derive(Clone)]
struct McState {
    vals: Arc<Vec<Option<Value>>>,
    number: usize,
    stuttering: bool,
    back_to_state: bool,
}

#[derive(Default)]
struct ErrorTrace {
    /// `Optional<MCError>`: `None` until the first state is recorded.
    states: Option<Vec<McState>>,
    finished: bool,
}

struct TeRun {
    /// `TraceExplorationSpec.outputPath`.
    out_dir: PathBuf,
    te_module: String,
    orig_module: String,
    fp_index: usize,
    spec: Option<(Arc<Spec>, ModelConfig)>,
    trace: ErrorTrace,
}

static ACTIVE: AtomicBool = AtomicBool::new(false);
static RUN: Mutex<Option<TeRun>> = Mutex::new(None);

fn run_lock() -> MutexGuard<'static, Option<TeRun>> {
    RUN.lock().unwrap_or_else(|e| e.into_inner())
}

/// Called at the start of `TLC.process` (after the parameters are known):
/// arms the error trace recorder if a TE spec is to be generated.
/// `start_secs` is TLC's start time in seconds since the epoch.
pub fn begin(args: &TeArgs, spec: &Path, tool: bool, cont: bool, fp_index: usize, start_secs: i64) {
    let mut g = run_lock();
    *g = None;
    ACTIVE.store(false, Ordering::SeqCst);
    if !args.enabled(spec, tool, cont) || args.recover {
        return;
    }
    let mf = main_file(spec);
    let orig_module = Path::new(&mf)
        .file_name()
        .map(|f| f.to_string_lossy().to_string())
        .unwrap_or_default();
    let (out_dir, te_module) = match &args.out {
        None => (
            parent_or_dot(Path::new(&mf)),
            derive_te_spec_module_name(&orig_module, start_secs),
        ),
        Some(out) if out.to_string_lossy().to_lowercase().ends_with(".tla") => {
            let name = out
                .file_name()
                .map(|f| f.to_string_lossy().to_string())
                .unwrap_or_default();
            // replaceFirst(".tla$", ""): the dot matches any character.
            let te = if name.len() >= 4 && name.ends_with("tla") {
                name[..name.len() - 4].to_string()
            } else {
                name
            };
            (parent_or_dot(out), te)
        }
        Some(out) => (
            out.clone(),
            derive_te_spec_module_name(&orig_module, start_secs),
        ),
    };
    *g = Some(TeRun {
        out_dir,
        te_module,
        orig_module,
        fp_index,
        spec: None,
        trace: ErrorTrace::default(),
    });
    ACTIVE.store(true, Ordering::SeqCst);
}

fn parent_or_dot(p: &Path) -> PathBuf {
    match p.parent() {
        Some(d) if !d.as_os_str().is_empty() => d.to_path_buf(),
        _ => PathBuf::from("."),
    }
}

/// `TraceExplorationSpec.deriveTESpecModuleName`.
pub fn derive_te_spec_module_name(orig: &str, start_secs: i64) -> String {
    format!("{}_{}_{}", orig, TRACE_EXPRESSION_MODULE_NAME, start_secs)
}

/// The checked spec and its configuration (`ITool` in
/// `TraceExplorationSpec.generate`).
pub fn set_spec(spec: &Arc<Spec>, cfg: &ModelConfig) {
    if !ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    if let Some(r) = run_lock().as_mut() {
        r.spec = Some((spec.clone(), cfg.clone()));
    }
}

/// `ErrorTraceMessagePrinterRecorder.record(TLC_STATE_PRINT2, stateInfo, ordinal)`
/// for a completely specified state.
pub fn record_state(ordinal: usize, vals: &[Value]) {
    if !ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    record_state_opt(ordinal, vals.iter().cloned().map(Some).collect());
}

/// Like [`record_state`] for a state some of whose variables have no value.
pub fn record_partial_state(ordinal: usize, vals: &[Option<Value>]) {
    if !ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    record_state_opt(ordinal, vals.to_vec());
}

fn record_state_opt(ordinal: usize, vals: Vec<Option<Value>>) {
    let mut g = run_lock();
    let Some(r) = g.as_mut() else { return };
    if r.trace.finished {
        return;
    }
    r.trace.states.get_or_insert_with(Vec::new).push(McState {
        vals: Arc::new(vals),
        number: ordinal,
        stuttering: false,
        back_to_state: false,
    });
}

/// `ErrorTraceMessagePrinterRecorder.record` for `TLC_STATE_PRINT3`
/// (stuttering) and `TLC_BACK_TO_STATE` (lasso); called for every recorded
/// message.
pub fn on_record(code: i32, params: &[String]) {
    if !ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    if code != ec::TLC_STATE_PRINT3 && code != ec::TLC_BACK_TO_STATE {
        return;
    }
    let mut g = run_lock();
    let Some(r) = g.as_mut() else { return };
    let t = &mut r.trace;
    if t.finished {
        return;
    }
    if code == ec::TLC_STATE_PRINT3 {
        t.finished = true;
        if let Some(states) = t.states.as_mut() {
            if let Some(last) = states.last().cloned() {
                states.push(McState {
                    stuttering: true,
                    back_to_state: false,
                    ..last
                });
            }
        }
    } else {
        let ord = match params.first().and_then(|s| s.parse::<i64>().ok()) {
            Some(o) if params.len() >= 2 => o,
            _ => return,
        };
        t.finished = true;
        if let Some(states) = t.states.as_mut() {
            if 0 < ord && (ord as usize) <= states.len() {
                let s = states[ord as usize - 1].clone();
                states.push(McState {
                    stuttering: false,
                    back_to_state: true,
                    ..s
                });
            }
        }
    }
}

/// `TraceExplorationSpec.generate`: called after `TLC_FINISHED`.
pub fn finish() {
    if !ACTIVE.swap(false, Ordering::SeqCst) {
        return;
    }
    let Some(run) = run_lock().take() else { return };
    let Some(states) = run.trace.states.as_ref() else {
        return;
    };
    if states.len() <= 1 {
        return;
    }
    let Some((spec, cfg)) = run.spec.as_ref() else {
        return;
    };
    let text = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        write_spec_te(&run, spec, cfg, states)
    })) {
        Ok(t) => t,
        Err(_) => {
            mp::print_message(
                ec::TLC_TE_SPEC_GENERATION_ERROR,
                &["failed to write the trace exploration spec".to_string()],
            );
            return;
        }
    };
    let _ = std::fs::create_dir_all(&run.out_dir);
    let path = run.out_dir.join(format!("{}.tla", run.te_module));
    match std::fs::write(&path, text.as_bytes()) {
        Ok(()) => mp::print_message(
            ec::TLC_TE_SPEC_GENERATION_COMPLETE,
            &[path.display().to_string()],
        ),
        Err(e) => mp::print_message(
            ec::TLC_TE_SPEC_GENERATION_ERROR,
            &[java_io_message(&path, &e)],
        ),
    }
}

/// `FileNotFoundException.getMessage()` of `new FileOutputStream(path)`.
fn java_io_message(path: &Path, e: &std::io::Error) -> String {
    let reason = match e.kind() {
        std::io::ErrorKind::NotFound => "No such file or directory".to_string(),
        std::io::ErrorKind::PermissionDenied => "Permission denied".to_string(),
        _ => {
            let s = e.to_string();
            match s.find(" (os error") {
                Some(i) => s[..i].to_string(),
                None => s,
            }
        }
    };
    format!("{} ({})", path.display(), reason)
}

// ---------------------------------------------------------------------------
// Java collection orders
// ---------------------------------------------------------------------------

/// `String.hashCode()`.
fn java_string_hash(s: &str) -> i32 {
    s.encode_utf16()
        .fold(0i32, |h, c| h.wrapping_mul(31).wrapping_add(c as i32))
}

/// Iteration order of a `java.util.HashMap`/`HashSet` into which keys with
/// the given `hashCode()`s were inserted in order (the caller removes
/// duplicate keys). Returns indices into `hashes`.
fn java_hash_order(hashes: &[i32]) -> Vec<usize> {
    let spread = |h: i32| h ^ ((h as u32) >> 16) as i32;
    let mut cap = 16usize;
    let mut table: Vec<Vec<(i32, usize)>> = vec![vec![]; cap];
    let resize = |table: &mut Vec<Vec<(i32, usize)>>, cap: &mut usize| {
        let ncap = *cap * 2;
        let mut nt: Vec<Vec<(i32, usize)>> = vec![vec![]; ncap];
        for bin in table.iter() {
            for &(h, i) in bin {
                nt[(h as u32 as usize) & (ncap - 1)].push((h, i));
            }
        }
        *table = nt;
        *cap = ncap;
    };
    for (n, &hc) in hashes.iter().enumerate() {
        let h = spread(hc);
        let idx = (h as u32 as usize) & (cap - 1);
        let existing = table[idx].len();
        table[idx].push((h, n));
        // putVal: treeifyBin (which resizes small tables) once a bin
        // reaches TREEIFY_THRESHOLD; then resize if size > threshold.
        if existing >= 8 && cap < 64 {
            resize(&mut table, &mut cap);
        }
        if n + 1 > cap * 3 / 4 {
            resize(&mut table, &mut cap);
        }
    }
    table.into_iter().flatten().map(|(_, i)| i).collect()
}

/// A `HashSet<String>` (insertion with `add`), iterated.
#[derive(Clone, Default)]
struct JavaStringSet {
    items: Vec<String>,
}

impl JavaStringSet {
    fn add(&mut self, s: &str) {
        if !self.items.iter().any(|x| x == s) {
            self.items.push(s.to_string());
        }
    }
    fn add_all(&mut self, other: &JavaStringSet) {
        for s in other.iter() {
            self.add(&s);
        }
    }
    fn iter(&self) -> Vec<String> {
        let hs: Vec<i32> = self.items.iter().map(|s| java_string_hash(s)).collect();
        java_hash_order(&hs)
            .into_iter()
            .map(|i| self.items[i].clone())
            .collect()
    }
}

/// Java's `String.split(regex)` for a line-break regex: trailing empty
/// strings are removed (an empty input yields `[""]`).
fn java_split_lines(s: &str, crlf: bool) -> Vec<String> {
    if s.is_empty() {
        return vec![String::new()];
    }
    let mut parts: Vec<String> = if crlf {
        let mut v = vec![];
        let mut cur = String::new();
        let mut it = s.chars().peekable();
        while let Some(c) = it.next() {
            if c == '\r' {
                if it.peek() == Some(&'\n') {
                    it.next();
                }
                v.push(std::mem::take(&mut cur));
            } else if c == '\n' {
                v.push(std::mem::take(&mut cur));
            } else {
                cur.push(c);
            }
        }
        v.push(cur);
        v
    } else {
        s.split('\n').map(str::to_string).collect()
    };
    while parts.last().is_some_and(|p| p.is_empty()) {
        parts.pop();
    }
    parts
}

/// `SpecTraceExpressionWriter.indentString`.
fn indent_string(s: &str, n: usize) -> String {
    let idnt = INDENT.repeat(n);
    format!(
        "{}{}",
        idnt,
        java_split_lines(s, false).join(&format!("{}{}", CR, idnt))
    )
}

/// `java.util.Date.toString()`: `EEE MMM dd HH:mm:ss zzz yyyy`.
fn java_date_now() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    let (offset, zone) = local_offset_and_zone(secs);
    let t = secs + offset;
    let days = t.div_euclid(86_400);
    let rem = t.rem_euclid(86_400);
    let (y, m, d) = civil_from_days(days);
    // 1970-01-01 was a Thursday.
    let wday = (days + 4).rem_euclid(7) as usize;
    const DAYS: [&str; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    format!(
        "{} {} {:02} {:02}:{:02}:{:02} {} {}",
        DAYS[wday],
        MONTHS[(m - 1) as usize],
        d,
        rem / 3600,
        (rem % 3600) / 60,
        rem % 60,
        zone,
        y
    )
}

// Howard Hinnant's days -> civil date algorithm.
fn civil_from_days(z: i64) -> (i64, u32, u32) {
    let z = z + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    (if m <= 2 { y + 1 } else { y }, m, d)
}

#[cfg(unix)]
fn local_offset_and_zone(epoch_secs: i64) -> (i64, String) {
    // `struct tm` has the same leading layout on glibc, musl and the BSDs
    // (including macOS): nine ints followed by `long tm_gmtoff` and
    // `const char *tm_zone`.
    #[repr(C)]
    struct Tm {
        tm_sec: i32,
        tm_min: i32,
        tm_hour: i32,
        tm_mday: i32,
        tm_mon: i32,
        tm_year: i32,
        tm_wday: i32,
        tm_yday: i32,
        tm_isdst: i32,
        tm_gmtoff: std::os::raw::c_long,
        tm_zone: *const std::os::raw::c_char,
    }
    extern "C" {
        fn tzset();
        fn localtime_r(t: *const i64, out: *mut Tm) -> *mut Tm;
    }
    let mut tm = Tm {
        tm_sec: 0,
        tm_min: 0,
        tm_hour: 0,
        tm_mday: 0,
        tm_mon: 0,
        tm_year: 0,
        tm_wday: 0,
        tm_yday: 0,
        tm_isdst: 0,
        tm_gmtoff: 0,
        tm_zone: std::ptr::null(),
    };
    let t: i64 = epoch_secs;
    // SAFETY: `t` and `tm` are valid for the duration of the call; time_t is
    // 64 bit on all supported unix targets; `tm_zone` points to a static
    // NUL-terminated string owned by libc.
    unsafe {
        tzset();
        if localtime_r(&t, &mut tm).is_null() {
            return (0, "UTC".into());
        }
        let zone = if tm.tm_zone.is_null() {
            "UTC".to_string()
        } else {
            std::ffi::CStr::from_ptr(tm.tm_zone)
                .to_string_lossy()
                .to_string()
        };
        (tm.tm_gmtoff as i64, zone)
    }
}

#[cfg(not(unix))]
fn local_offset_and_zone(_epoch_secs: i64) -> (i64, String) {
    (0, "UTC".into())
}

// ---------------------------------------------------------------------------
// MCState helpers
// ---------------------------------------------------------------------------

/// An `MCVariable`: name and `IValue.toString()` (`""` for no value).
struct McVar {
    name: String,
    value: String,
}

/// `MCState.getVariables()`: the variables in `HashMap` order.
fn mc_vars(state: &McState, names: &[String], order: &[usize]) -> Vec<McVar> {
    order
        .iter()
        .map(|&i| McVar {
            name: names[i].clone(),
            value: state
                .vals
                .get(i)
                .and_then(|v| v.as_ref())
                .map(|v| v.to_string())
                .unwrap_or_default(),
        })
        .collect()
}

/// `MCState.asSimpleRecord()` of a state with the given variables (name,
/// value as a string) in this order.
pub fn mc_state_as_simple_record(variables: &[(&str, &str)]) -> String {
    let vars: Vec<McVar> = variables
        .iter()
        .map(|(n, v)| McVar {
            name: n.to_string(),
            value: v.to_string(),
        })
        .collect();
    as_simple_record(&vars)
}

/// `MCState.asSimpleRecord`.
fn as_simple_record(vars: &[McVar]) -> String {
    let mut b = String::from("[");
    for (i, v) in vars.iter().enumerate() {
        b.push_str(&v.name);
        b.push_str(RECORD_ARROW);
        b.push_str(&v.value);
        if i + 1 < vars.len() {
            b.push(',');
        }
    }
    b.push(']');
    b
}

/// `SpecTraceExpressionWriter.getStateConjunction`.
fn state_conjunction(state: &McState, vars: &[McVar], prefix: Option<&str>) -> Option<String> {
    if state.back_to_state || state.stuttering {
        return None;
    }
    let mut f = String::new();
    if let Some(p) = prefix {
        f.push_str(p);
        f.push_str(CR);
        f.push_str(TLA_AND);
        f.push_str(CR);
    }
    for (i, v) in vars.iter().enumerate() {
        f.push_str(&v.name);
        f.push_str(EQ);
        f.push('(');
        f.push_str(&v.value);
        f.push(')');
        if i + 1 != vars.len() {
            f.push_str(CR);
            f.push_str(TLA_AND);
            f.push_str(CR);
        }
    }
    Some(indent_string(&f, 2))
}

fn or_null(s: Option<String>) -> String {
    s.unwrap_or_else(|| "null".into())
}

// ---------------------------------------------------------------------------
// The writer (SpecTraceExpressionWriter / AbstractSpecWriter)
// ---------------------------------------------------------------------------

/// `SpecWriterUtilities.getModuleClosingTag(77, false)`.
fn closing_tag() -> String {
    format!("{}\n", "=".repeat(77))
}

/// `SpecWriterUtilities.getModuleNameChecked(name, false)`.
fn module_name_checked(file: &str) -> String {
    let name = Path::new(file)
        .file_name()
        .map(|f| f.to_string_lossy().to_string())
        .unwrap_or_else(|| file.to_string());
    match name.rfind('.') {
        Some(i) => name[..i].to_string(),
        None => name,
    }
}

#[derive(Default)]
struct Writer {
    tla: String,
    cfg: String,
}

impl Writer {
    /// `SpecTraceExpressionWriter.addPrimer(module, extended, extra)`: adds
    /// `extended` to `extra` (the caller's set!) and writes MODULE/EXTENDS.
    fn add_primer(&mut self, module: &str, extended: &str, extra: &mut JavaStringSet) {
        extra.add(extended);
        self.tla.push_str(&format!(
            "{} MODULE {} {}\n",
            SEP,
            module_name_checked(module),
            SEP
        ));
        let mods = extra.iter();
        if !mods.is_empty() {
            self.tla.push_str("EXTENDS ");
            self.tla.push_str(&mods.join(", "));
            self.tla.push_str("\n\n");
        }
    }

    fn add_footer(&mut self) {
        self.tla.push_str(&closing_tag());
    }

    fn add_constants(&mut self, raw: &[String]) {
        if raw.is_empty() {
            return;
        }
        self.cfg.push_str("CONSTANTS\n");
        for c in raw {
            self.cfg.push_str(c);
            self.cfg.push('\n');
        }
    }

    fn add_trace_expression_instance(&mut self, module: &str) {
        self.tla.push_str(&format!(
            "{} =={}{}LET {} == INSTANCE {}{}{}IN {}!{}",
            SPEC_TE_TTRACE_EXPRESSION,
            CR,
            INDENT,
            module,
            module,
            CR,
            INDENT,
            module,
            SPEC_TE_TRACE_EXPRESSION
        ));
        self.tla.push_str(CR);
        self.tla.push_str(SEP);
        self.tla.push_str(CR);
        self.tla.push_str(CR);
    }

    fn add_trace_function_instance(&mut self, module: &str) {
        self.tla.push_str(&format!(
            "{} =={}{}LET {} == INSTANCE {}{}{}IN {}!{}",
            SPEC_TETRACE_TRACE,
            CR,
            INDENT,
            module,
            module,
            CR,
            INDENT,
            module,
            SPEC_TETRACE_TRACE_DEF
        ));
        self.tla.push_str(CR);
        self.tla.push_str(SEP);
        self.tla.push_str(CR);
    }

    /// `addProperties(trace, specName)`.
    fn add_properties(&mut self, trace: &[McState], vars_of: &dyn Fn(&McState) -> Vec<McVar>) {
        let final_state = &trace[trace.len() - 1];
        if final_state.stuttering {
            // addStutteringProperty(trace[size-2])
            let s = &trace[trace.len() - 2];
            self.cfg.push_str("\nPROPERTY\n    _prop\n");
            self.tla.push_str("\n_prop ==\n");
            self.tla.push_str("    ~<>[](\n");
            self.tla
                .push_str(&or_null(state_conjunction(s, &vars_of(s), None)));
            self.tla.push_str("\n    )");
        } else if final_state.back_to_state {
            // addBackToStateProperty(trace[size-2], trace[final.number-1])
            let f = &trace[trace.len() - 2];
            let b = &trace[final_state.number - 1];
            self.cfg.push_str("\nPROPERTY\n    _prop\n");
            self.tla.push_str("\n_prop ==\n");
            let mut l = String::from("~(([]<>(\n");
            l.push_str(&or_null(state_conjunction(f, &vars_of(f), None)));
            l.push_str("\n))/\\([]<>(\n");
            l.push_str(&or_null(state_conjunction(b, &vars_of(b), None)));
            l.push_str("\n)))");
            self.tla.push_str(&indent_string(&l, 1));
        } else {
            // addInvariant(finalState)
            self.cfg.push_str("\nINVARIANT\n    _inv\n");
            self.tla.push_str("\n_inv ==\n");
            self.tla.push_str("    ~(\n");
            self.tla.push_str(&or_null(state_conjunction(
                final_state,
                &vars_of(final_state),
                Some("TLCGet(\"level\") = Len(_TETrace)"),
            )));
            self.tla.push_str(CR);
            self.tla.push_str("    )");
        }
        self.tla.push_str(CLOSING_SEP);
        self.tla.push_str(CR);
        self.cfg.push_str(&format!(
            "\n{}\n    {}{} off because of PROPERTY or INVARIANT above.\n    FALSE",
            CHECK_DEADLOCK, COMMENT, CHECK_DEADLOCK
        ));
    }

    /// `addInitNextTraceFunction`.
    fn add_init_next_trace_function(
        &mut self,
        trace: &[McState],
        te_module: &str,
        vars: &[String],
    ) {
        self.cfg
            .push_str(&format!("\n\nINIT\n{}{}\n", INDENT, SPEC_TE_INIT));
        self.tla.push_str(SPEC_TE_INIT);
        self.tla.push_str(DEFINES_CR);
        for v in vars {
            self.tla.push_str(INDENTED_CONJUNCTIVE);
            self.tla
                .push_str(&format!("{}{}_TETrace[1].{}\n", v, EQ, v));
        }
        self.tla.push_str(SEP);
        self.tla.push_str("\n\n");

        let final_state = &trace[trace.len() - 1];
        self.cfg
            .push_str(&format!("\nNEXT\n{}{}\n", INDENT, SPEC_TE_NEXT));
        self.tla.push_str(SPEC_TE_NEXT);
        self.tla.push_str(DEFINES_CR);
        if trace.len() == 1 {
            self.tla.push_str(INDENT);
            self.tla.push_str(INDENTED_CONJUNCTIVE);
            self.tla.push_str("FALSE\n");
        } else {
            self.tla.push_str(INDENTED_CONJUNCTIVE);
            self.tla.push_str("\\E i,j \\in DOMAIN _TETrace:\n");
            self.tla.push_str(&format!(
                "{}{}{} {} j = i + 1\n",
                INDENT, INDENTED_CONJUNCTIVE, TLA_OR, TLA_AND
            ));
            self.tla.push_str(&format!(
                "{}{}  {}i = TLCGet(\"level\")\n",
                INDENT, INDENT, INDENTED_CONJUNCTIVE
            ));
            if final_state.back_to_state {
                self.tla.push_str(&format!(
                    "{}{}   {} {} i = {}\n",
                    INDENT, INDENT, TLA_OR, TLA_AND, SPEC_TETRACE_LASSO_END
                ));
                self.tla.push_str(&format!(
                    "{}{}  {}j = {}\n",
                    INDENT, INDENT, INDENTED_CONJUNCTIVE, SPEC_TETRACE_LASSO_START
                ));
            }
            for v in vars {
                self.tla.push_str(INDENT);
                self.tla.push_str(INDENTED_CONJUNCTIVE);
                self.tla
                    .push_str(&format!("{} {}_TETrace[i].{}\n", v, EQ, v));
                self.tla.push_str(INDENT);
                self.tla.push_str(INDENTED_CONJUNCTIVE);
                self.tla
                    .push_str(&format!("{}'{}_TETrace[j].{}\n", v, EQ, v));
            }
        }
        let json_comment = if std::env::var_os("TLC_TRACE_EXPLORER_JSON_UNCOMMENTED").is_some() {
            String::new()
        } else {
            format!("{}{}", INDENT, COMMENT)
        };
        self.tla.push_str(CR);
        self.tla.push_str(COMMENT);
        self.tla
            .push_str("Uncomment the ASSUME below to write the states of the error trace\n");
        self.tla.push_str(COMMENT);
        self.tla
            .push_str("to the given file in Json format. Note that you can pass any tuple\n");
        self.tla.push_str(COMMENT);
        self.tla
            .push_str("to `JsonSerialize`. For example, a sub-sequence of _TETrace.\n");
        self.tla.push_str(&json_comment);
        self.tla.push_str("ASSUME\n");
        self.tla.push_str(&json_comment);
        self.tla.push_str(INDENT);
        self.tla.push_str("LET J == INSTANCE Json\n");
        self.tla.push_str(&json_comment);
        self.tla.push_str(INDENT);
        self.tla.push_str(INDENT);
        self.tla.push_str(&format!(
            "IN J!JsonSerialize(\"{}.json\", _TETrace)\n",
            te_module
        ));
        self.tla.push_str(CR);
    }

    /// `addView(vars)`.
    fn add_view(&mut self, vars: &str) {
        self.cfg
            .push_str(&format!("\nVIEW\n{}{}\n", INDENT, TE_VIEW));
        self.tla.push_str(CR);
        self.tla.push_str(TE_VIEW);
        self.tla.push_str(DEFINES_CR);
        self.tla.push_str(INDENT);
        self.tla.push_str(&format!(
            "<<{}, IF TLCGet(\"level\") = {} + 1 THEN {} ELSE TLCGet(\"level\")>>",
            vars, SPEC_TETRACE_LASSO_END, SPEC_TETRACE_LASSO_START
        ));
        self.tla.push_str(CR);
    }

    /// `addTraceExpressionStub`.
    fn add_trace_expression_stub(&mut self, module: &str, te_name: &str, vars: &[String]) {
        self.tla.push_str(&format!("{}{}{}", te_name, DEFINES, CR));
        self.tla.push_str(&format!("{}[{}", INDENT, CR));
        let mut l = String::new();
        let c = COMMENT;
        l.push_str(&format!(
            "{}To hide variables of the `{}` spec from the error trace,\n",
            c, module
        ));
        l.push_str(&format!(
            "{}remove the variables below.  The trace will be written in the order\n",
            c
        ));
        l.push_str(&format!("{}of the fields of this record.\n", c));
        l.push_str(
            &vars
                .iter()
                .map(|v| format!("{}{}{}", v, RECORD_ARROW, v))
                .collect::<Vec<_>>()
                .join("\n,"),
        );
        l.push_str("\n\n");
        l.push_str(&format!(
            "{}Put additional constant-, state-, and action-level expressions here:\n",
            c
        ));
        l.push_str(&format!("{},_stateNumber |-> _TEPosition\n", c));
        if let Some(v) = vars.first() {
            let ci = format!("{}{}", COMMENT, INDENT);
            let cii = format!("{}{}{}", COMMENT, INDENT, INDENT);
            let ciii = format!("{}{}{}{}", COMMENT, INDENT, INDENT, INDENT);
            l.push_str(&format!("{},_{}Unchanged |-> {} = {}'\n\n", c, v, v, v));
            l.push_str(&format!(
                "{}Format the `{}` variable as Json value.\n",
                c, v
            ));
            l.push_str(&format!("{},_{}Json |->\n", c, v));
            l.push_str(&format!("{}LET J == INSTANCE Json\n", ci));
            l.push_str(&format!("{}IN J!ToJson({})\n\n", ci, v));
            l.push_str(&format!(
                "{}Lastly, you may build expressions over arbitrary sets of states by\n",
                c
            ));
            l.push_str(&format!(
                "{}leveraging the _TETrace operator.  For example, this is how to\n",
                c
            ));
            l.push_str(&format!(
                "{}count the number of times a spec variable changed up to the current\n",
                c
            ));
            l.push_str(&format!("{}state in the trace.\n", c));
            l.push_str(&format!("{},_{}ModCount |->\n", c, v));
            l.push_str(&format!("{}LET F[s \\in DOMAIN _TETrace] ==\n", ci));
            l.push_str(&format!("{}IF s = 1 THEN 0\n", cii));
            l.push_str(&format!(
                "{}ELSE IF _TETrace[s].{} # _TETrace[s-1].{}\n",
                cii, v, v
            ));
            l.push_str(&format!("{}THEN 1 + F[s-1] ELSE F[s-1]\n", ciii));
            l.push_str(&format!("{}IN F[_TEPosition - 1]\n", ci));
        }
        self.tla.push_str(&indent_string(&l, 2));
        self.tla.push_str(&format!("{}{}]{}{}", CR, INDENT, CR, CR));
    }

    /// `addTraceFunction(trace, id, configId)`.
    fn add_trace_function(
        &mut self,
        input: &[McState],
        id: &str,
        config_id: &str,
        vars_of: &dyn Fn(&McState) -> Vec<McVar>,
    ) {
        let trace: Vec<&McState> = input
            .iter()
            .filter(|s| !s.back_to_state && !s.stuttering)
            .collect();
        let right = if trace.is_empty() {
            "<<>>".to_string()
        } else {
            let mut d = String::new();
            d.push_str(INDENT);
            d.push_str("<<\n");
            for (j, s) in trace.iter().enumerate() {
                d.push_str(INDENT);
                d.push('(');
                d.push_str(&as_simple_record(&vars_of(s)));
                d.push(')');
                if j + 1 < trace.len() {
                    d.push_str(",\n");
                }
            }
            d.push_str(CR);
            d.push_str(INDENT);
            d.push_str(">>");
            d.push_str(CLOSING_SEP);
            d.push_str(CR);
            d
        };
        // addArrowAssignmentIdToBuffers(Assignment(_TETrace, [], right), id, configId)
        self.tla.push_str(id);
        self.tla.push_str(DEFINES);
        self.tla.push_str(CR);
        self.tla.push_str(&right);
        self.tla.push_str(CR);
        self.cfg.push_str("\nCONSTANT\n");
        self.cfg
            .push_str(&format!("{}{}{}{}\n", INDENT, TE_TRACE, ARROW, config_id));
    }

    fn add_alias_to_cfg(&mut self, alias: &str) {
        self.cfg
            .push_str(&format!("\nALIAS\n{}{}\n", INDENT, alias));
    }

    /// `wrapConfig`.
    fn wrap_config(&mut self, module: &str) {
        self.cfg = format!("\n{} CONFIG {} {}\n{}", SEP, module, SEP, self.cfg);
        self.cfg.push_str(&closing_tag());
    }

    /// `getComment()`.
    fn comment(&self) -> String {
        format!("\\*{}", self.tla.replace('\n', "\n\\*"))
    }
}

/// `TraceExplorationSpec.writeSpecTEStreams`: the TE spec (module and
/// embedded configuration).
fn write_spec_te(run: &TeRun, spec: &Spec, cfg: &ModelConfig, states: &[McState]) -> String {
    let te_module = run.te_module.as_str();
    let orig = run.orig_module.as_str();
    // TLCState.Empty.getVarsAsStrings()
    let variables: Vec<String> = spec.vars.iter().map(|v| v.as_str().to_string()).collect();
    // MCState(TLCStateInfo) iterates the HashMap of TLCState.getVals().
    let var_order = java_hash_order(
        &variables
            .iter()
            .map(|v| java_string_hash(v))
            .collect::<Vec<_>>(),
    );
    let vars_of = |s: &McState| mc_vars(s, &variables, &var_order);
    let is_lasso = states.last().is_some_and(|s| s.back_to_state);

    let mut writer = Writer::default();

    // Constants of the configuration (verbatim).
    let constants = cfg.get_constants_as_list();
    // ModelValue.setValues(): all model values (creation order); the
    // reified constants are the HashSet of all of them.
    let mvs: Vec<String> = cfg.model_values.clone();
    let fp64 = Fp64::new(run.fp_index);
    let mv_hashes: Vec<i32> = mvs
        .iter()
        .map(|m| {
            let fp = Value::model(m)
                .fingerprint(&fp64, fp64.new_fp())
                .unwrap_or(0);
            ((fp >> 32) as i32) ^ (fp as i32)
        })
        .collect();
    let reified: Vec<&String> = java_hash_order(&mv_hashes)
        .into_iter()
        .map(|i| &mvs[i])
        .collect();

    let mut indented_constants: Vec<String> = vec![];
    for kv in &constants {
        if kv.len() > 1 {
            indented_constants.push(indent_string(&format!("{} = {}", kv[0], kv[1]), 1));
        } else {
            indented_constants.push(indent_string(
                kv.first().map(|s| s.as_str()).unwrap_or(""),
                1,
            ));
        }
    }
    for mv in &reified {
        indented_constants.push(indent_string(&format!("{} = {}", mv, mv), 1));
    }
    if is_lasso {
        indented_constants.push(format!(
            "{} = {}",
            SPEC_TETRACE_LASSO_START,
            states[states.len() - 1].number
        ));
        indented_constants.push(format!("{} = {}", SPEC_TETRACE_LASSO_END, states.len() - 1));
    }
    writer.add_constants(&indented_constants);

    // Model values that are not definitions of the spec.
    let is_defn = |n: &str| {
        spec.consts.iter().any(|c| c == n)
            || spec.root_ops.contains_key(n)
            || spec.ops.iter().any(|o| o.name == n)
            || matches!(n, "TRUE" | "FALSE" | "BOOLEAN")
    };
    let mut mod_constants: Vec<String> = mvs.iter().filter(|m| !is_defn(m)).cloned().collect();
    if is_lasso {
        mod_constants.push(SPEC_TETRACE_LASSO_START.into());
        mod_constants.push(SPEC_TETRACE_LASSO_END.into());
    }
    let te_constant_spec_name = format!("{}_{}", orig, SPEC_TECONSTANTS_NAME);
    let mut te_constant_modules = JavaStringSet::default();
    te_constant_modules.add("TLC");
    let model_values_as_constants = if !mod_constants.is_empty() {
        te_constant_modules.add(&te_constant_spec_name);
        format!("CONSTANTS {}\n", mod_constants.join(", "))
    } else {
        String::new()
    };

    // SpecTE.
    let mut spec_te_extended = JavaStringSet::default();
    spec_te_extended.add("Toolbox");
    spec_te_extended.add("TLCExt");
    spec_te_extended.add("Naturals");
    spec_te_extended.add("Sequences");
    spec_te_extended.add_all(&te_constant_modules);

    writer.add_primer(te_module, orig, &mut spec_te_extended);
    writer.add_trace_expression_instance(&format!("{}_{}", orig, EXPLORATION_MODULE_NAME));
    let te_trace_name = format!("{}_{}", orig, SPEC_TETRACE_NAME);
    writer.add_trace_function_instance(&te_trace_name);
    writer.add_properties(states, &vars_of);
    writer.add_init_next_trace_function(states, te_module, &variables);
    // isLassoWithDuplicates(): the set of the records of all but the last
    // (back-to-state) state has fewer elements than the trace has states.
    if is_lasso {
        writer.add_view(&variables.join(", "));
    }
    writer.add_footer();

    // Definition of the trace expression in a new module.
    writer.tla.push_str(CR);
    let te_module_name = format!("{}_{}", orig, EXPLORATION_MODULE_NAME);
    let mut te = Writer::default();
    te.tla.push_str(CR);
    writer.tla.push_str(&format!(
        " Note that you can extract this module `{}`\n",
        te_module_name
    ));
    writer
        .tla
        .push_str("  to a dedicated file to reuse `expression` (the module in the \n");
    writer.tla.push_str(&format!(
        "  dedicated `{}.tla` file takes precedence \n",
        te_module_name
    ));
    writer
        .tla
        .push_str(&format!("  over the module `{}` below).", te_module_name));
    te.add_primer(&te_module_name, orig, &mut spec_te_extended);
    te.add_trace_expression_stub(orig, SPEC_TE_TRACE_EXPRESSION, &variables);
    te.add_footer();
    writer
        .tla
        .push_str(&format!("{}{}{}{}", CR, te.tla, CR, CR));

    // Commented module to deserialize the trace from the binary file.
    writer.tla.push_str(CR);
    writer
        .tla
        .push_str("Parsing and semantic processing can take forever if the trace below is long.\n");
    writer.tla.push_str(
        " In this case, it is advised to uncomment the module below to deserialize the\n",
    );
    writer
        .tla
        .push_str(" trace from a generated binary file.\n");
    let mut with_io_utils = JavaStringSet::default();
    with_io_utils.add("IOUtils");
    with_io_utils.add_all(&te_constant_modules);
    let mut w = Writer::default();
    w.tla.push_str(CR);
    w.add_primer(&te_trace_name, orig, &mut with_io_utils);
    w.tla.push_str(SPEC_TETRACE_TRACE_DEF);
    w.tla.push_str(DEFINES);
    w.tla
        .push_str(&format!("IODeserialize(\"{}.bin\", TRUE)\n\n", te_module));
    w.add_footer();
    writer
        .tla
        .push_str(&format!("{}{}{}{}", CR, w.comment(), CR, CR));

    // Definition of the trace in a new module.
    let mut te_trace_extended = JavaStringSet::default();
    te_trace_extended.add_all(&te_constant_modules);
    writer.add_primer(&te_trace_name, orig, &mut te_trace_extended);
    writer.add_trace_function(states, SPEC_TETRACE_TRACE_DEF, SPEC_TETRACE_TRACE, &vars_of);
    writer.add_alias_to_cfg(SPEC_TE_TTRACE_EXPRESSION);

    // TEConstants module, if needed.
    if !model_values_as_constants.is_empty() {
        writer.add_footer();
        writer.tla.push_str(CR);
        let mut ext = JavaStringSet::default();
        writer.add_primer(&te_constant_spec_name, orig, &mut ext);
        writer.tla.push_str(&model_values_as_constants);
        writer.tla.push_str(CR);
    }

    writer.wrap_config(te_module);

    // writeStreams(tla, tla): the module, then the configuration.
    let mut out = writer.tla;
    out.push_str(&closing_tag());
    out.push_str(&writer.cfg);
    out.push_str("\\* Generated on ");
    out.push_str(&java_date_now());
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hash_order_of_extends() {
        // EXTENDS of a SpecTE as written by Java.
        let mut s = JavaStringSet::default();
        for m in [
            "Toolbox",
            "TLCExt",
            "Naturals",
            "Sequences",
            "TLC",
            "Github461",
        ] {
            s.add(m);
        }
        assert_eq!(
            s.iter().join(", "),
            "Sequences, TLCExt, Github461, Toolbox, Naturals, TLC"
        );
        let mut s = JavaStringSet::default();
        for m in [
            "Toolbox",
            "TLCExt",
            "Naturals",
            "Sequences",
            "TLC",
            "Test3_TEConstants",
            "Test3",
        ] {
            s.add(m);
        }
        assert_eq!(
            s.iter().join(", "),
            "Sequences, TLCExt, Toolbox, Naturals, TLC, Test3_TEConstants, Test3"
        );
    }

    #[test]
    fn split_and_indent() {
        assert_eq!(indent_string("a\nb\n", 1), "    a\n    b");
        assert_eq!(indent_string("a\n\nb", 1), "    a\n    \n    b");
        assert_eq!(indent_string("", 2), "        ");
    }

    #[test]
    fn te_spec_file_names() {
        assert!(is_te_spec_file("Foo_TTrace_123"));
        assert!(is_te_spec_file("dir/Github461Test_TTrace"));
        assert!(!is_te_spec_file("dir_TTrace/Foo"));
        assert!(!is_te_spec_file("Foo"));
    }
}

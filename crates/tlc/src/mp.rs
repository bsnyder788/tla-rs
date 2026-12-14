//! Port of `tlc2/output/MP.java`: TLC's message printer.
//!
//! All user-visible TLC messages are produced from an error/message code (see
//! [`crate::ec`]) plus a list of string parameters. The message template for a
//! code contains `%1%`, `%2%`, ... placeholders that are substituted by the
//! parameters (see [`replace_string`]).
//!
//! Global switches that live in `TLCGlobals` / Java system properties in the
//! Java implementation (`-tool`, `-nowarning`, `-debug`,
//! `-Dtlc2.output.MP.noTimestamps`, ...) are exposed as setter functions here.
//!
//! Output that Java writes to `ToolIO.out` (i.e. `System.out`) goes through
//! [`println`] / [`print`], which write to stdout unless an in-memory capture
//! is active on the current thread (see [`begin_capture`] / [`end_capture`]).
//!
//! Messages are also broadcast to subscribed [`Recorder`]s, mirroring
//! `MP.setRecorder` / `tlc2.TestMPRecorder`.

#![allow(dead_code)]

use std::cell::RefCell;
use std::collections::HashSet;
use std::io::Write;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};

use crate::ec;

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

pub const ENDMSG: &str = "ENDMSG ";
pub const CR: &str = "\n";
pub const SPACE: &str = " ";
pub const COLON: &str = ":";
pub const DELIM: &str = "@!@!@";
pub const STARTMSG: &str = "STARTMSG ";

/// Severity - standard output
pub const NONE: i32 = 0;
/// Severity - error
pub const ERROR: i32 = 1;
/// Severity - bug
pub const TLCBUG: i32 = 2;
/// Severity - warning
pub const WARNING: i32 = 3;
/// Severity - state print
pub const STATE: i32 = 4;

/// This value is used for printing progress in simulation and depth first search
/// mode in the same format as in model checking mode to allow
/// for easier parsing. This value appears in the output string
/// whereever there is not an applicable value for simulation mode.
pub const NOT_APPLICABLE_VAL: &str = "-1";

const CONFIG_FILE_ERROR: &str = "TLC found an error in the configuration file at line %1%\n";

/// `TLAConstants.BACK_TO_STATE`
pub const BACK_TO_STATE: &str = "Back to state";
/// `TLAConstants.STUTTERING`
pub const STUTTERING: &str = " Stuttering";

/// ANSI colors (`MP.Colors`).
pub mod colors {
    pub const RESET: &str = "\x1b[0m";
    pub const BLACK: &str = "\x1b[0;30m";
    pub const RED: &str = "\x1b[0;31m";
    pub const GREEN: &str = "\x1b[0;32m";
    pub const YELLOW: &str = "\x1b[0;33m";
    pub const BLUE: &str = "\x1b[0;34m";
    pub const PURPLE: &str = "\x1b[0;35m";
    pub const CYAN: &str = "\x1b[0;36m";
    pub const WHITE: &str = "\x1b[0;37m";
    pub const BLACK_BOLD: &str = "\x1b[1;30m";
    pub const RED_BOLD: &str = "\x1b[1;31m";
    pub const GREEN_BOLD: &str = "\x1b[1;32m";
    pub const YELLOW_BOLD: &str = "\x1b[1;33m";
    pub const BLUE_BOLD: &str = "\x1b[1;34m";
    pub const PURPLE_BOLD: &str = "\x1b[1;35m";
    pub const CYAN_BOLD: &str = "\x1b[1;36m";
    pub const WHITE_BOLD: &str = "\x1b[1;37m";
}

// ---------------------------------------------------------------------------
// Global switches (TLCGlobals / system properties)
// ---------------------------------------------------------------------------

static TOOL: AtomicBool = AtomicBool::new(false);
static WARN: AtomicBool = AtomicBool::new(true);
static DEBUG: AtomicBool = AtomicBool::new(false);
static NO_TIMESTAMPS: AtomicBool = AtomicBool::new(false);
static DO_DEBUG: AtomicBool = AtomicBool::new(false);
static WARNING2ERROR: AtomicBool = AtomicBool::new(false);

/// `TLCGlobals.tool` (the `-tool` command line flag).
pub fn set_tool(on: bool) {
    TOOL.store(on, Ordering::SeqCst)
}
pub fn is_tool() -> bool {
    TOOL.load(Ordering::SeqCst)
}
/// `TLCGlobals.warn` (default `true`; `-nowarning` sets it to `false`).
pub fn set_warn(on: bool) {
    WARN.store(on, Ordering::SeqCst)
}
pub fn is_warn() -> bool {
    WARN.load(Ordering::Relaxed)
}
/// `TLCGlobals.debug` (the `-debug` flag).
pub fn set_debug(on: bool) {
    DEBUG.store(on, Ordering::SeqCst)
}
pub fn is_debug() -> bool {
    DEBUG.load(Ordering::SeqCst)
}
/// `-Dtlc2.output.MP.noTimestamps=true`: [`now`] returns `"NOW"`.
pub fn set_no_timestamps(on: bool) {
    NO_TIMESTAMPS.store(on, Ordering::SeqCst)
}
/// `MP.DO_DEBUG` (`-Dtlc2.output.MP.noDebug=true`, sic): adds the
/// fingerprint line to `TLC_STATE_PRINT2` and stack traces to `EC.GENERAL`.
pub fn set_do_debug(on: bool) {
    DO_DEBUG.store(on, Ordering::SeqCst)
}
/// `-Dtlc2.output.MP.warning2error=true`.
pub fn set_warning2error(on: bool) {
    WARNING2ERROR.store(on, Ordering::SeqCst)
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

static TLC_SUPPRESSED: Mutex<Option<HashSet<i32>>> = Mutex::new(None);
static TLC_MESSAGES_AS_ERRORS: Mutex<Option<HashSet<i32>>> = Mutex::new(None);

pub fn is_suppressed(message_code: i32) -> bool {
    lock(&TLC_SUPPRESSED)
        .as_ref()
        .is_some_and(|s| s.contains(&message_code))
}

/// Adds all codes to the suppressed set. TLC messages whose code is
/// suppressed are never printed to the console, though they are still
/// recorded by the recorders.
pub fn add_tlc_suppressed(codes: &[i32]) {
    lock(&TLC_SUPPRESSED)
        .get_or_insert_with(HashSet::new)
        .extend(codes.iter().copied());
}

pub fn get_tlc_suppressed_codes() -> HashSet<i32> {
    lock(&TLC_SUPPRESSED).clone().unwrap_or_default()
}

/// Adds all codes to the messages-as-errors set. When [`print_warning`] is
/// called for a code in this set it causes TLC to abort with the associated
/// error code.
pub fn add_tlc_messages_as_errors(codes: &[i32]) {
    lock(&TLC_MESSAGES_AS_ERRORS)
        .get_or_insert_with(HashSet::new)
        .extend(codes.iter().copied());
}

pub fn is_tlc_message_as_error(message_code: i32) -> bool {
    lock(&TLC_MESSAGES_AS_ERRORS)
        .as_ref()
        .is_some_and(|s| s.contains(&message_code))
}

pub fn get_tlc_messages_as_error_codes() -> HashSet<i32> {
    lock(&TLC_MESSAGES_AS_ERRORS).clone().unwrap_or_default()
}

/// Clears all per-code message controls (`MP.resetMessageControl`).
pub fn reset_message_control() {
    *lock(&TLC_SUPPRESSED) = None;
    *lock(&TLC_MESSAGES_AS_ERRORS) = None;
}

/// `MP.instance.warningHistory`: warnings already printed.
static WARNING_HISTORY: Mutex<Option<HashSet<String>>> = Mutex::new(None);

fn warning_history_is_empty() -> bool {
    lock(&WARNING_HISTORY).as_ref().is_none_or(|s| s.is_empty())
}

/// Clears the warning history (a fresh `MP` instance in Java). Intended for
/// tests and for running several model checks in one process.
pub fn reset_warning_history() {
    *lock(&WARNING_HISTORY) = None;
}

// ---------------------------------------------------------------------------
// Timestamps
// ---------------------------------------------------------------------------

static FIXED_NOW: Mutex<Option<String>> = Mutex::new(None);
thread_local! {
    static FIXED_NOW_TL: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// Overrides the value returned by [`now`] process-wide (for deterministic
/// output in tests). `None` restores the real clock.
pub fn set_fixed_now(value: Option<&str>) {
    *lock(&FIXED_NOW) = value.map(str::to_string);
}

/// Overrides the value returned by [`now`] on the current thread only. Takes
/// precedence over [`set_fixed_now`].
pub fn set_thread_fixed_now(value: Option<&str>) {
    FIXED_NOW_TL.with(|f| *f.borrow_mut() = value.map(str::to_string));
}

/// Current local time formatted as `yyyy-MM-dd HH:mm:ss` (`MP.now()`), or
/// `"NOW"` when timestamps are disabled.
pub fn now() -> String {
    if let Some(s) = FIXED_NOW_TL.with(|f| f.borrow().clone()) {
        return s;
    }
    if let Some(s) = lock(&FIXED_NOW).clone() {
        return s;
    }
    if NO_TIMESTAMPS.load(Ordering::SeqCst) {
        // Return NOW if requested by setting -Dtlc2.output.MP.noTimestamps=true on the
        // command-line. Can be useful if one wants to compare TLC's output from
        // multiple executions.
        return "NOW".to_string();
    }
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    format_local_timestamp(secs)
}

/// Formats seconds since the epoch as local time `yyyy-MM-dd HH:mm:ss`.
pub fn format_local_timestamp(epoch_secs: i64) -> String {
    let offset = local_utc_offset_secs(epoch_secs);
    format_utc_timestamp(epoch_secs + offset)
}

/// Formats seconds since the epoch (already shifted to the desired zone) as
/// `yyyy-MM-dd HH:mm:ss`.
pub fn format_utc_timestamp(secs: i64) -> String {
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    let (y, m, d) = civil_from_days(days);
    format!(
        "{:04}-{:02}-{:02} {:02}:{:02}:{:02}",
        y,
        m,
        d,
        rem / 3600,
        (rem % 3600) / 60,
        rem % 60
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
fn local_utc_offset_secs(epoch_secs: i64) -> i64 {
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
    // 64 bit on all supported unix targets.
    unsafe {
        tzset();
        if localtime_r(&t, &mut tm).is_null() {
            return 0;
        }
    }
    tm.tm_gmtoff as i64
}

#[cfg(not(unix))]
fn local_utc_offset_secs(_epoch_secs: i64) -> i64 {
    0
}

/// The local time zone's abbreviation (e.g. `PST`) at `epoch_secs`.
#[cfg(unix)]
fn local_zone_name(epoch_secs: i64) -> String {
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
    // SAFETY: see local_utc_offset_secs; tm_zone points to static storage.
    unsafe {
        tzset();
        if localtime_r(&t, &mut tm).is_null() || tm.tm_zone.is_null() {
            return "GMT".into();
        }
        std::ffi::CStr::from_ptr(tm.tm_zone)
            .to_string_lossy()
            .into_owned()
    }
}

#[cfg(not(unix))]
fn local_zone_name(_epoch_secs: i64) -> String {
    "GMT".into()
}

/// The header line of `java.util.logging.SimpleFormatter` (local time,
/// e.g. `Dec 11, 2026 6:25:26 PM`).
pub fn jul_timestamp() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    let local = secs + local_utc_offset_secs(secs);
    let days = local.div_euclid(86_400);
    let rem = local.rem_euclid(86_400);
    let (y, m, d) = civil_from_days(days);
    const MON: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let h = rem / 3600;
    let h12 = if h % 12 == 0 { 12 } else { h % 12 };
    format!(
        "{} {:02}, {} {}:{:02}:{:02} {}",
        MON[(m - 1) as usize],
        d,
        y,
        h12,
        (rem % 3600) / 60,
        rem % 60,
        if h < 12 { "AM" } else { "PM" }
    )
}

/// `new java.util.Date().toString()`: `EEE MMM dd HH:mm:ss zzz yyyy`.
pub fn java_date() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    let local = secs + local_utc_offset_secs(secs);
    let days = local.div_euclid(86_400);
    let rem = local.rem_euclid(86_400);
    let (y, m, d) = civil_from_days(days);
    const DOW: [&str; 7] = ["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"];
    const MON: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    format!(
        "{} {} {:02} {:02}:{:02}:{:02} {} {}",
        DOW[days.rem_euclid(7) as usize],
        MON[(m - 1) as usize],
        d,
        rem / 3600,
        (rem % 3600) / 60,
        rem % 60,
        local_zone_name(secs),
        y
    )
}

/// `MP.format(long)`: `new DecimalFormat("###,###.###").format(l)`.
pub fn format(l: i64) -> String {
    let digits = l.unsigned_abs().to_string();
    let mut out = String::with_capacity(digits.len() + digits.len() / 3 + 1);
    if l < 0 {
        out.push('-');
    }
    let n = digits.len();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (n - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

// ---------------------------------------------------------------------------
// Output (ToolIO.out)
// ---------------------------------------------------------------------------

thread_local! {
    /// The capture buffer of the current thread; TLC worker threads share
    /// the buffer of the thread that started them (see [`ThreadCtx`]).
    static CAPTURE: RefCell<Option<Arc<Mutex<String>>>> = const { RefCell::new(None) };
}

/// Starts capturing everything written through [`print`]/[`println`] on the
/// current thread into memory instead of stdout.
pub fn begin_capture() {
    CAPTURE.with(|c| *c.borrow_mut() = Some(Arc::new(Mutex::new(String::new()))));
}

/// Stops capturing on the current thread and returns the captured text.
pub fn end_capture() -> String {
    CAPTURE
        .with(|c| c.borrow_mut().take())
        .map(|b| std::mem::take(&mut *lock(&b)))
        .unwrap_or_default()
}

/// Returns (and clears) what has been captured so far without stopping the
/// capture.
pub fn take_captured() -> String {
    CAPTURE
        .with(|c| c.borrow().as_ref().map(|b| std::mem::take(&mut *lock(b))))
        .unwrap_or_default()
}

/// Append `s` (and a newline) to the capture buffer; false if not capturing.
fn capture(s: &str, newline: bool) -> bool {
    CAPTURE.with(|c| match c.borrow().as_ref() {
        Some(buf) => {
            let mut buf = lock(buf);
            buf.push_str(s);
            if newline {
                buf.push('\n');
            }
            true
        }
        None => false,
    })
}

/// `ToolIO.out.print(s)`
pub fn print(s: &str) {
    crate::debug::output(s);
    if !capture(s, false) {
        let stdout = std::io::stdout();
        let mut lock = stdout.lock();
        let _ = lock.write_all(s.as_bytes());
        let _ = lock.flush();
    }
}

/// `ToolIO.out.println(s)`
pub fn println(s: &str) {
    if crate::debug::configured() {
        crate::debug::output(&format!("{}\n", s));
    }
    if !capture(s, true) {
        let stdout = std::io::stdout();
        let mut lock = stdout.lock();
        let _ = lock.write_all(s.as_bytes());
        let _ = lock.write_all(b"\n");
        let _ = lock.flush();
    }
}

/// The run-wide output state of a thread that is kept in thread-locals
/// (capture buffer, thread recorders, fixed timestamp, printing switches).
/// TLC worker threads install their parent's context, so that their
/// messages reach the same output and recorders as in Java (where `MP` and
/// `ToolIO` are process-wide).
#[derive(Clone)]
pub struct ThreadCtx {
    capture: Option<Arc<Mutex<String>>>,
    recorders: Vec<Arc<Recorder>>,
    fixed_now: Option<String>,
    printing: crate::value::ThreadPrinting,
}

impl ThreadCtx {
    /// The context of the current thread.
    pub fn current() -> ThreadCtx {
        ThreadCtx {
            capture: CAPTURE.with(|c| c.borrow().clone()),
            recorders: THREAD_RECORDERS.with(|v| v.borrow().clone()),
            fixed_now: FIXED_NOW_TL.with(|f| f.borrow().clone()),
            printing: crate::value::ThreadPrinting::current(),
        }
    }

    /// Install this context on the current thread.
    pub fn install(&self) {
        CAPTURE.with(|c| *c.borrow_mut() = self.capture.clone());
        THREAD_RECORDERS.with(|v| *v.borrow_mut() = self.recorders.clone());
        FIXED_NOW_TL.with(|f| *f.borrow_mut() = self.fixed_now.clone());
        self.printing.install();
    }
}

/// `MP.flush()`
pub fn flush() {
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
}

// ---------------------------------------------------------------------------
// Recorder (IMessagePrinterRecorder / TestMPRecorder)
// ---------------------------------------------------------------------------

/// Mirrors `tlc2.TestMPRecorder`: stores every recorded `(code, params)` in
/// order.
#[derive(Debug, Default)]
pub struct Recorder {
    records: Mutex<Vec<(i32, Vec<String>)>>,
}

impl Recorder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn new_arc() -> Arc<Self> {
        Arc::new(Self::default())
    }

    pub fn record(&self, code: i32, params: &[String]) {
        lock(&self.records).push((code, params.to_vec()));
    }

    /// `TestMPRecorder.recorded(int)`
    pub fn recorded(&self, code: i32) -> bool {
        lock(&self.records).iter().any(|(c, _)| *c == code)
    }

    /// `TestMPRecorder.getRecords(int)`: parameters of each record with the
    /// given code, in recording order (empty if never recorded).
    pub fn get_records(&self, code: i32) -> Vec<Vec<String>> {
        lock(&self.records)
            .iter()
            .filter(|(c, _)| *c == code)
            .map(|(_, p)| p.clone())
            .collect()
    }

    /// Alias of [`Recorder::get_records`] (`getRecordAsStringArray`).
    pub fn get_record_as_string_array(&self, code: i32) -> Vec<Vec<String>> {
        self.get_records(code)
    }

    /// `TestMPRecorder.getRecordAsInt(int)`: first parameter of the first
    /// record parsed as an integer.
    pub fn get_record_as_int(&self, code: i32) -> Option<i64> {
        self.first(code)
            .and_then(|p| p.first().and_then(|s| s.parse().ok()))
    }

    /// All records in order.
    pub fn all(&self) -> Vec<(i32, Vec<String>)> {
        lock(&self.records).clone()
    }

    pub fn clear(&self) {
        lock(&self.records).clear();
    }

    fn first(&self, code: i32) -> Option<Vec<String>> {
        lock(&self.records)
            .iter()
            .find(|(c, _)| *c == code)
            .map(|(_, p)| p.clone())
    }

    /// `TestMPRecorder.recordedWithStringValue`: the first record for `code`
    /// has `s` as its first parameter.
    pub fn recorded_with_string_value(&self, code: i32, s: &str) -> bool {
        self.recorded_with_string_value_at(code, s, 0)
    }

    /// `TestMPRecorder.recordedWithStringValueAt`: only the *first* record of
    /// `code` is inspected (best effort, as in Java).
    pub fn recorded_with_string_value_at(&self, code: i32, s: &str, idx: usize) -> bool {
        match self.first(code) {
            Some(p) => p.get(idx).is_some_and(|v| v == s),
            None => false,
        }
    }

    /// `TestMPRecorder.recordedWithStringValues`
    pub fn recorded_with_string_values(&self, code: i32, strings: &[&str]) -> bool {
        strings
            .iter()
            .enumerate()
            .all(|(i, s)| self.recorded_with_string_value_at(code, s, i))
    }

    /// `TestMPRecorder.recordedWithSubStringValue`: any parameter of the
    /// first record of `code` contains `substring`.
    pub fn recorded_with_sub_string_value(&self, code: i32, substring: &str) -> bool {
        match self.first(code) {
            Some(p) => p.iter().any(|v| v.contains(substring)),
            None => false,
        }
    }
}

static RECORDERS: Mutex<Vec<Arc<Recorder>>> = Mutex::new(Vec::new());
thread_local! {
    static THREAD_RECORDERS: RefCell<Vec<Arc<Recorder>>> = const { RefCell::new(Vec::new()) };
}

/// `MP.setRecorder`: subscribes a recorder process-wide (idempotent).
pub fn set_recorder(r: Arc<Recorder>) {
    let mut v = lock(&RECORDERS);
    if !v.iter().any(|x| Arc::ptr_eq(x, &r)) {
        v.push(r);
    }
}

/// `MP.unsubscribeRecorder`
pub fn unsubscribe_recorder(r: &Arc<Recorder>) {
    lock(&RECORDERS).retain(|x| !Arc::ptr_eq(x, r));
}

/// Subscribes a recorder that only receives messages recorded on the current
/// thread (useful for parallel unit tests).
pub fn set_thread_recorder(r: Arc<Recorder>) {
    THREAD_RECORDERS.with(|v| {
        let mut v = v.borrow_mut();
        if !v.iter().any(|x| Arc::ptr_eq(x, &r)) {
            v.push(r);
        }
    });
}

pub fn unsubscribe_thread_recorder(r: &Arc<Recorder>) {
    THREAD_RECORDERS.with(|v| v.borrow_mut().retain(|x| !Arc::ptr_eq(x, r)));
}

/// Broadcasts `(code, params)` to all subscribed recorders
/// (`BroadcastMessagePrinterRecorder.record`).
pub fn record(code: i32, params: &[String]) {
    crate::spec_te::on_record(code, params);
    let global: Vec<Arc<Recorder>> = lock(&RECORDERS).clone();
    for r in &global {
        r.record(code, params);
    }
    THREAD_RECORDERS.with(|v| {
        for r in v.borrow().iter() {
            r.record(code, params);
        }
    });
}

// ---------------------------------------------------------------------------
// Message formatting
// ---------------------------------------------------------------------------

/// `MP.getMessage(int messageClass, int messageCode, String[] parameters)`:
/// returns the formatted message (does not record).
pub fn get_message(message_class: i32, message_code: i32, params: &[String]) -> String {
    get_message_tool(message_class, message_code, params, true)
}

/// `MP.getMessage(int, int, String[], boolean tool)`.
pub fn get_message_tool(
    message_class: i32,
    message_code: i32,
    params: &[String],
    tool: bool,
) -> String {
    let tlc_tool = is_tool();
    let mut b = String::new();

    if tlc_tool && tool {
        // for the tool we always print the message class
        // and message code
        b.push_str(DELIM);
        b.push_str(STARTMSG);
        b.push_str(&message_code.to_string());
        b.push_str(COLON);
        b.push_str(&message_class.to_string());
        b.push_str(SPACE);
        b.push_str(DELIM);
        b.push_str(CR);
    } else {
        // depending on message class add different prefix
        match message_class {
            ERROR => b.push_str("Error: "),
            TLCBUG => b.push_str("TLC Bug: "),
            STATE => b.push_str("State "),
            WARNING => b.push_str("Warning: "),
            _ => {}
        }
    }

    b.push_str(&get_message0(message_class, message_code, params));

    if tlc_tool && tool {
        // for the tool we always print the message code
        b.push_str(CR);
        b.push_str(DELIM);
        b.push_str(ENDMSG);
        b.push_str(&message_code.to_string());
        b.push_str(SPACE);
        b.push_str(DELIM);
    } else {
        // post processing
        match message_class {
            WARNING => {
                if warning_history_is_empty() {
                    b.push_str("\n(Use the -nowarning option to disable this warning.)");
                }
            }
            ERROR if tlc_tool => {
                b.push_str("\n--End Error.");
            }
            _ => {}
        }
    }
    b
}

/// Returns the raw message body for a code (`MP.getMessage0`), with
/// placeholders already substituted.
pub fn get_message0(message_class: i32, message_code: i32, parameters: &[String]) -> String {
    let tool = is_tool();
    let n = parameters.len();
    let p = |i: usize| parameters.get(i).map(String::as_str).unwrap_or("");
    let mut b = String::new();
    // fill with different message depending on the error code
    match message_code {
        ec::UNIT_TEST => b.push_str("[%1%][%2%]"),
        ec::SYSTEM_STACK_OVERFLOW => b.push_str(
            "This was a Java StackOverflowError. It was probably the result\n\
of an incorrect recursive function definition that caused TLC to enter\n\
an infinite loop when trying to compute the function or its application\n\
to an element in its putative domain.",
        ),
        ec::SYSTEM_OUT_OF_MEMORY => b.push_str(
            "Java ran out of memory.  Running Java with a larger memory allocation\n\
pool (heap) may fix this.  But it won't help if some state has an enormous\n\
number of successor states, or if TLC must compute the value of a huge set.",
        ),
        ec::SYSTEM_OUT_OF_MEMORY_LIVENESS => b.push_str(
            "Java ran out of memory during liveness checking.  Running Java with a larger memory\n\
allocation pool (heap) may fix this.  But it won't help if paths in the liveness graph\n\
have an enormous number of states.",
        ),
        ec::SYSTEM_OUT_OF_MEMORY_TOO_MANY_INIT => {
            b.push_str("Out Of Memory. There are probably too many initial states.")
        }
        ec::SYSTEM_ERROR_READING_POOL => {
            if n == 2 {
                b.push_str("when reading pool file %2% (StatePoolReader.run):\n%1%");
            } else {
                b.push_str("when reading the disk (StatePoolReader.run):\n%1%");
            }
        }
        ec::SYSTEM_CHECKPOINT_RECOVERY_CORRUPT => b.push_str(
            "TLC encountered the following error while restarting from a \
checkpoint;\n the checkpoint file is probably corrupted.\n%1%",
        ),
        ec::SYSTEM_ERROR_READING_STATES => {
            b.push_str("TLC encountered the following error reading the %1% of unexplored states:\n%2%")
        }
        ec::SYSTEM_ERROR_WRITING_STATES => {
            b.push_str("TLC encountered the following error writing the %1% of unexplored states:\n%2%")
        }
        ec::SYSTEM_ERROR_WRITING_POOL => b.push_str("when writing the disk (StatePoolWriter.run):\n%1%"),
        ec::SYSTEM_ERROR_CLEANING_POOL => {
            if message_class == ERROR {
                b.push_str("Exception cleaning up an obsolete disk file.\n%1%");
            } else if message_class == WARNING {
                b.push_str(
                    "Failed to clean up an obsolete disk file. Please manually delete %1% if free disk space is low.",
                );
            }
        }
        ec::SYSTEM_DISKGRAPH_ACCESS => b.push_str("DiskGraph.toString()"),
        ec::SYSTEM_FILE_NULL => b.push_str("File must be not null"),
        ec::SYSTEM_INTERRUPTED => b.push_str("Thread has been interrupted."),
        ec::SYSTEM_INDEX_ERROR => b.push_str("Index error."),
        ec::SYSTEM_STREAM_EMPTY => {
            b.push_str("The provided input stream was null, empty or could not be accessed.")
        }
        ec::SYSTEM_UNABLE_TO_OPEN_FILE => b.push_str("Unable to open %1%.\n%2%"),
        ec::SYSTEM_UNABLE_NOT_RENAME_FILE => b.push_str("Unable not rename file during the clean-up."),
        ec::SYSTEM_DISK_IO_ERROR_FOR_FILE => b.push_str("Disk I/O error accessing the file for %1%."),
        ec::SYSTEM_METADIR_EXISTS => b.push_str(
            "TLC writes its files to a directory whose name is generated from the current \
time.\nThis directory should be %1%, but that directory already exists.\n\
Trying to run TLC again will probably fix this problem.",
        ),
        ec::SYSTEM_METADIR_CREATION_ERROR => {
            b.push_str("TLC could not make a directory %1% for the disk files it needs to write.")
        }
        ec::SYSTEM_FINGERPRINT_OVERFLOW_ERROR => b.push_str(
            "The requested fingerprint set size is too large, which could result in precision \
or overflow errors. To resolve this, either increase the fingerprint size to \
the next power of two (ensuring safe bit-shifting) or adjust the fpbits \
parameter to a higher value.",
        ),
        /* ----------------------------------------------------------------- */
        ec::WRONG_COMMANDLINE_PARAMS_TLC => {
            b.push_str("%1%\nUsage: java tlc2.TLC [-help] [-option] inputfile")
        }
        ec::WRONG_COMMANDLINE_PARAMS_SIMULATOR => {
            b.push_str("%1%\nUsage: java tlc2.Simulator [-help] [-option] inputfile")
        }
        /* ----------------------------------------------------------------- */
        ec::TLC_VERSION => b.push_str("TLC2 %1%"),
        ec::TLC_PP_FORMATING_VALUE => b.push_str("error while formating %1%\n%2%"),
        ec::TLC_PP_PARSING_VALUE => b.push_str("error while parsing %1%\n%2%"),
        ec::TLC_METADIR_EXISTS => b.push_str(
            "TLC writes its files to a directory which name is generated \
from the current time.\nThis directory should be %1%\
, but that directory already exists.\n\
Trying to run TLC again will probably fix this problem.\n",
        ),
        ec::TLC_METADIR_CAN_NOT_BE_CREATED => {
            b.push_str("TLC could not make a directory for the disk files it needs to write.\n")
        }
        ec::TLC_INITIAL_STATE => b.push_str("%1%\nWhile working on the initial state:\n%2%"),
        ec::TLC_NESTED_EXPRESSION => b.push_str(
            "The error occurred when TLC was evaluating the nested\
\nexpressions at the following positions:\n%1%",
        ),
        ec::TLC_ASSUMPTION_FALSE => b.push_str("Assumption %1% is false."),
        ec::TLC_POSTCONDITION_FALSE => b.push_str("Postcondition %1% at %2% is false."),
        ec::TLC_POSSIBLE_UNWITNESSED => b.push_str(
            "The _POSSIBLE predicate %1% at %2% was never witnessed.\n\
Others may be unwitnessed too; only witnessed predicates appear with a\n\
non-zero count in the record printed above.\n\
See https://explain.tlapl.us/possible-conditions for additional details.",
        ),
        ec::TLC_POSTCONDITION_EVALUATION_ERROR => {
            b.push_str("Evaluating postcondition %1% at %2% failed.\n%3%")
        }
        ec::TLC_SANY_START => b.push_str("Starting SANY..."),
        ec::TLC_SANY_END => b.push_str("SANY finished."),
        ec::TLC_ASSUMPTION_EVALUATION_ERROR => b.push_str("Evaluating assumption %1% failed.\n%2%"),
        ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL => {
            b.push_str("State is not completely specified by the initial predicate:\n%1%")
        }
        ec::TLC_INVARIANT_VIOLATED_INITIAL => {
            b.push_str("Invariant %1% is violated by the initial state:\n%2%")
        }
        ec::TLC_PROPERTY_VIOLATED_INITIAL => {
            b.push_str("Property %1% is violated by the initial state:\n%2%")
        }
        ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE => b.push_str(
            "The action formula A appearing in a WF_v(A) or SF_v(A) operator does not specify the primed value of the variable %1% occurring in the state formula v.\n",
        ),
        ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT => {
            if n == 3 {
                b.push_str(
                    "Successor state is not completely specified by action %1% of the next-state relation. The following variable%2% not defined: %3%.\n",
                );
            } else if n == 2 {
                b.push_str(
                    "Successor state is not completely specified by the next-state action. The following variable%1% not defined: %2%.\n",
                );
            } else {
                b.push_str("Successor state is not completely specified by the next-state action.\n");
            }
        }
        ec::TLC_INVARIANT_VIOLATED_BEHAVIOR => b.push_str("Invariant %1% is violated."),
        ec::TLC_INVARIANT_VIOLATED_LEVEL => {
            b.push_str(
                "The invariant %1% is not a state predicate (one with no primes or temporal operators).",
            );
            if n > 1 {
                b.push_str(
                    "\nNote that a bug can cause TLC to incorrectly report this error.\n\
If you believe your TLA+ or PlusCal specification to be correct,\n\
please check if this bug described in LevelNode.java starting at line 590ff affects you.",
                );
            }
        }
        ec::TLC_INVARIANT_CONSTANT_LEVEL => b.push_str(
            "The invariant %1% is a constant-level formula (i.e., it contains no variables, primes, or temporal operators) and evaluates to %2%. \
To assert constant-level formulas in your spec, use ASSUME ConstInv. If you optionally want to give the assumption a name, write ASSUME YourAssumption == ConstInv instead. \
See https://explain.tlapl.us/assumptions-and-invariants for additional details.",
        ),
        ec::TLC_INVARIANT_EVALUATION_FAILED => {
            if n == 1 {
                b.push_str("Evaluating invariant %1% failed.");
            } else if n == 2 {
                b.push_str("Evaluating invariant %1% failed.\n%2%");
            }
        }
        ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR => b.push_str("Action property %1% is violated."),
        ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED => {
            if n == 1 {
                b.push_str("Evaluating action property %1% failed.");
            } else if n == 2 {
                b.push_str("Evaluating action property %1% failed.\n%2%");
            }
        }
        ec::TLC_DEADLOCK_REACHED => b.push_str("Deadlock reached."),
        ec::TLC_COUNTER_EXAMPLE => b.push_str("The following behavior constitutes a counter-example:\n"),
        ec::TLC_TEMPORAL_PROPERTY_VIOLATED => {
            if n > 1 {
                b.push_str("Temporal properties ");
                for i in 1..=n {
                    if i > 1 && i < n {
                        b.push_str(", ");
                    } else if i == n {
                        b.push_str(if n == 2 { " and " } else { ", and " });
                    }
                    b.push_str(&format!("%{}%", i));
                }
                b.push_str(" were violated.\n");
            } else if n == 1 {
                b.push_str("Temporal property %1% was violated.\n");
            } else {
                // With issue https://github.com/tlaplus/tlaplus/issues/641 addressed, this
                // branch should no longer be needed. It is kept as a precaution in case the fix
                // is incomplete, to avoid crashes occurring before TLC emits a counterexample.
                b.push_str("Temporal properties were violated.\n");
            }
        }
        // this is a TLC bug
        ec::TLC_STATES_AND_NO_NEXT_ACTION => {
            b.push_str("No next state actions defined to generate successor states from.")
        }
        ec::TLC_FAILED_TO_RECOVER_NEXT => b.push_str("Failed to recover the next state from its fingerprint."),
        // this is a TLC bug
        ec::TLC_FAILED_TO_RECOVER_INIT => {
            b.push_str("Failed to recover the initial state from its fingerprint.")
        }
        ec::TLC_BUG => b.push_str("This is probably a TLC bug(%1%)."),
        ec::TLC_FINGERPRINT_EXCEPTION => b.push_str(
            // reason must come last, with nothing following, because Tool cannot parse the embedded error otherwise
            "TLC was unable to fingerprint.\n\nFingerprint Stack Trace:\n%1%\nReason:\n%2%",
        ),
        ec::TLC_NO_STATES_SATISFYING_INIT => {
            b.push_str("There is no state satisfying the initial state predicate.")
        }
        ec::TLC_NO_STATES_SATISFYING_INIT_AND_CONSTRAINT => b.push_str(
            "There is no state satisfying the initial state predicate and the state-constraint(s).",
        ),
        ec::TLC_STRING_MODULE_NOT_FOUND => {
            b.push_str("This is a TLC bug: TLC could not find its built-in String module.\n")
        }
        ec::TLC_BACK_TO_STATE => {
            if tool {
                // format same as state printing for easier
                // parsing by toolbox
                if n == 1 {
                    b.push_str("%1%: ");
                    b.push_str(BACK_TO_STATE);
                    b.push('\n');
                } else if n == 2 {
                    b.push_str("%1%: ");
                    b.push_str(BACK_TO_STATE);
                    b.push_str(": %2%\n");
                }
            } else if n == 1 {
                b.push_str(BACK_TO_STATE);
                b.push_str(" %1%\n");
            } else if n == 2 {
                b.push_str(BACK_TO_STATE);
                b.push_str(" %1%: %2%\n");
            }
        }
        ec::TLC_ERROR_STATE => b.push_str("The error state is:\n"),
        ec::TLC_BEHAVIOR_UP_TO_THIS_POINT => b.push_str("The behavior up to this point is:"),
        ec::TLC_REPORTER_DIED => b.push_str("Progress report thread died."),
        ec::TLC_AAAAAAA => b.push_str("AAAAAA"),
        ec::TLC_REGISTRY_INIT_ERROR => {
            b.push_str("TLA+ Registry initialization error. The name %1% is already in use.")
        }
        /* ************************************************************************ */
        ec::CHECK_FAILED_TO_CHECK => b.push_str("TLC failed in checking traces."),
        ec::CHECK_PARAM_USAGE => b.push_str("Usage: java tlc2.tool.CheckImplFile [-option] inputfile"),
        ec::CHECK_PARAM_MISSING_TLA_MODULE => b.push_str("Missing input TLA+ module."),
        ec::CHECK_PARAM_EXPECT_CONFIG_FILENAME => b.push_str("Expect a file name for -config option."),
        ec::CHECK_PARAM_NEED_TO_SPECIFY_CONFIG_DIR => {
            b.push_str("need to specify the metadata directory for recovery.")
        }
        ec::CHECK_PARAM_WORKER_NUMBER_REQUIRED => b.push_str("Worker number required. But encountered %1%"),
        ec::CHECK_PARAM_WORKER_NUMBER_TOO_SMALL => b.push_str("At least one worker is required."),
        ec::CHECK_PARAM_WORKER_NUMBER_REQUIRED2 => b.push_str("Expect an integer for -workers option."),
        ec::CHECK_PARAM_DEPTH_REQUIRED => b.push_str("Depth must be an integer. But encountered %1%"),
        ec::CHECK_PARAM_DEPTH_REQUIRED2 => b.push_str("Expect an integer for -depth option."),
        ec::CHECK_PARAM_TRACE_REQUIRED => b.push_str("Expect a filename for -trace option."),
        ec::CHECK_PARAM_COVREAGE_REQUIRED => {
            b.push_str("An integer for coverage report interval required. But encountered %1%")
        }
        ec::CHECK_PARAM_COVREAGE_REQUIRED2 => b.push_str("Coverage report interval required."),
        ec::CHECK_PARAM_COVREAGE_TOO_SMALL => b.push_str("Expect a nonnegative integer for -coverage option."),
        ec::CHECK_PARAM_UNRECOGNIZED => {
            if n == 1 {
                b.push_str("Unrecognized option: %1%");
            } else if n == 2 {
                b.push_str("Unrecognized option in file %2%: %1%");
            }
        }
        ec::CHECK_PARAM_TOO_MANY_INPUT_FILES => b.push_str("More than one input files: %1% and %2%"),
        ec::CHECK_COULD_NOT_READ_TRACE => b.push_str("TLC could not read in the trace. %1%"),
        ec::TLC_PARSING_FAILED => b.push_str("Parsing or semantic analysis failed."),
        ec::TLC_PARSING_FAILED2 => b.push_str("Parsing or semantic analysis failed.%1%"),
        /* ************************************************************************ */
        ec::TLC_VALUE_ASSERT_FAILED => {
            b.push_str("The first argument of Assert evaluated to FALSE; the second argument was:\n%1%")
        }
        ec::TLC_FP_NOT_IN_SET => b.push_str("The fingerprint is not in set."),
        ec::TLC_FP_COMPLETED => b.push_str("%1%, work completed. Thank you!"),
        ec::TLC_PARAMETER_MUST_BE_POSTFIX => b.push_str("Parameter must be a postfix operator"),
        ec::TLC_COULD_NOT_DETERMINE_SUBSCRIPT => b.push_str(
            "TLC could not determine if the subscript of the next-state relation contains\
\nall state variables. Proceed with fingers crossed.",
        ),
        ec::TLC_SUBSCRIPT_CONTAIN_NO_STATE_VAR => b.push_str(
            "The subscript of the next-state relation specified by the specification\
\ndoes not seem to contain the state variable %1%",
        ),
        ec::TLC_WRONG_TUPLE_FIELD_NAME => b.push_str("Tuple field name %1% is not an integer."),
        ec::TLC_WRONG_RECORD_FIELD_NAME => b.push_str("Record field name %1% is not a string."),
        ec::TLC_UNCHANGED_VARIABLE_CHANGED => {
            b.push_str("The variable %1% was changed while it is specified as UNCHANGED at\n%2%")
        }
        ec::TLC_EXCEPT_APPLIED_TO_UNKNOWN_FIELD => {
            b.push_str("The EXCEPT was applied to non-existing fields of the value at\n%1%")
        }
        ec::TLC_SYMMETRY_SET_TOO_SMALL => b.push_str(
            "The set%1% %2% %3% been defined to be a symmetry set but contain%4% less than two elements.",
        ),
        ec::TLC_SPECIFICATION_FEATURES_TEMPORAL_QUANTIFIER => b.push_str(
            "TLC does not support temporal existential, nor universal, quantification over state variables.",
        ),
        /* ************************************************************************ */
        ec::TLC_MODULE_TLCGET_UNDEFINED => b.push_str("TLCGet(%1%) was undefined."),
        ec::TLC_MODULE_OVERFLOW => b.push_str("Overflow when computing %1%"),
        ec::TLC_MODULE_ONE_ARGUMENT_ERROR => {
            b.push_str("The argument of %1% should be a %2%, but instead it is:\n%3%")
        }
        ec::TLC_MODULE_ARGUMENT_ERROR => {
            b.push_str("The %1% argument of %2% should be a %3%, but instead it is:\n%4%")
        }
        ec::TLC_MODULE_ARGUMENT_ERROR_AN => {
            b.push_str("The %1% argument of %2% should be an %3%, but instead it is:\n%4%")
        }
        ec::TLC_MODULE_ARGUMENT_NOT_IN_DOMAIN => b.push_str(
            "The %1% argument of %2% must be in the domain of its %3% argument:\n%4%\n, but instead it is\n%5%",
        ),
        ec::TLC_MODULE_DIVISION_BY_ZERO => b.push_str("The second argument of \\div is 0."),
        ec::TLC_MODULE_NULL_POWER_NULL => b.push_str("0^0 is undefined."),
        ec::TLC_MODULE_APPLYING_TO_WRONG_VALUE => {
            b.push_str("Applying %1% to the following value,\nwhich is not %2%:\n%3%")
        }
        ec::TLC_MODULE_COMPARE_VALUE => b.push_str("Attempted to compare %1% with the value\n%2%"),
        ec::TLC_MODULE_APPLY_EMPTY_SEQ => b.push_str("Attempted to apply %1% to the empty sequence."),
        ec::TLC_MODULE_CHECK_MEMBER_OF => {
            b.push_str("Attempted to check if the value:\n%1%\nis an element of %2%.")
        }
        ec::TLC_MODULE_BAG_UNION1 => b.push_str(
            "Attempted to apply BagUnion to the following set, whose\nelement is not a bag:\n%1%",
        ),
        ec::TLC_MODULE_TRANSITIVE_CLOSURE => b.push_str(
            "Attempted to apply TransitiveClosure to a set containing\nthe following value:\n%1%",
        ),
        ec::TLC_MODULE_COMPUTING_CARDINALITY => {
            b.push_str("Attempted to compute cardinality of the value\n%1%")
        }
        ec::TLC_MODULE_EVALUATING => {
            b.push_str("Evaluating an expression of the form %1% when s is not a %2%:\n%3%")
        }
        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE => b.push_str(
            "Attempted to apply the operator overridden by the Java method\
\n%1%,\nbut it produced the following error:\n%2%",
        ),
        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED => {
            b.push_str("Loading %1% operator override from %2% with signature: %3%.")
        }
        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MISMATCH => {
            b.push_str("Failed to match %1% operator override from %2% with signature: %3%.")
        }
        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_IDENTIFIER_MISMATCH => b.push_str(
            "Failed to match %1% operator override from %2% with signature: %3% (no such operator).",
        ),
        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MODULE_MISMATCH => b.push_str(
            "Failed to match %1% operator override from %2% with signature: %3% (no such module).",
        ),
        ec::TLC_MODULE_OVERRIDE_STDOUT => b.push_str("%1%"),
        ec::TLC_FEATURE_UNSUPPORTED => b.push_str("%1%"),
        ec::TLC_FEATURE_UNSUPPORTED_LIVENESS_SYMMETRY => b.push_str(
            "Declaring symmetry during liveness checking is dangerous. \
It might cause TLC to miss violations of the stated liveness properties. \
Please check liveness without symmetry defined.",
        ),
        ec::TLC_FEATURE_LIVENESS_CONSTRAINTS => b.push_str(
            // Specifying Systems Section 14.3.5 page 247.
            // https://lamport.azurewebsites.net/tla/book.html
            "Declaring state or action constraints during liveness checking is dangerous: \
Please read section 14.3.5 on page 247 of Specifying Systems \
(https://lamport.azurewebsites.net/tla/book.html) and optionally the \
discussion at https://discuss.tlapl.us/msg00994.html for more details.",
        ),
        /* Liveness errors */
        ec::TLC_LIVE_BEGRAPH_FAILED_TO_CONSTRUCT => b.push_str("BEGraph.GetPath: Failed to construct a path."),
        ec::TLC_LIVE_IMPLIED => b.push_str("Implied-temporal checking--satisfiability problem has %1% branches."),
        ec::TLC_LIVE_IMPLIED_DEBUG => b.push_str(
            "Implied-temporal checking--branch of satisfiable problem has %1% possible error model(s), %2% promise(s), %3% state check(s), %4% action check(s), and a tableau with %5% node(s).",
        ),
        ec::TLC_LIVE_CANNOT_HANDLE_FORMULA => {
            if n > 1 {
                b.push_str("TLC cannot handle the temporal formula %1%:\n%2%");
            } else {
                b.push_str("TLC cannot handle the temporal formula %1%");
            }
        }
        ec::TLC_LIVE_WRONG_FORMULA_FORMAT => {
            b.push_str("Temporal formulas containing actions must be of forms <>[]A or []<>A.")
        }
        ec::TLC_LIVE_ENCOUNTERED_ACTIONS => b.push_str("TLC encountered actions when computing closure."),
        ec::TLC_LIVE_STATE_PREDICATE_NON_BOOL => {
            b.push_str("A state predicate was evaluated to a non-boolean value.")
        }
        ec::TLC_LIVE_CANNOT_EVAL_FORMULA => b.push_str("Can not evaluate a temporal formula %1%F."),
        ec::TLC_LIVE_ENCOUNTERED_NONBOOL_PREDICATE => {
            b.push_str("Encountered an action predicate that's not a boolean.")
        }
        ec::TLC_LIVE_FORMULA_TAUTOLOGY => {
            b.push_str("Temporal formula is a tautology (its negation is unsatisfiable).")
        }
        ec::TLC_LIVE_FORMULA_AND_FAIRNESS_TAUTOLOGY => b.push_str(
            "Implied-temporal checking is a tautology.\n\
The temporal formula %1% at %2% equals\n\
the fairness constraints of the behavior specification %3% at %4%.\n\
Therefore, checking whether %3% => %1% using TLC will never result in a violation of %1%.",
        ),
        ec::TLC_LIVE_FORMULA_STATE_LEVEL => b.push_str(
            "The formula %1% is a state-level formula, but it was used as a PROPERTY (or PROPERTIES), \
where a temporal formula is typically expected. State-level formulas used as PROPERTY \
or PROPERTIES are only checked in the initial state. To verify that the formula %1% \
holds in all states of every behavior, use INVARIANT %1% instead. Alternatively, \
applying the \"always\" temporal operator ([]) to the state-level formula %1% changes it \
into a temporal formula, asserting that %1% holds in all states of every behavior. \
See https://explain.tlapl.us/invariants-and-properties for additional details.",
        ),
        ec::TLC_CONFIG_NO_SPEC_BUT_PROPERTY => b.push_str(
            "The stuttering counterexample above may be caused by the absence of a behavior specification \
(SPECIFICATION). Only INIT and NEXT have been provided, so TLC permits infinite stuttering. \
To rule out such counterexamples, use SPECIFICATION Spec, with Spec asserting a suitable fairness \
constraint (compare Chapter 8, page 87ff of Specifying Systems at \
https://lamport.azurewebsites.net/tla/book.html).",
        ),
        ec::TLC_CONFIG_NO_FAIRNESS_BUT_LIVE_PROPERTY => b.push_str(
            "The stuttering counterexample above may be caused by the absence of a fairness constraint \
in the behavior specification %1% defined at %2%. To rule out such counterexamples, conjoin a \
suitable fairness constraint to %1% (compare Chapter 8, page 87ff of Specifying Systems at \
https://lamport.azurewebsites.net/tla/book.html).",
        ),
        ec::TLC_EXPECTED_VALUE => b.push_str("TLC expected a %1% value, but did not find one. %2%"),
        ec::TLC_EXPECTED_EXPRESSION => b.push_str("TLC expected a %1% expression, but did not find one.\n%2%"),
        ec::TLC_EXPECTED_EXPRESSION_IN_COMPUTING => {
            b.push_str("In computing %1%, TLC expected a %2% expression,\nbut instead found %3%.\n%4%")
        }
        ec::TLC_EXPECTED_EXPRESSION_IN_COMPUTING2 => {
            b.push_str("In computing %1%, TLC expected a %2% expression,\nbut didn't find one.\n%3%")
        }
        ec::TLC_CHOOSE_ARGUMENTS_WRONG => b.push_str("The arguments to %1% are not appropriate."),
        ec::TLC_CHOOSE_UPPER_BOUND => b.push_str("Choose can only deal with numbers up to %1%"),
        ec::TLC_FP_VALUE_ALREADY_ON_DISK => b.push_str("DiskFPSet.mergeNewEntries: %1% is already on disk.\n"),
        ec::SANY_PARSER_CHECK_1 => b.push_str("TLA+ Parser sanity check."),
        ec::SANY_PARSER_CHECK_2 => b.push_str("TLA+ Parser check: Assertion error in epa()."),
        ec::SANY_PARSER_CHECK_3 => b.push_str("TLA+ Parser check: Assertion error in SBracketCases()."),
        // NB: "%1" (no trailing '%') is a typo in the Java source; kept verbatim.
        ec::TLC_ARGUMENT_MISMATCH => b.push_str("Argument mismatch in operator application.%1"),
        ec::TLC_TOO_MNY_POSSIBLE_STATES => {
            b.push_str("Too many possible next states for the last state in the trace.")
        }
        ec::TLC_ERROR_REPLACING_MODULES => b.push_str(
            "Found a Java class for module %1%, but unable to read\nit as a Java class object. %2%",
        ),
        /*------------------------------------------- */
        // TLC distributed
        ec::TLC_DISTRIBUTED_SERVER_RUNNING => {
            b.push_str(&format!("TLC server at %1% is ready ({})", now()))
        }
        ec::TLC_DISTRIBUTED_WORKER_REGISTERED => {
            b.push_str(&format!("Registration for worker at %1% completed ({})", now()))
        }
        ec::TLC_DISTRIBUTED_WORKER_DEREGISTERED => {
            b.push_str(&format!("TLC worker %1% disconnected ({})", now()))
        }
        ec::TLC_DISTRIBUTED_WORKER_STATS => b.push_str(&format!(
            "Worker: %1% Sent: %2% Rcvd: %3% CacheRatio: %4% ({})",
            now()
        )),
        ec::TLC_DISTRIBUTED_SERVER_NOT_RUNNING => b.push_str(&format!(
            "TLCServer is gone due to %1%, exiting worker... ({})",
            now()
        )),
        ec::TLC_DISTRIBUTED_SERVER_FINISHED => {
            b.push_str(&format!("TLCServer has finished, exiting worker... ({})", now()))
        }
        ec::TLC_DISTRIBUTED_VM_VERSION => b.push_str(&format!(
            "VM does not allow to get the UnicastRef port.\nWorker will be identified with port 0 in output ({})",
            now()
        )),
        ec::TLC_DISTRIBUTED_WORKER_LOST => {
            b.push_str(&format!("TLC worker connection lost %1% ({})", now()))
        }
        ec::TLC_DISTRIBUTED_EXCEED_BLOCKSIZE => b.push_str(&format!(
            "Trying to limit max block size (to recover from transport failure): %1% ({})",
            now()
        )),
        ec::TLC_DISTRIBUTED_SERVER_FPSET_REGISTERED => {
            b.push_str(&format!("%1% out of %2% FPSet server(s) registered ({})", now()))
        }
        ec::TLC_DISTRIBUTED_SERVER_FPSET_WAITING => {
            b.push_str(&format!("Waiting for %1% FPSet server(s) to register ({})", now()))
        }
        /*------------------------------------------- */
        ec::TLC_STARTING => b.push_str(&format!("Starting... ({})", now())),
        ec::TLC_FINISHED => b.push_str(&format!("Finished in %1% at ({})", now())),
        /*
         * The two startup banners below are parsed by the Toolbox in
         * org.lamport.tla.toolbox.tool.tlc.output.data.TLCModelLaunchDataProvider.
         * startupMessagePattern.  Remember to update when the banners below
         * get changed!
         */
        ec::TLC_MODE_MC => {
            b.push_str("Running breadth-first search Model-Checking with fp %13% and seed %12% with %1% worker%2% on %3% cores with %10%MB heap and %11%MB offheap memory");
            if !p(13).is_empty() {
                b.push_str(" [pid: %14%]");
            } else {
                // Make sure subsequent parameters, %15%... are processed below in the
                // replaceString method. replaceString terminates if a string is not present,
                // thus we replace %14% with the zero-length string to not change the output but
                // to make replaceString happy.
                b.push_str("%14%");
            }
            b.push_str(" (%4% %5% %6%, %7% %8% %9%, %15%, %16%).");
        }
        ec::TLC_MODE_MC_DFS => {
            b.push_str("Running depth-first search Model-Checking with fp %13% and seed %12% with %1% worker%2% on %3% cores with %10%MB heap and %11%MB offheap memory");
            if !p(13).is_empty() {
                b.push_str(" [pid: %14%]");
            } else {
                // see TLC_MODE_MC above.
                b.push_str("%14%");
            }
            b.push_str(" (%4% %5% %6%, %7% %8% %9%).");
        }
        ec::TLC_MODE_SIMU => {
            b.push_str("Running %14% Simulation with seed %1% with %2% worker%3% on %4% cores with %11%MB heap and %12%MB offheap memory");
            if !p(12).is_empty() {
                b.push_str(" [pid: %13%]");
            } else {
                // see TLC_MODE_MC above.
                b.push_str("%13%");
            }
            b.push_str(" (%5% %6% %7%, %8% %9% %10%).");
        }
        ec::TLC_COMPUTING_INIT => b.push_str("Computing initial states..."),
        ec::TLC_COMPUTING_INIT_PROGRESS => b.push_str("Computed %1% initial states..."),
        ec::TLC_INIT_GENERATED1 => b.push_str(&format!(
            "Finished computing initial states: %1% distinct state%2% generated at {}.",
            now()
        )),
        ec::TLC_INIT_GENERATED2 => b.push_str(&format!(
            "Finished computing initial states: %1% state%2% generated, with %3% of them distinct at {}.",
            now()
        )),
        ec::TLC_INIT_GENERATED3 => b.push_str(&format!(
            "Finished computing initial states: %1% states generated.\n\
Because TLC recovers from a previous checkpoint, only %2% of them require further exploration at {}.",
            now()
        )),
        ec::TLC_INIT_GENERATED4 => {
            b.push_str("Finished computing initial states: %1% states generated, with %2% of them distinct.")
        }
        ec::TLC_CHECKING_TEMPORAL_PROPS => b.push_str(&format!(
            "Checking %3%temporal properties for the %1% state space with %2% total distinct states at ({})",
            now()
        )),
        ec::TLC_CHECKING_TEMPORAL_PROPS_END => {
            b.push_str(&format!("Finished checking temporal properties in %1% at {}", now()))
        }
        ec::TLC_SUCCESS => {
            b.push_str(
                "Model checking completed. No error has been found.\n  Estimates of the probability that TLC did not check all reachable states\n",
            );
            if n == 1 {
                b.push_str("  because two distinct states had the same fingerprint:\n  calculated (optimistic):  %1%");
            } else {
                b.push_str(
                    "  because two distinct states had the same fingerprint:\n  calculated (optimistic):  %1%\n  based on the actual fingerprints:  %2%",
                );
            }
        }
        ec::TLC_SEARCH_DEPTH => b.push_str("The depth of the complete state graph search is %1%."),
        ec::TLC_STATE_GRAPH_OUTDEGREE => b.push_str(
            "The average outdegree of the complete state graph is %2% (minimum is %1%, the maximum %4% and the 95th percentile is %3%).",
        ),
        ec::TLC_CHECKPOINT_START => b.push_str("Checkpointing of run %1%"),
        ec::TLC_CHECKPOINT_END => b.push_str(&format!("Checkpointing completed at ({})", now())),
        ec::TLC_CHECKPOINT_RECOVER_START => b.push_str("Starting recovery from checkpoint %1%"),
        ec::TLC_CHECKPOINT_RECOVER_END => {
            b.push_str("Recovery completed. %1% states examined. %2% states on queue.")
        }
        ec::TLC_CHECKPOINT_RECOVER_END_DFID => b.push_str("Recovery completed. %1% states examined."),
        ec::TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH => b.push_str(
            "Recovering this checkpoint with different settings can produce inconsistent state counts and counterexamples with missing or incorrect states. Results may be unreliable.\n\
The checkpoint was created with -seed %1% -fp %2% -workers %3% (fingerprint %4%).\n\
This run is using -seed %5% -fp %6% -workers %7% (fingerprint %8%).\n\
Changed: %9%.\n\
To match the checkpoint, rerun with -seed %1% -fp %2% -workers %3%.\n\
Recovery will continue with the current settings at your own risk.",
        ),
        ec::TLC_CHECKPOINT_RECOVER_SETTINGS_UNVERIFIABLE => b.push_str(
            "Checkpoint settings metadata could not be verified (%1%). Results may be unreliable. States may be skipped and counterexamples may contain missing or incorrect states.\n\
The metadata is truncated or malformed, so TLC cannot confirm that -seed, -fp, and -workers match the checkpoint.\n\
Recovery will continue with the current settings at your own risk.",
        ),
        ec::TLC_CHECKPOINT_RECOVER_REVISION_MISMATCH => b.push_str(
            "This checkpoint was created by TLC revision %1%, but this run is TLC revision %2%. \
Recovering a checkpoint with a different TLC version is not supported: \
states may be skipped and counterexamples may contain missing or incorrect states.\n\
Recovery will continue with this TLC version at your own risk.",
        ),
        ec::TLC_STATS => {
            b.push_str("%1% states generated, %2% distinct states found, %3% states left on queue.")
        }
        ec::TLC_STATS_DFID => b.push_str("%1% states generated, %2% distinct states found."),
        ec::TLC_STATS_SIMU => {
            b.push_str("The number of states generated: %1%\nSimulation using seed %2% and aril %3%")
        }
        ec::TLC_PROGRESS_STATS => {
            if n == 4 {
                b.push_str(&format!(
                    "Progress(%1%) at {}: %2% states generated, %3% distinct states found, %4% states left on queue.",
                    now()
                ));
            } else if n == 6 {
                b.push_str(&format!(
                    "Progress(%1%) at {}: %2% states generated (%5% s/min), %3% distinct states found (%6% ds/min), %4% states left on queue.",
                    now()
                ));
            }
        }
        ec::TLC_PROGRESS_START_STATS_DFID => {
            b.push_str("Starting level %1%: %2% states generated, %3% distinct states found.")
        }
        ec::TLC_PROGRESS_STATS_DFID => {
            if tool {
                // same format as model checking progress reporting for easier parsing by the toolbox
                b.push_str(&format!(
                    "Progress({na}) at {}: %1% states generated, %2% distinct states found, {na} states left on queue.",
                    now(),
                    na = NOT_APPLICABLE_VAL
                ));
            } else {
                b.push_str("Progress: %1% states generated, %2% distinct states found.");
            }
        }
        ec::TLC_PROGRESS_SIMU => {
            if tool {
                // same format as model checking progress reporting for easier parsing by the toolbox
                b.push_str(&format!(
                    "Progress(%2%) at {}: %1% states generated, {na} distinct states found, {na} states left on queue.",
                    now(),
                    na = NOT_APPLICABLE_VAL
                ));
            } else {
                b.push_str("Progress: %1% states checked, %2% traces generated (trace length: mean=%3%, var(x)=%4%, sd=%5%)");
            }
        }
        ec::TLC_COVERAGE_START => b.push_str(&format!(
            "The coverage statistics at {} (see https://explain.tlapl.us/module-coverage-statistics for how to interpret the following statistics).",
            now()
        )),
        ec::TLC_COVERAGE_VALUE => b.push_str("  %1%: %2%"),
        ec::TLC_COVERAGE_VALUE_COST => b.push_str("  %1%: %2%:%3%"),
        ec::TLC_COVERAGE_VAR => b.push_str("<%1% %2%>: %3%"),
        ec::TLC_COVERAGE_INIT => b.push_str("%1%: %2%:%3%"),
        ec::TLC_COVERAGE_NEXT => b.push_str("%1%: %2%:%3%"),
        ec::TLC_COVERAGE_CONSTRAINT => b.push_str("%1%: %2%:%3%"),
        ec::TLC_COVERAGE_PROPERTY => b.push_str("%1%"),
        ec::TLC_COVERAGE_MISMATCH => b.push_str(
            "CostModel lookup failed for expression <%1%>. Reporting costs into <%2%> instead (Safety and Liveness checking is unaffected. Please report a bug.)",
        ),
        ec::TLC_COVERAGE_END => b.push_str("End of statistics."),
        ec::TLC_COVERAGE_END_OVERHEAD => b.push_str(
            "End of statistics (please note that for performance reasons large models\n\
are best checked with coverage and cost statistics disabled).",
        ),
        /* ************************************************************************ */
        // errors evaluating the config file and the MC file
        ec::TLC_CONFIG_VALUE_NOT_ASSIGNED_TO_CONSTANT_PARAM => {
            b.push_str("The constant parameter %1% is not assigned a value by the configuration file.")
        }
        ec::TLC_CONFIG_RHS_ID_APPEARED_AFTER_LHS_ID => b.push_str(
            "In the configuration file, the identifier %1% appears\n\
on the right-hand side of a <- after already appearing on the\n\
left-hand side of one.",
        ),
        ec::TLC_CONFIG_WRONG_SUBSTITUTION => {
            b.push_str("The configuration file substitutes for %1% with the undefined identifier %2%.")
        }
        ec::TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR => {
            b.push_str("In evaluation, the identifier %1% is either undefined or not an operator.\n%2%")
        }
        ec::TLC_CONFIG_SUBSTITUTION_NON_CONSTANT => {
            b.push_str("The configuration file substitutes constant %1% with non-constant %2%%3%")
        }
        ec::TLC_CONFIG_WRONG_SUBSTITUTION_NUMBER_OF_ARGS => b.push_str(
            "The configuration file substitutes for %1% with %2% of different number of arguments.",
        ),
        ec::TLC_CONFIG_ID_DOES_NOT_APPEAR_IN_SPEC => b.push_str(
            "In the configuration file, the identifier %1% does not appear in the specification.",
        ),
        ec::TLC_CONFIG_NOT_BOTH_SPEC_AND_INIT => {
            b.push_str("The configuration file cannot specify both INIT/NEXT and SPECIFICATION fields.")
        }
        ec::TLC_CONFIG_ID_REQUIRES_NO_ARG => {
            if n == 1 {
                b.push_str("TLC requires %1% not to take any argument.");
            } else if n == 2 {
                b.push_str("TLC requires %1% not to take any argument, but one was given: %2%");
            }
        }
        ec::TLC_CONFIG_SPECIFIED_NOT_DEFINED => b.push_str(
            "The %1% %2% specified in the configuration file\nis not defined in the specification.",
        ),
        ec::TLC_CONFIG_ID_HAS_VALUE => b.push_str("The %1% of %2% is equal to %3%"),
        ec::TLC_CONFIG_MISSING_INIT => {
            b.push_str("The configuration file did not specify the initial state predicate.")
        }
        ec::TLC_CONFIG_MISSING_NEXT => {
            b.push_str("The configuration file did not specify the next state predicate.")
        }
        ec::TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT => b.push_str("The %1% %2% cannot be a constant."),
        ec::TLC_CONFIG_OP_NO_ARGS => b.push_str("The operator %1% cannot take any argument."),
        ec::TLC_CONFIG_OP_NOT_IN_SPEC => b.push_str("The operator %1% is not defined in the spec."),
        ec::TLC_CONFIG_OP_IS_EQUAL => {
            b.push_str("The operator %1%, which equals %2%,\ncannot be used as a %3%")
        }
        ec::TLC_CONFIG_SPEC_IS_TRIVIAL => b.push_str("The spec is trivially false because %1% is false."),
        ec::TLC_CANT_HANDLE_SUBSCRIPT => b.push_str("TLC cannot handle subscript %1%"),
        ec::TLC_CANT_HANDLE_CONJUNCT => b.push_str("TLC cannot handle this conjunct of the spec:\n%1%"),
        ec::TLC_CANT_HANDLE_TOO_MANY_NEXT_STATE_RELS => b.push_str(
            "The specification contains more than one conjunct of the form [][Next]_v,\
\nbut TLC can handle only specifications with one next-state relation.",
        ),
        ec::TLC_TRACE_TOO_LONG => b.push_str(
            "The specification contains one or more behaviors with 65536 or more states,\
\nbut TLC can only handle behaviors of length up to 65535 states. The last\n\
state in the behavior is:\n%1%",
        ),
        ec::TLC_CONFIG_PROPERTY_ACTION_LEVEL_SQUARE_A_SUB_V => b.push_str(
            "The formula %1% at %2% is an action-level formula (i.e., it contains no temporal operators). \
Only temporal-level (or state-level) formulas are allowed under PROPERTY or PROPERTIES. \
To check that action %1% holds in *every* step of the behavior, define a temporal property \
by applying the \"always\" temporal operator ([]) to the formula at %2% (compare page 90 of \
Specifying Systems at https://lamport.azurewebsites.net/tla/book.html).",
        ),
        ec::TLC_CONFIG_PROPERTY_ACTION_LEVEL_ANGLE_A_SUB_V => b.push_str(
            "The formula %1% at %2% is an action-level formula (i.e., it contains no temporal operators). \
Only temporal-level (or state-level) formulas are allowed under PROPERTY or PROPERTIES. \
To check that infinitely many %1% steps occur, define a temporal property by applying \
the \"always eventually\" temporal operator combination ([]<>) to the formula at \
%2% (compare page 91 of Specifying Systems at https://lamport.azurewebsites.net/tla/book.html).",
        ),
        ec::TLC_CONFIG_PROPERTY_ACTION_LEVEL => b.push_str(
            "The formula %1% at %2% is an action-level formula (i.e., it contains no temporal operators). \
Only temporal-level (or state-level) formulas are allowed under PROPERTY or PROPERTIES. \
To check that action %1% holds in *every* step of the behavior, define a temporal property: \
Let A be the formula at %2%; rewrite A as [][A]_v, where v is a state function (typically \
the tuple of variables) (compare page 90 of Specifying Systems at \
https://lamport.azurewebsites.net/tla/book.html).",
        ),
        ec::TLC_CONFIG_PROPERTY_NOT_CORRECTLY_DEFINED => b.push_str("The property %1% is not correctly defined."),
        ec::TLC_CONFIG_OP_ARITY_INCONSISTENT => {
            b.push_str("The arity of the operator %1% is inconsistent in the configuration file.")
        }
        ec::TLC_CONFIG_NO_STATE_TYPE => {
            b.push_str("The configuration file did not specify types for state variables.")
        }
        ec::TLC_CANT_HANDLE_REAL_NUMBERS => b.push_str("TLC can't handle real numbers.\n%1%"),
        ec::TLC_INTEGER_TOO_BIG => b.push_str("TLC can't handle a number this big.\n%1%"),
        ec::TLC_NO_MODULES => b.push_str(
            "In the configuration file, the module name %1% is not a module in the specification.",
        ),
        ec::TLC_ENABLED_WRONG_FORMULA => {
            b.push_str("In computing ENABLED, TLC encountered a temporal formula (%1%).\n%2%")
        }
        ec::TLC_ENCOUNTERED_FORMULA_IN_PREDICATE => b.push_str(
            "TLC encountered a temporal formula (%1%) when evaluating a predicate or action.\n%2%",
        ),
        ec::TLC_ENVIRONMENT_JVM_GC => b.push_str(
            "Please run the Java VM, which executes TLC with a throughput optimized garbage collector, by passing the \"-XX:+UseParallelGC\" property.",
        ),
        /* ************************************************************************ */
        // state printing
        ec::TLC_STATE_PRINT1 => b.push_str("%1%:\n%2%"),
        ec::TLC_STATE_PRINT2 => {
            if DO_DEBUG.load(Ordering::SeqCst) {
                b.push_str("%1%: %2%\n%3%fp: %4%\n");
            } else {
                b.push_str("%1%: %2%\n%3%");
            }
        }
        ec::TLC_STATE_PRINT3 => {
            b.push_str("%1%:");
            b.push_str(STUTTERING);
        }
        /* ************************************************************************ */
        ec::TLC_TE_SPEC_GENERATION_COMPLETE => b.push_str("Trace exploration spec path: %1%"),
        ec::TLC_TE_SPEC_GENERATION_ERROR => {
            b.push_str("Failed to generate trace exploration spec; error message: %1%")
        }
        /* ************************************************************************ */
        // configuration file errors
        ec::CFG_MISSING_ID => {
            b.push_str(CONFIG_FILE_ERROR);
            b.push_str("The keyword %2% was not followed by an identifier.");
        }
        ec::CFG_TWICE_KEYWORD => {
            b.push_str(CONFIG_FILE_ERROR);
            b.push_str("The keyword %2% appeared twice.");
        }
        ec::CFG_EXPECT_ID => {
            b.push_str(CONFIG_FILE_ERROR);
            b.push_str("Expected an identifier after %2%.");
        }
        ec::CFG_GENERAL => b.push_str(CONFIG_FILE_ERROR),
        ec::CFG_EXPECTED_SYMBOL => {
            b.push_str(CONFIG_FILE_ERROR);
            b.push_str("It was expecting %2%, but did not find it.");
        }
        ec::CFG_LEXICAL_ERROR => b.push_str("TLC found an error in the configuration file:\n%1%"),
        ec::CFG_ERROR_READING_FILE => b.push_str(
            "TLC encountered the following error when trying to read the configuration file %1%:\n%2%",
        ),
        // end configuration file errors
        /* ************************************************************************ */
        ec::GENERAL => {
            // the general error adapts to the number of parameters that are passed
            for i in 0..n {
                b.push_str(&format!("%{}%", i + 1));
            }
        }
        /*
         *  no information at all (error code wrong)
         */
        _ => b.push_str("Wrong invocation of TLC error printer. Error code not found."),
    }

    replace_string(&mut b, parameters);
    b
}

/// Replaces the place holders `%i%` by the parameters (`MP.replaceString`).
///
/// As in Java, every occurrence of `%1%` is replaced first (searching from the
/// start of the buffer each time, so text introduced by a parameter can itself
/// be substituted by a later parameter), then `%2%`, and so on.
pub fn replace_string(buffer: &mut String, parameters: &[String]) {
    for (i, param) in parameters.iter().enumerate() {
        let place_holder = format!("%{}%", i + 1);
        // Java loops `while (indexOf(placeHolder) != -1)` from the start of the
        // buffer. If the parameter itself contains the placeholder Java would
        // loop forever; we continue searching after the inserted text instead.
        let mut from = 0;
        while let Some(rel) = buffer[from..].find(&place_holder) {
            let pos = from + rel;
            buffer.replace_range(pos..pos + place_holder.len(), param);
            from = if param.contains(&place_holder) {
                pos + param.len()
            } else {
                0
            };
        }
    }
}

// ---------------------------------------------------------------------------
// getError / getMessage / getTLCBug (recording variants)
// ---------------------------------------------------------------------------

/// `MP.getError(int, String[])`: records and returns the ERROR-class message.
pub fn get_error(error_code: i32, params: &[String]) -> String {
    record(error_code, params);
    get_message(ERROR, error_code, params)
}

/// `MP.getMessage(int, String[])`: records and returns the NONE-class message.
pub fn get_message_rec(error_code: i32, params: &[String]) -> String {
    record(error_code, params);
    get_message(NONE, error_code, params)
}

/// `MP.getTLCBug(int)` (does not record).
pub fn get_tlc_bug(error_code: i32) -> String {
    get_message(TLCBUG, error_code, &[])
}

// ---------------------------------------------------------------------------
// Printing
// ---------------------------------------------------------------------------

/// `MP.printError(int, String[])`. Note that, unlike the other print
/// functions, Java's `printError` ignores the suppression set.
pub fn print_error(error_code: i32, params: &[String]) -> i32 {
    record(error_code, params);
    println(&get_message(ERROR, error_code, params));
    error_code
}

/// `MP.printError(int, String cause, Throwable)`: for `EC.GENERAL` the cause
/// and exception are rendered by [`ec_general_msg`]; otherwise the cause is
/// the single parameter. (Java's `-debug` stack trace is not reproduced.)
pub fn print_error_cause(
    error_code: i32,
    cause: &str,
    exception_class: &str,
    exception_message: Option<&str>,
) -> i32 {
    if error_code == ec::GENERAL {
        print_error(
            error_code,
            &[ec_general_msg(cause, exception_class, exception_message)],
        )
    } else {
        print_error(error_code, &[cause.to_string()])
    }
}

/// `MP.printError(int, Throwable)`.
pub fn print_error_throwable(
    error_code: i32,
    exception_class: &str,
    exception_message: Option<&str>,
) -> i32 {
    if error_code == ec::GENERAL {
        print_error_cause(error_code, "", exception_class, exception_message);
    } else {
        // Java: printError(errorCode, cause.getMessage()) -- a null message
        // becomes the single parameter "null" only if non-null; Java would pass
        // a null element which stops parameter substitution.
        match exception_message {
            Some(m) => {
                print_error(error_code, &[m.to_string()]);
            }
            None => {
                record(error_code, &[]);
                println(&get_message(ERROR, error_code, &[]));
            }
        }
    }
    error_code
}

/// `Object.toString()` of a Java object without its own `toString`:
/// `<class>@<Integer.toHexString(System.identityHashCode(o))>`. The identity
/// hash is random per object and run (HotSpot: a thread-local xor-shift
/// value, 31 bits, never 0); `addr` (e.g. the address of the port's
/// counterpart) only seeds the randomness.
pub fn java_object_string(class: &str, addr: usize) -> String {
    use std::hash::{BuildHasher, Hasher};
    let mut h = std::collections::hash_map::RandomState::new().build_hasher();
    h.write_usize(addr);
    let v = (h.finish() as u32) & 0x7fff_ffff;
    format!("{}@{:x}", class, v.max(1))
}

/// `MP.ECGeneralMsg(cause, throwable)`. `exception_class` is the Java class
/// name to report (e.g. `"java.lang.RuntimeException"`; TLCRuntimeException is
/// reported as RuntimeException in Java). When the exception has no message,
/// Java appends the full stack trace; we append only its first line (the
/// class name).
pub fn ec_general_msg(
    cause: &str,
    exception_class: &str,
    exception_message: Option<&str>,
) -> String {
    let mut msg = String::from("TLC threw an unexpected exception.");
    msg.push_str("\nThis was probably caused by an error in the spec or model.");
    if cause.is_empty() {
        // On 10 Nov 2012, LL added "User Output or" to the following message.
        msg.push_str("\nSee the User Output or TLC Console for clues to what happened.");
    } else {
        msg.push_str("\nThe error occurred when TLC was ");
        msg.push_str(cause);
        msg.push('.');
    }
    msg.push_str("\nThe exception was a ");
    msg.push_str(exception_class);
    msg.push('\n');
    match exception_message {
        Some(m) => {
            msg.push_str(": ");
            msg.push_str(m);
        }
        None => {
            msg.push_str(exception_class);
            msg.push('\n');
        }
    }
    msg
}

/// `MP.printMessage(int, String...)`
pub fn print_message(error_code: i32, params: &[String]) {
    record(error_code, params);
    // write the output
    if !is_suppressed(error_code) {
        println(&get_message(NONE, error_code, params));
    }
}

/// `MP.printTLCRuntimeException`: `params` is `tre.parameters`; when it is
/// `None` the legacy path `printError(errorCode, tre)` is taken, using
/// `message` as the exception message.
pub fn print_tlc_runtime_exception(
    error_code: i32,
    params: Option<&[String]>,
    message: Option<&str>,
) -> i32 {
    match params {
        Some(p) => {
            // Java records the exception object itself; we record its parameters.
            record(error_code, p);
            if !is_suppressed(error_code) {
                println(&get_message(ERROR, error_code, p));
            }
        }
        None => {
            // Legacy code path except actual errorCode instead of EC.General.
            print_error_throwable(error_code, "java.lang.RuntimeException", message);
        }
    }
    error_code
}

/// `MP.printState(int, String[], TLCStateInfo, int)`: prints a STATE-class
/// message and returns it. Java records `(stateInfo, num)`; we record the
/// message parameters instead.
pub fn print_state(code: i32, params: &[String]) -> String {
    record(code, params);
    let message = get_message(STATE, code, params);
    if !is_suppressed(code) {
        println(&message);
    }
    message
}

/// `StatePrinter.printBackToState`: the loopback state of a liveness
/// counterexample, printed as a state (message class STATE) in -tool mode.
pub fn print_back_to_state(state_num: usize, info: &str) {
    let params = [state_num.to_string(), info.to_string()];
    if is_tool() {
        print_state(ec::TLC_BACK_TO_STATE, &params);
    } else {
        print_message(ec::TLC_BACK_TO_STATE, &params);
    }
}

/// `MP.printTLCBug(int, String[])`
pub fn print_tlc_bug(error_code: i32, params: &[String]) {
    record(error_code, params);
    if !is_suppressed(error_code) {
        println(&get_message(TLCBUG, error_code, params));
    }
}

/// The exception `Assert.fail(errorCode, parameters)` throws from
/// [`print_warning`] when warnings are elevated to errors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WarningAsError {
    pub code: i32,
    pub params: Vec<String>,
    /// `MP.getMessage(errorCode, parameters)` (NONE class).
    pub message: String,
}

/// `MP.printWarning(int, String...)`: prints a warning (if the global switch
/// is enabled and it is not a duplicate warning). Returns `Err` where Java's
/// `Assert.fail` would throw (`-Dtlc2.output.MP.warning2error` or the code was
/// registered via [`add_tlc_messages_as_errors`]).
pub fn print_warning(error_code: i32, params: &[String]) -> Result<(), WarningAsError> {
    if WARNING2ERROR.load(Ordering::SeqCst) || is_tlc_message_as_error(error_code) {
        return Err(WarningAsError {
            code: error_code,
            params: params.to_vec(),
            message: get_message_rec(error_code, params),
        });
    }
    record(error_code, params);
    // only print warnings if the global warning switch was enabled
    if is_warn() {
        // construct the message
        let message = get_message(WARNING, error_code, params);
        // if the message has not been printed
        let fresh = lock(&WARNING_HISTORY)
            .get_or_insert_with(HashSet::new)
            .insert(message.clone());
        if fresh && !is_suppressed(error_code) {
            println(&message);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    // Tests that touch process-wide switches serialize on this lock.
    static GLOBAL: Mutex<()> = Mutex::new(());

    fn s(v: &[&str]) -> Vec<String> {
        v.iter().map(|x| x.to_string()).collect()
    }

    #[test]
    fn replace_string_basic() {
        let mut b = String::from("[%1%][%2%] %1%");
        replace_string(&mut b, &s(&["a", "b"]));
        assert_eq!(b, "[a][b] a");
        // %1% must not match inside %10%
        let mut b = String::from("%10%-%1%");
        replace_string(&mut b, &s(&["x"]));
        assert_eq!(b, "%10%-x");
        // parameter introducing a later placeholder is substituted (Java semantics)
        let mut b = String::from("%1%");
        replace_string(&mut b, &s(&["<%2%>", "y"]));
        assert_eq!(b, "<y>");
        // self-referencing parameter does not loop
        let mut b = String::from("%1% %1%");
        replace_string(&mut b, &s(&["%1%"]));
        assert_eq!(b, "%1% %1%");
    }

    #[test]
    fn message_prefixes() {
        let _g = lock(&GLOBAL);
        set_tool(false);
        assert_eq!(get_message(NONE, ec::UNIT_TEST, &s(&["a", "b"])), "[a][b]");
        assert_eq!(
            get_message(ERROR, ec::UNIT_TEST, &s(&["a", "b"])),
            "Error: [a][b]"
        );
        assert_eq!(
            get_message(TLCBUG, ec::UNIT_TEST, &s(&["a", "b"])),
            "TLC Bug: [a][b]"
        );
        assert_eq!(
            get_message(STATE, ec::TLC_STATE_PRINT1, &s(&["1", "x = 1"])),
            "State 1:\nx = 1"
        );
        assert_eq!(
            get_message(ERROR, 424242, &[]),
            "Error: Wrong invocation of TLC error printer. Error code not found."
        );
        assert_eq!(get_message(NONE, ec::GENERAL, &s(&["a", "b", "c"])), "abc");
        assert_eq!(
            get_message(ERROR, ec::TLC_DEADLOCK_REACHED, &[]),
            "Error: Deadlock reached."
        );
    }

    #[test]
    fn tool_mode_wrapping() {
        let _g = lock(&GLOBAL);
        set_tool(true);
        let m = get_message(ERROR, ec::TLC_DEADLOCK_REACHED, &[]);
        let m2 = get_message_tool(ERROR, ec::TLC_DEADLOCK_REACHED, &[], false);
        let bts = get_message(NONE, ec::TLC_BACK_TO_STATE, &s(&["3"]));
        set_tool(false);
        assert_eq!(
            m,
            "@!@!@STARTMSG 2114:1 @!@!@\nDeadlock reached.\n@!@!@ENDMSG 2114 @!@!@"
        );
        assert_eq!(m2, "Error: Deadlock reached.\n--End Error.");
        assert!(bts.contains("3: Back to state\n"));
        assert_eq!(
            get_message(NONE, ec::TLC_BACK_TO_STATE, &s(&["3"])),
            "Back to state 3\n"
        );
    }

    #[test]
    fn temporal_property_list() {
        assert_eq!(
            get_message0(NONE, ec::TLC_TEMPORAL_PROPERTY_VIOLATED, &s(&["A"])),
            "Temporal property A was violated.\n"
        );
        assert_eq!(
            get_message0(NONE, ec::TLC_TEMPORAL_PROPERTY_VIOLATED, &s(&["A", "B"])),
            "Temporal properties A and B were violated.\n"
        );
        assert_eq!(
            get_message0(
                NONE,
                ec::TLC_TEMPORAL_PROPERTY_VIOLATED,
                &s(&["A", "B", "C"])
            ),
            "Temporal properties A, B, and C were violated.\n"
        );
    }

    #[test]
    fn config_messages() {
        assert_eq!(
            get_message0(NONE, ec::CFG_MISSING_ID, &s(&["3", "INIT"])),
            "TLC found an error in the configuration file at line 3\nThe keyword INIT was not followed by an identifier."
        );
        assert_eq!(
            get_message0(NONE, ec::CFG_GENERAL, &s(&["7"])),
            "TLC found an error in the configuration file at line 7\n"
        );
    }

    #[test]
    fn mode_mc_banner() {
        let p = s(&[
            "1",
            "",
            "8",
            "Mac OS X",
            "14.0",
            "aarch64",
            "Oracle",
            "17",
            "x86",
            "1024",
            "2048",
            "42",
            "3",
            "",
            "MSBDiskFPSet",
            "DiskStateQueue",
        ]);
        assert_eq!(
            get_message0(NONE, ec::TLC_MODE_MC, &p),
            "Running breadth-first search Model-Checking with fp 3 and seed 42 with 1 worker on 8 cores with 1024MB heap and 2048MB offheap memory (Mac OS X 14.0 aarch64, Oracle 17 x86, MSBDiskFPSet, DiskStateQueue)."
        );
    }

    #[test]
    fn timestamps() {
        set_thread_fixed_now(Some("2020-01-01 00:00:00"));
        assert_eq!(
            get_message0(NONE, ec::TLC_STARTING, &[]),
            "Starting... (2020-01-01 00:00:00)"
        );
        assert_eq!(
            get_message0(NONE, ec::TLC_PROGRESS_STATS, &s(&["1", "2", "3", "4"])),
            "Progress(1) at 2020-01-01 00:00:00: 2 states generated, 3 distinct states found, 4 states left on queue."
        );
        set_thread_fixed_now(None);
        assert_eq!(format_utc_timestamp(0), "1970-01-01 00:00:00");
        assert_eq!(format_utc_timestamp(1_700_000_000), "2023-11-14 22:13:20");
        assert_eq!(format_utc_timestamp(951_782_400), "2000-02-29 00:00:00");
        let n = now();
        assert_eq!(n.len(), 19, "{}", n);
    }

    #[test]
    fn number_format() {
        assert_eq!(format(0), "0");
        assert_eq!(format(999), "999");
        assert_eq!(format(1000), "1,000");
        assert_eq!(format(1234567), "1,234,567");
        assert_eq!(format(-1234), "-1,234");
    }

    #[test]
    fn printing_and_recording() {
        let _g = lock(&GLOBAL);
        set_tool(false);
        reset_warning_history();
        let r = Recorder::new_arc();
        set_thread_recorder(r.clone());
        begin_capture();
        print_message(ec::TLC_SANY_START, &[]);
        assert_eq!(
            print_error(ec::TLC_DEADLOCK_REACHED, &[]),
            ec::TLC_DEADLOCK_REACHED
        );
        print_warning(ec::TLC_FEATURE_UNSUPPORTED, &s(&["w1"])).unwrap();
        print_warning(ec::TLC_FEATURE_UNSUPPORTED, &s(&["w1"])).unwrap();
        print_warning(ec::TLC_FEATURE_UNSUPPORTED, &s(&["w1"])).unwrap();
        print_tlc_bug(ec::TLC_BUG, &s(&["x"]));
        let out = end_capture();
        unsubscribe_thread_recorder(&r);
        reset_warning_history();
        // The second identical warning lacks the "-nowarning" suffix and is
        // therefore not a duplicate (faithful to Java); the third is.
        assert_eq!(
            out,
            "Starting SANY...\nError: Deadlock reached.\n\
Warning: w1\n(Use the -nowarning option to disable this warning.)\n\
Warning: w1\n\
TLC Bug: This is probably a TLC bug(x).\n"
        );
        assert!(r.recorded(ec::TLC_SANY_START));
        assert!(r.recorded(ec::TLC_DEADLOCK_REACHED));
        assert_eq!(r.get_records(ec::TLC_FEATURE_UNSUPPORTED).len(), 3);
        assert!(r.recorded_with_string_values(ec::TLC_BUG, &["x"]));
        assert!(!r.recorded_with_string_values(ec::TLC_BUG, &["y"]));
        assert!(r.recorded_with_sub_string_value(ec::TLC_FEATURE_UNSUPPORTED, "w"));
        assert!(!r.recorded(ec::TLC_FINISHED));
    }

    #[test]
    fn suppression_and_messages_as_errors() {
        let _g = lock(&GLOBAL);
        reset_message_control();
        add_tlc_suppressed(&[ec::TLC_SANY_END]);
        add_tlc_messages_as_errors(&[ec::TLC_FEATURE_UNSUPPORTED_LIVENESS_SYMMETRY]);
        begin_capture();
        print_message(ec::TLC_SANY_END, &[]);
        let err = print_warning(ec::TLC_FEATURE_UNSUPPORTED_LIVENESS_SYMMETRY, &[]).unwrap_err();
        let out = end_capture();
        reset_message_control();
        assert_eq!(out, "");
        assert_eq!(err.code, ec::TLC_FEATURE_UNSUPPORTED_LIVENESS_SYMMETRY);
        assert!(err.message.starts_with("Declaring symmetry"));
    }

    #[test]
    fn general_msg() {
        assert_eq!(
            ec_general_msg("computing init", "java.lang.RuntimeException", Some("boom")),
            "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nThe error occurred when TLC was computing init.\nThe exception was a java.lang.RuntimeException\n: boom"
        );
    }
}

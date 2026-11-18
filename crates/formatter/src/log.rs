//! The formatter's `java.util.logging` output: records at INFO and above
//! (the default `ConsoleHandler` level) are written to stderr in the
//! `SimpleFormatter` format
//! `Nov 18, 2026 4:24:01 AM formatter.Main mainWrapper\nSEVERE: message\n`;
//! the `formatter` logger's level is set by `-v`.

use std::sync::atomic::{AtomicI32, Ordering};

/// `java.util.logging.Level` values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    Fine = 500,
    Info = 800,
    Warning = 900,
    Severe = 1000,
}

impl Level {
    fn name(self) -> &'static str {
        match self {
            Level::Fine => "FINE",
            Level::Info => "INFO",
            Level::Warning => "WARNING",
            Level::Severe => "SEVERE",
        }
    }
}

/// Level of the `formatter` logger (unset: inherits the root logger's INFO).
static LOGGER_LEVEL: AtomicI32 = AtomicI32::new(Level::Info as i32);

pub fn set_level(l: Level) {
    LOGGER_LEVEL.store(l as i32, Ordering::Relaxed);
}

/// Log `msg` from `source` ("class method").
pub fn log(level: Level, source: &str, msg: &str) {
    if (level as i32) < LOGGER_LEVEL.load(Ordering::Relaxed) || (level as i32) < Level::Info as i32
    {
        return;
    }
    eprint!("{} {}\n{}: {}\n", timestamp(), source, level.name(), msg);
}

/// `%1$tb %1$td, %1$tY %1$tl:%1$tM:%1$tS %1$Tp` in local time.
fn timestamp() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    let (y, mo, d, h, mi, s) = local_time(secs);
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let h12 = if h % 12 == 0 { 12 } else { h % 12 };
    format!(
        "{} {:02}, {} {}:{:02}:{:02} {}",
        MONTHS[(mo - 1) as usize],
        d,
        y,
        h12,
        mi,
        s,
        if h < 12 { "AM" } else { "PM" }
    )
}

#[cfg(unix)]
fn local_time(secs: i64) -> (i32, i32, i32, i32, i32, i32) {
    // `struct tm` starts with nine ints on glibc, musl and the BSDs.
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
        fn localtime_r(t: *const i64, out: *mut Tm) -> *mut Tm;
    }
    let mut tm = Tm {
        tm_sec: 0,
        tm_min: 0,
        tm_hour: 0,
        tm_mday: 1,
        tm_mon: 0,
        tm_year: 70,
        tm_wday: 0,
        tm_yday: 0,
        tm_isdst: 0,
        tm_gmtoff: 0,
        tm_zone: std::ptr::null(),
    };
    // SAFETY: both pointers are valid for the call; time_t is 64 bit on the
    // supported unix targets.
    unsafe {
        localtime_r(&secs, &mut tm);
    }
    (
        tm.tm_year + 1900,
        tm.tm_mon + 1,
        tm.tm_mday,
        tm.tm_hour,
        tm.tm_min,
        tm.tm_sec,
    )
}

#[cfg(not(unix))]
fn local_time(secs: i64) -> (i32, i32, i32, i32, i32, i32) {
    let days = secs.div_euclid(86400);
    let rem = secs.rem_euclid(86400);
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    (
        y as i32,
        m as i32,
        d as i32,
        (rem / 3600) as i32,
        ((rem % 3600) / 60) as i32,
        (rem % 60) as i32,
    )
}

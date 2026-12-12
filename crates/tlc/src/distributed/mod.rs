//! Distributed TLC: a port of `tlc2.tool.distributed` (`TLCServer`,
//! `DistributedFPSetTLCServer`, `TLCServerThread`, `TLCWorker`,
//! `TLCWorkerSmartProxy`, `TLCApp`, `TLCTimerTask`, `fp.*` and `selector.*`).
//!
//! Java connects the server, its workers and the distributed fingerprint
//! sets with RMI. The port replaces RMI by its own small TCP protocol
//! ([`wire`]); it does not interoperate with Java's processes. Everything
//! else (the messages of all processes, the statistics, error traces and the
//! system properties) follows Java. Entry points (subcommands of the `tlc`
//! binary, named after the Java classes):
//!
//! * `tlc TLCServer [options] Spec` (`tlc2.tool.distributed.TLCServer`)
//! * `tlc TLCWorker host` (`tlc2.tool.distributed.TLCWorker`)
//! * `tlc DistributedFPSet host` (`tlc2.tool.distributed.fp.DistributedFPSet`)
//! * `tlc TLCWorkerAndFPSet host` (`tlc2.tool.distributed.fp.TLCWorkerAndFPSet`)
//!
//! Java system properties are read from environment variables of the same
//! name (e.g. `tlc2.tool.distributed.TLCServer.port`).

pub mod app;
pub mod fp;
pub mod selector;
pub mod server;
pub mod wire;
pub mod worker;

use std::sync::atomic::AtomicU16;
use std::sync::Mutex;

/// The subcommand names (Java class names, short and fully qualified).
pub fn dispatch(args: &[String]) -> Option<i32> {
    let first = args.first()?.as_str();
    let rest = &args[1..];
    let class = first.rsplit('.').next().unwrap_or(first);
    let qualified = first.contains('.');
    let ok = |fq: &str| !qualified || first == fq;
    match class {
        "TLCServer" if ok("tlc2.tool.distributed.TLCServer") => Some(server::main(rest)),
        "TLCWorker" if ok("tlc2.tool.distributed.TLCWorker") => Some(worker::main(rest)),
        "DistributedFPSet" if ok("tlc2.tool.distributed.fp.DistributedFPSet") => {
            Some(fp::distributed_fpset_main(rest))
        }
        "TLCWorkerAndFPSet" if ok("tlc2.tool.distributed.fp.TLCWorkerAndFPSet") => {
            Some(worker::worker_and_fpset_main(rest))
        }
        _ => None,
    }
}

// ------------------------------------------------------------ properties

/// `System.getProperty(name)` (an environment variable of the same name).
pub fn prop(name: &str) -> Option<String> {
    crate::checkpoint::system_property(name)
}

/// `Integer.getInteger(name, default)`.
pub fn prop_int(name: &str, default: i64) -> i64 {
    prop(name)
        .and_then(|v| v.trim().parse::<i32>().ok())
        .map(|v| v as i64)
        .unwrap_or(default)
}

/// `Boolean.getBoolean(name)`.
pub fn prop_bool(name: &str) -> bool {
    prop(name).is_some_and(|v| v.eq_ignore_ascii_case("true"))
}

const SERVER: &str = "tlc2.tool.distributed.TLCServer";

static PORT_OVERRIDE: Mutex<Option<u16>> = Mutex::new(None);
static BIND_OVERRIDE: Mutex<Option<String>> = Mutex::new(None);

/// The port the server listens on most recently (useful with port 0).
pub static BOUND_PORT: AtomicU16 = AtomicU16::new(0);

/// `TLCServer.Port`: `tlc2.tool.distributed.TLCServer.port` (default 10997).
pub fn port() -> u16 {
    if let Some(p) = *PORT_OVERRIDE.lock().unwrap() {
        return p;
    }
    prop_int(&format!("{}.port", SERVER), 10997) as u16
}

/// Set the server port of this process (0: any free port; see
/// [`BOUND_PORT`]). `None` restores the system property.
pub fn set_port(p: Option<u16>) {
    *PORT_OVERRIDE.lock().unwrap() = p;
}

/// The address the server and the fingerprint-set servers bind to:
/// `TLC_DISTRIBUTED_BIND` (not a Java setting; default all interfaces).
pub fn bind_addr() -> String {
    if let Some(a) = BIND_OVERRIDE.lock().unwrap().clone() {
        return a;
    }
    std::env::var("TLC_DISTRIBUTED_BIND").unwrap_or_else(|_| "0.0.0.0".into())
}

/// Set the bind address of this process (`None`: `TLC_DISTRIBUTED_BIND`).
pub fn set_bind_addr(a: Option<&str>) {
    *BIND_OVERRIDE.lock().unwrap() = a.map(str::to_string);
}

/// `InetAddress.getLocalHost().getHostName()`.
pub fn hostname() -> String {
    #[cfg(unix)]
    {
        extern "C" {
            fn gethostname(name: *mut std::os::raw::c_char, len: usize) -> i32;
        }
        let mut buf = [0u8; 256];
        // SAFETY: the buffer is valid for its length; gethostname writes a
        // NUL-terminated name (truncated if too long).
        let r = unsafe { gethostname(buf.as_mut_ptr() as *mut std::os::raw::c_char, buf.len()) };
        if r == 0 {
            let n = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
            let s = String::from_utf8_lossy(&buf[..n]).into_owned();
            if !s.is_empty() {
                return s;
            }
        }
    }
    std::env::var("COMPUTERNAME")
        .or_else(|_| std::env::var("HOSTNAME"))
        .unwrap_or_else(|_| "localhost".into())
}

/// The address other processes use to reach a socket bound to `bound`:
/// `java.rmi.server.hostname` if set, the bound address unless it is the
/// wildcard address, else this host's name.
pub fn advertised_host(bound: &std::net::SocketAddr) -> String {
    if let Some(h) = prop("java.rmi.server.hostname") {
        return h;
    }
    if !bound.ip().is_unspecified() {
        return bound.ip().to_string();
    }
    hostname()
}

// ------------------------------------------------------------ formatting

/// Group the integer digits with commas (`DecimalFormat` grouping).
fn group(int: &str) -> String {
    let mut out = String::new();
    let n = int.len();
    for (i, c) in int.chars().enumerate() {
        if i > 0 && (n - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// `new DecimalFormat("###,###.###").format(d)` (HALF_EVEN, up to three
/// fraction digits).
pub fn decimal_format(d: f64) -> String {
    if d.is_nan() {
        return "NaN".into();
    }
    if d.is_infinite() {
        return if d > 0.0 { "∞".into() } else { "-∞".into() };
    }
    let s = format!("{:.3}", d.abs());
    let (int, frac) = s.split_once('.').unwrap_or((&s, ""));
    let frac = frac.trim_end_matches('0');
    let mut out = String::new();
    if d < 0.0 && (int != "0" || !frac.is_empty()) {
        out.push('-');
    }
    out.push_str(&group(int));
    if !frac.is_empty() {
        out.push('.');
        out.push_str(frac);
    }
    out
}

/// `String.format("%1$,.2f", d)`.
pub fn format_2f_grouped(d: f64) -> String {
    if !d.is_finite() {
        return if d.is_nan() {
            "NaN".into()
        } else if d > 0.0 {
            "Infinity".into()
        } else {
            "-Infinity".into()
        };
    }
    let s = format!("{:.2}", d.abs());
    let (int, frac) = s.split_once('.').unwrap_or((&s, "00"));
    format!("{}{}.{}", if d < 0.0 { "-" } else { "" }, group(int), frac)
}

/// Milliseconds since the epoch (`System.currentTimeMillis()`).
pub fn now_millis() -> i64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

/// Thread-name prefix of the server's and workers' threads
/// (`TLCServer.THREAD_NAME_PREFIX`).
pub const THREAD_NAME_PREFIX: &str = "TLCWorkerThread-";

/// Stack size of the threads that evaluate the spec (deep recursion).
pub(crate) const EVAL_STACK: usize = crate::stack::EVAL_STACK;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formats() {
        assert_eq!(decimal_format(1234.5678), "1,234.568");
        assert_eq!(decimal_format(1.0), "1");
        assert_eq!(decimal_format(0.5), "0.5");
        assert_eq!(format_2f_grouped(1234.567), "1,234.57");
        assert_eq!(format_2f_grouped(0.5), "0.50");
        assert_eq!(group("1234567"), "1,234,567");
    }

    #[test]
    fn dispatch_names() {
        assert!(dispatch(&["Spec".to_string()]).is_none());
        assert!(dispatch(&["x.TLCServer".to_string()]).is_none());
    }
}

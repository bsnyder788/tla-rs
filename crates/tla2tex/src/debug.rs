//! Port of `tla2tex.Debug` (error reporting part).

use crate::error::{throw, Thrown};
use crate::misc::float_to_string;

/// `ToolIO.out.println`.
pub fn println(s: &str) {
    use std::io::Write;
    let out = std::io::stdout();
    let mut l = out.lock();
    let _ = writeln!(l, "{}", crate::jstr::encode_out(s));
    let _ = l.flush();
}

/// `Debug.ReportError`: prints the message block and throws
/// `TLA2TexException`.
pub fn report_error(msg: &str) -> ! {
    println("");
    println("TLATeX unrecoverable error:");
    println("");
    println(&format!(" -- {}.", msg));
    println("");
    throw(Thrown::Tla2Tex(format!(
        "TLATeX unrecoverable error: -- {}.",
        msg
    )))
}

/// `Debug.ReportBug`: prints the message block and throws `java.lang.Error`.
pub fn report_bug(msg: &str) -> ! {
    println("");
    println("You have discovered a bug in TLATeX.");
    println("Send the following information and the");
    println("input file to the current maintainer(s).");
    println("");
    println(&format!(" -- {}.", msg));
    println("");
    throw(Thrown::Bug)
}

pub fn assert(val: bool) {
    if !val {
        report_bug("Assertion failure");
    }
}

pub fn assert_msg(val: bool, msg: &str) {
    if !val {
        report_bug(&format!("Failure of assertion: {}", msg));
    }
}

/// `Debug.now()`.
pub fn now() -> i64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

/// `Debug.printElapsedTime`.
pub fn print_elapsed_time(start: i64, msg: &str) {
    let diff = now() - start;
    println(&format!(
        "{} {} seconds",
        msg,
        float_to_string(diff as f32 / 1000.0, 2)
    ));
}

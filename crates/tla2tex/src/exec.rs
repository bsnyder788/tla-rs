//! Port of `tla2tex.ExecuteCommand` / `GobbleOutput`.

use std::process::{Command, Stdio};

use crate::debug::report_error;
use crate::params::Params;

/// `ExecuteCommand.executeCommand`: run `cmd` (split on whitespace like
/// `Runtime.exec(String)`), discarding its output.  As in Java, only a
/// failure to start the process is an error; the exit status is ignored
/// (Java only rejects negative codes, which Unix never produces).
pub fn execute_command(cmd: &str, p: &Params) {
    let parts: Vec<&str> = cmd
        .split([' ', '\t', '\n', '\r', '\u{c}'])
        .filter(|s| !s.is_empty())
        .collect();
    if parts.is_empty() {
        report_error(&format!(
            "Trying to run the command `{}' produced the following error\n    Empty command",
            cmd
        ));
    }
    let mut c = Command::new(parts[0]);
    c.args(&parts[1..])
        .stdin(Stdio::inherit())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    let in_dir = if p.meta_dir.is_empty() {
        String::new()
    } else {
        c.current_dir(&p.meta_dir);
        format!(" (in directory \"{}\")", p.meta_dir)
    };
    match c.status() {
        Ok(_) => {}
        Err(e) => {
            let errno = e.raw_os_error().unwrap_or(0);
            let text = e.to_string();
            let desc = match text.rfind(" (os error ") {
                Some(i) => text[..i].to_string(),
                None => text,
            };
            report_error(&format!(
                "Trying to run the command `{}' produced the following error\n    Cannot run program \"{}\"{}: Exec failed, error: {} ({}) ",
                cmd, parts[0], in_dir, errno, desc
            ));
        }
    }
}

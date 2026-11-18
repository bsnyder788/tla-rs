//! `formatter.Main`: the command line of the formatter
//! (`java -cp tla2tools.jar formatter.Main [OPTIONS] <FILE> [OUTFILE]`).

use crate::config::{FormatConfig, DEFAULT_INDENT_SIZE, DEFAULT_LINE_WIDTH};
use crate::format::{absolute, FormatError, TlaPlusFormatter};
use crate::log::{log, set_level, Level};
use std::io::Write;
use std::path::Path;

const SRC: &str = "formatter.Main mainWrapper";

/// An exception escaping `mainWrapper` (the JVM prints it and exits with 1).
#[derive(Debug, Clone)]
pub struct Uncaught {
    pub class: String,
    pub message: String,
    pub frames: Vec<&'static str>,
}

impl Uncaught {
    /// What the JVM prints for an uncaught exception in `main`.
    pub fn report(&self) -> String {
        let mut s = format!(
            "Exception in thread \"main\" {}: {}\n",
            self.class, self.message
        );
        for f in &self.frames {
            s.push_str("\tat ");
            s.push_str(f);
            s.push('\n');
        }
        s
    }
}

fn print_help(e: &mut dyn Write) {
    let _ = e.write_all(
        b"usage: java -cp tla2tools.jar formatter.Main [OPTIONS] <FILE> [OUTFILE]\n\
A TLA+ formatter. Use it to reformat your specs.\n\
\n\
Options:\n\
\x20 -i, --indent <N>             Set the number of spaces for indentation (default: 4)\n\
\x20 -w, --width <N>              Set the target line width for formatting (default: 80)\n\
\x20 -v, --verbosity <LEVEL>      Set the verbosity level (ERROR, WARN, *INFO, DEBUG)\n\
\x20     --skip-ast-verification  Skip AST verification after formatting (not recommended,\n\
\x20                              verification is enabled by default)\n\
\x20 -h, --help                   Show this help message and exit\n\
\n\
Please contribute feedback or get the latest release from https://github.com/FedericoPonzi/tlaplus-formatter\n",
    );
}

/// `setLogLevel`.
fn set_log_level(s: &str) -> Result<(), ()> {
    let l = match s.to_uppercase().as_str() {
        "ERROR" => Level::Severe,
        "WARN" => Level::Warning,
        "INFO" => Level::Info,
        "DEBUG" => Level::Fine,
        _ => return Err(()),
    };
    set_level(l);
    Ok(())
}

/// Java `Integer.parseInt`.
fn parse_int(s: &str) -> Option<i32> {
    let b = s.as_bytes();
    if b.is_empty() {
        return None;
    }
    let digits = if b[0] == b'+' || b[0] == b'-' {
        &s[1..]
    } else {
        s
    };
    if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    s.parse::<i32>().ok()
}

/// The stack frames of an exception thrown by SANY (`SANYWrapper.load`).
fn sany_frames(e: &FormatError) -> Vec<&'static str> {
    let (inner, verify) = match e {
        FormatError::Verify(i) => (&**i, true),
        e => (e, false),
    };
    let mut v = vec![match inner {
        FormatError::Semantic(_) => "formatter.SANYWrapper.ThrowOnError(SANYWrapper.java:101)",
        FormatError::Sany(_) => "formatter.SANYWrapper.ThrowOnError(SANYWrapper.java:105)",
        _ => "formatter.SANYWrapper.ThrowOnError(SANYWrapper.java:97)",
    }];
    v.push("formatter.SANYWrapper.loadSpecObject(SANYWrapper.java:84)");
    v.push("formatter.SANYWrapper.load(SANYWrapper.java:42)");
    if verify {
        v.push("formatter.TLAPlusFormatter.verifyAstPreservation(TLAPlusFormatter.java:95)");
        v.push("formatter.TLAPlusFormatter.format(TLAPlusFormatter.java:82)");
        v.push("formatter.TLAPlusFormatter.<init>(TLAPlusFormatter.java:42)");
    } else {
        v.push("formatter.TLAPlusFormatter.<init>(TLAPlusFormatter.java:39)");
    }
    v.push("formatter.Main.mainWrapper(Main.java:136)");
    v.push("formatter.Main.main(Main.java:164)");
    v
}

fn missing(arg: &str, err: &mut dyn Write) -> i32 {
    log(
        Level::Severe,
        SRC,
        &format!(
            "Error parsing command line arguments: Missing argument for option: {}",
            arg
        ),
    );
    print_help(err);
    1
}

/// `Main.mainWrapper` with the process's stdout and stderr.
pub fn main_wrapper(args: &[String]) -> Result<i32, Uncaught> {
    let mut out = std::io::stdout();
    let mut err = std::io::stderr();
    main_wrapper_io(args, &mut out, &mut err)
}

/// `Main.mainWrapper`: the exit code, or the exception that escapes it.
/// `out`/`err` are `System.out`/`System.err` (log records always go to the
/// process's stderr, like the console handler of java.util.logging).
pub fn main_wrapper_io(
    args: &[String],
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Result<i32, Uncaught> {
    let mut verbosity: Option<String> = None;
    let mut width: Option<String> = None;
    let mut indent: Option<String> = None;
    let mut skip_verification = false;
    let mut positional: Vec<String> = vec![];
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "-v" | "--verbosity" => {
                if i + 1 >= args.len() {
                    return Ok(missing(a, err));
                }
                i += 1;
                verbosity = Some(args[i].clone());
            }
            "-w" | "--width" => {
                if i + 1 >= args.len() {
                    return Ok(missing(a, err));
                }
                i += 1;
                width = Some(args[i].clone());
            }
            "-i" | "--indent" => {
                if i + 1 >= args.len() {
                    return Ok(missing(a, err));
                }
                i += 1;
                indent = Some(args[i].clone());
            }
            "--skip-ast-verification" => skip_verification = true,
            "-h" | "--help" => {
                print_help(err);
                return Ok(0);
            }
            _ if a.starts_with('-') => {
                log(
                    Level::Severe,
                    SRC,
                    &format!(
                        "Error parsing command line arguments: Unrecognized option: {}",
                        a
                    ),
                );
                print_help(err);
                return Ok(1);
            }
            _ => positional.push(a.to_string()),
        }
        i += 1;
    }

    let _ = set_log_level("INFO");
    if let Some(v) = &verbosity {
        let up = v.to_uppercase();
        if set_log_level(&up).is_err() {
            log(Level::Severe, SRC, &format!("Invalid log level: {}", up));
            print_help(err);
            return Ok(1);
        }
    }
    let mut line_width = DEFAULT_LINE_WIDTH;
    let mut indent_size = DEFAULT_INDENT_SIZE;
    if let Some(w) = &width {
        match parse_int(w) {
            Some(v) => line_width = v,
            None => {
                log(Level::Severe, SRC, &format!("Invalid line width: {}", w));
                print_help(err);
                return Ok(1);
            }
        }
    }
    if let Some(s) = &indent {
        match parse_int(s) {
            Some(v) => indent_size = v,
            None => {
                log(Level::Severe, SRC, &format!("Invalid indent size: {}", s));
                print_help(err);
                return Ok(1);
            }
        }
    }
    if positional.is_empty() || positional.len() > 2 {
        log(
            Level::Severe,
            SRC,
            "Please provide one or two file paths (input and optionally output) as arguments.",
        );
        print_help(err);
        return Ok(1);
    }
    let input = Path::new(&positional[0]);
    if !input.exists() {
        log(
            Level::Severe,
            SRC,
            &format!("Input file does not exist: {}", absolute(input).display()),
        );
        return Ok(1);
    }
    let config = match FormatConfig::new(line_width, indent_size) {
        Ok(c) => c,
        Err(m) => {
            let line = if line_width <= 0 { 28 } else { 31 };
            return Err(Uncaught {
                class: "java.lang.IllegalArgumentException".into(),
                message: m,
                frames: vec![
                    if line == 28 {
                        "formatter.FormatConfig.<init>(FormatConfig.java:28)"
                    } else {
                        "formatter.FormatConfig.<init>(FormatConfig.java:31)"
                    },
                    "formatter.Main.mainWrapper(Main.java:132)",
                    "formatter.Main.main(Main.java:164)",
                ],
            });
        }
    };
    let f = match TlaPlusFormatter::from_file(input, &config, !skip_verification) {
        Ok(f) => f,
        Err(FormatError::AstVerification(r)) => {
            let original = std::fs::read(input).unwrap_or_default();
            let _ = out.write_all(&original);
            let _ = out.flush();
            let _ = write!(
                err,
                "AST verification failed after formatting.\n{}\nThis is a bug in the formatter. Please report it at:\n  https://github.com/FedericoPonzi/tlaplus-formatter/issues\n",
                r.format_diagnostic()
            );
            return Ok(1);
        }
        Err(e @ (FormatError::Io(_) | FormatError::Frontend(_))) => {
            log(
                Level::Severe,
                SRC,
                &format!(
                    "An error occurred while processing the file: {}",
                    e.message()
                ),
            );
            return Ok(1);
        }
        Err(e) => {
            return Err(Uncaught {
                class: e.class_name().into(),
                message: e.message(),
                frames: sany_frames(&e),
            })
        }
    };
    let output = f.output();
    if positional.len() == 2 {
        let out = Path::new(&positional[1]);
        if let Err(e) = std::fs::write(out, output) {
            // Files.writeString: NoSuchFileException / AccessDeniedException
            // carry the path as their message.
            let msg = match e.kind() {
                std::io::ErrorKind::NotFound | std::io::ErrorKind::PermissionDenied => {
                    positional[1].clone()
                }
                _ => e.to_string(),
            };
            log(
                Level::Severe,
                SRC,
                &format!("An error occurred while processing the file: {}", msg),
            );
            return Ok(1);
        }
        log(
            Level::Info,
            SRC,
            &format!("Formatted output written to: {}", absolute(out).display()),
        );
    } else {
        let _ = out.write_all(output.as_bytes());
        let _ = out.write_all(b"\n");
        let _ = out.flush();
    }
    Ok(0)
}

/// `Main.main`: run, print an escaping exception like the JVM, and return
/// the exit code.
pub fn main_with_args(args: &[String]) -> i32 {
    match main_wrapper(args) {
        Ok(c) => c,
        Err(u) => {
            eprint!("{}", u.report());
            1
        }
    }
}

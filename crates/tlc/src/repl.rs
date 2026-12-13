//! Port of `tlc2.REPL`: the TLA+ read-eval-print loop
//! (`tlc tlc2.REPL` / `tlc REPL`).
//!
//! Every input line is evaluated the way Java does it: the expression is
//! written as the definition `replvalue == <expr>` into a temporary module
//! `tlarepl` that extends the standard modules, the module is processed
//! like a TLC spec (SANY, then `SpecProcessor`; all of their output is
//! swallowed, as Java runs them in `ToolIO.TOOL` mode) and the body of
//! `replvalue` is evaluated. The value is printed with `toString`;
//! `Print`/`PrintT` output goes to the REPL (`TLC.OUTPUT`) and errors are
//! reported as `Error evaluating expression: '<expr>'` plus the exception.
//!
//! Java reads the lines with jline 3.25. When stdin/stdout are not a
//! terminal jline falls back to a "dumb" terminal (and logs a warning on
//! stderr); [`LineReader`] ports what that terminal and jline's
//! `LineReaderImpl`/`DefaultExpander`/`DefaultHistory` observably do:
//! the prompt is printed, input is not echoed, `\r` and `\n` both end a
//! line, `^G` beeps (`\a`) instead of being inserted, every other
//! character is inserted, history expansion (`!!`, `!n`, `!-n`, `!str`,
//! `!?str?`, `!$`, `!#`, `^old^new`) is applied, and accepted lines are
//! appended to the persistent history `~/.tlaplus/history.repl`
//! (`<epoch-millis>:<escaped line>`, shared with the Java REPL).

use crate::driver::{self, Built, Options};
use crate::eval::{Ctx, Env, StateView};
use crate::mp;
use crate::value::EvalError;
use std::io::{IsTerminal, Read, Write};
use std::path::{Path, PathBuf};

/// `REPL.prompt`.
pub const PROMPT: &str = "(tla+) ";

/// `REPL.TEMP_DIR_PREFIX`.
pub const TEMP_DIR_PREFIX: &str = "tlarepl";

/// `REPL.REPL_SPEC_NAME`.
const REPL_SPEC_NAME: &str = "tlarepl";

/// The modules the REPL module extends (the Community Modules' "popular
/// modules" are not available, as with a plain `tla2tools.jar`).
const MODULE_EXTENDS: &str = "Reals,Sequences,Bags,FiniteSets,TLC,Randomization";

/// Writes `s` to stdout (Java's `System.out`).
fn out(s: &str) {
    let stdout = std::io::stdout();
    let mut l = stdout.lock();
    let _ = l.write_all(s.as_bytes());
    let _ = l.flush();
}

/// An exception that escapes `REPL.processInput` (neither an
/// `EvalException` nor a `TLCRuntimeException`); Java's `main` prints its
/// stack trace and the REPL ends. `error` marks a `java.lang.Error`
/// (`StackOverflowError`), which `main`'s `catch (Exception e)` does not
/// catch either: the JVM prints `Exception in thread "main" ...` and exits
/// with 1.
#[derive(Debug, Clone)]
pub struct Fatal(pub String, pub bool);

impl Fatal {
    /// The JVM's report of the exception escaping `main` (the first line;
    /// the stack trace is JVM-dependent and not reproduced).
    fn uncaught(&self) -> String {
        format!("Exception in thread \"main\" {}", self.0)
    }
}

/// The exception `processInput` catches.
enum Failure {
    /// `tlc2.tool.EvalException` with this message.
    Eval(String),
    /// `Assert.TLCRuntimeException` with these parameters (`null` or empty
    /// when `None`/empty) and message.
    Runtime(Vec<String>, Option<String>),
}

impl Failure {
    fn from_eval(e: &EvalError) -> Result<Failure, Fatal> {
        if e.is_stack_overflow() {
            // `new StackOverflowError().toString()`: no message.
            return Err(Fatal("java.lang.StackOverflowError".to_string(), true));
        }
        if !e.is_stateful() {
            return Err(Fatal(
                format!("{}: {}", e.exception_class(), crate::checker::error_text(e)),
                false,
            ));
        }
        if e.eval_exception {
            return Ok(Failure::Eval(crate::checker::error_text(e)));
        }
        let params = if e.code.is_some() {
            e.params.clone()
        } else {
            vec![]
        };
        Ok(Failure::Runtime(
            params,
            Some(crate::checker::error_text(e)),
        ))
    }

    /// `Assert.fail(code, params)`.
    fn code(code: i32, params: Vec<String>) -> Failure {
        let msg = mp::get_message(mp::NONE, code, &params);
        Failure::Runtime(params, Some(msg))
    }

    /// The text `processInput` prints for this failure.
    fn report(&self, expr: &str) -> String {
        match self {
            Failure::Eval(m) => format!(
                "Error evaluating expression: '{}'\ntlc2.tool.EvalException: {}\n",
                expr, m
            ),
            Failure::Runtime(params, _) if !params.is_empty() => format!(
                "Error evaluating expression: '{}'\n[{}]\n",
                expr,
                params.join(", ")
            ),
            Failure::Runtime(_, Some(m)) => {
                let m = java_trim(m);
                // msg.replaceFirst("\\nline [0-9]+, col [0-9]+ to line [0-9]+,
                // col [0-9]+ of module tlarepl$", "")
                let m = strip_repl_location(m);
                let m = m.replace('\n', " ");
                format!(
                    "Error evaluating expression: '{}'\n{}\n",
                    expr,
                    java_trim(&m)
                )
            }
            Failure::Runtime(_, None) => format!("Error evaluating expression: '{}'\n", expr),
        }
    }
}

/// `String.trim()`: strips the characters `<= ' '` at both ends.
fn java_trim(s: &str) -> &str {
    s.trim_matches(|c: char| c <= ' ')
}

/// `String.isBlank()` (`Character.isWhitespace` code points only).
fn java_is_blank(s: &str) -> bool {
    s.chars().all(|c| {
        matches!(c, '\t'..='\r' | '\u{1C}'..='\u{1F}')
            || (c.is_whitespace() && !matches!(c, '\u{85}' | '\u{A0}' | '\u{2007}' | '\u{202F}'))
    })
}

/// Removes a trailing `\nline L, col C to line L, col C of module tlarepl`.
fn strip_repl_location(m: &str) -> String {
    const SUFFIX: &str = " of module tlarepl";
    if let Some(head) = m.strip_suffix(SUFFIX) {
        if let Some(nl) = head.rfind('\n') {
            let loc = &head[nl + 1..];
            if is_location(loc) {
                return head[..nl].to_string();
            }
        }
    }
    m.to_string()
}

/// `line [0-9]+, col [0-9]+ to line [0-9]+, col [0-9]+`.
fn is_location(s: &str) -> bool {
    fn num<'a>(s: &'a str, prefix: &str) -> Option<&'a str> {
        let r = s.strip_prefix(prefix)?;
        let n = r.bytes().take_while(u8::is_ascii_digit).count();
        (n > 0).then(|| &r[n..])
    }
    (|| {
        let r = num(s, "line ")?;
        let r = num(r, ", col ")?;
        let r = num(r, " to line ")?;
        let r = num(r, ", col ")?;
        r.is_empty().then_some(())
    })()
    .is_some()
}

/// `tlc2.REPL`.
pub struct Repl {
    /// `replTempDir`: where the REPL module and its config are written.
    temp_dir: PathBuf,
    /// `specFile`: a spec the REPL module extends (not settable from the
    /// command line, as in Java).
    spec_file: Option<PathBuf>,
}

impl Repl {
    pub fn new(temp_dir: impl Into<PathBuf>) -> Repl {
        Repl {
            temp_dir: temp_dir.into(),
            spec_file: None,
        }
    }

    pub fn set_spec_file(&mut self, f: impl Into<PathBuf>) {
        self.spec_file = Some(f.into());
    }

    /// `REPL.processInput`: evaluates `expr` and returns its value's
    /// `toString`, or "" after printing the error (to stdout).
    pub fn process_input(&self, expr: &str) -> String {
        match self.process(expr) {
            Ok(s) => s,
            Err(Fatal(m, _)) => {
                // Not caught by processInput in Java either; callers that
                // need to stop use `process`.
                eprintln!("{}", m);
                String::new()
            }
        }
    }

    /// `processInput`, with the exceptions that escape it in Java.
    pub fn process(&self, expr: &str) -> Result<String, Fatal> {
        // There is no IdThread, TLCGlobals.mainChecker or simulator (TLCGet
        // and TLCSet behave as in distributed TLC).
        struct NoChecker(bool);
        impl Drop for NoChecker {
            fn drop(&mut self) {
                crate::modules::DISTRIBUTED.store(self.0, std::sync::atomic::Ordering::Relaxed);
            }
        }
        let _g =
            NoChecker(crate::modules::DISTRIBUTED.swap(true, std::sync::atomic::Ordering::Relaxed));
        let mut extends = MODULE_EXTENDS.to_string();
        if let Some(f) = &self.spec_file {
            let name = f
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            let name = name.strip_suffix(".tla").unwrap_or(&name).to_string();
            extends.push(',');
            extends.push_str(&name);
        }
        let tla = self.temp_dir.join(format!("{}.tla", REPL_SPEC_NAME));
        let cfg = self.temp_dir.join(format!("{}.cfg", REPL_SPEC_NAME));
        let module = format!(
            "---- MODULE tlarepl ----\nEXTENDS {}\nVARIABLE replvar\nreplinit == replvar = 0\n\
             replnext == replvar' = 0\nreplvalue == {}\n====\n",
            extends, expr
        );
        if let Err(e) = std::fs::write(&cfg, "INIT replinit\nNEXT replnext\n")
            .and_then(|_| std::fs::write(&tla, module))
        {
            // IOException: printStackTrace.
            eprintln!("java.io.IOException: {}", e);
            return Ok(String::new());
        }

        // ToolIO.setMode(ToolIO.TOOL): SANY's and TLC's messages are not
        // printed.
        mp::begin_capture();
        let built = build(&tla, self.spec_file.as_deref());
        let _ = mp::end_capture();
        let built = match built {
            Ok(b) => b,
            Err(f) => {
                out(&f.report(expr));
                return Ok(String::new());
            }
        };

        let spec = &built.model.spec;
        let Some(body) = spec
            .root_ops
            .get("replvalue")
            .and_then(|&id| spec.ops[id].body.clone())
        else {
            out(&format!("Error evaluating expression: '{}'\n", expr));
            return Ok(String::new());
        };
        // TLC.OUTPUT = replWriter (a buffered PrintWriter on System.out,
        // flushed in the `finally`, i.e. after an error message).
        mp::begin_capture();
        crate::modules::set_tlc_output(true);
        // Tool.eval(expr) evaluates in TLCState.Empty: a state whose
        // variables have no values (ENABLED works on it) and whose level is 1.
        let empty: Vec<Option<crate::value::Value>> = vec![None; spec.vars.len()];
        let ctx = Ctx::new(spec, StateView::Partial(&empty), StateView::None);
        use std::sync::atomic::Ordering::Relaxed;
        let saved = crate::eval::runtime().level.swap(1, Relaxed);
        // Tool.eval with EvalControl.Clear converts function constructors
        // over reducible domains when they are constructed (HOOK_EAGER), so
        // an error in such a body is an evaluation error and side effects
        // happen in TLC's order. `exprVal.toString()`: sets (SetEnumValue,
        // SubsetValue, SetOfFcnsValue, ...) normalize themselves and the
        // FcnLambdaValues left (KeepLazy, recursive, non-reducible domains)
        // try `toFcnRcd` while printing, so a failing comparison
        // (mixed-type elements) is an EvalException reported like an
        // evaluation error.
        let hooks = crate::eval::HOOKS.fetch_or(crate::eval::HOOK_EAGER, Relaxed);
        let r = crate::eval::eval(&ctx, &body, &Env::empty())
            .and_then(|v| v.deep_normalize())
            .and_then(|v| check_lambda_domains(&v).map(|_| v.to_string()));
        crate::eval::HOOKS.fetch_and(hooks | !crate::eval::HOOK_EAGER, Relaxed);
        crate::eval::runtime().level.store(saved, Relaxed);
        let printed = crate::modules::set_tlc_output(false);
        let _ = mp::end_capture();
        match r {
            Ok(s) => {
                out(&printed);
                Ok(s)
            }
            Err(e) => {
                let f = Failure::from_eval(&e);
                if let Ok(f) = &f {
                    out(&f.report(expr));
                }
                out(&printed);
                f.map(|_| String::new())
            }
        }
    }
}

/// `FcnLambdaValue.toString`: when the function cannot be expanded
/// (`toFcnRcd` fails, the failure is swallowed) the symbolic form prints its
/// parameter domains, whose `toString` normalizes them and throws for
/// mixed-type elements. `deep_normalize` keeps lazy functions as they are, so
/// normalize their domains here (nested values too) to raise that error.
fn check_lambda_domains(v: &crate::value::Value) -> Result<(), EvalError> {
    use crate::value::{FcnDomain, Value};
    match v {
        Value::Set(xs) | Value::Tuple(xs) => xs.iter().try_for_each(check_lambda_domains),
        Value::Record(r) => r.values.iter().try_for_each(check_lambda_domains),
        Value::Fcn(f) => {
            if let FcnDomain::Values(d) = &f.domain {
                d.iter().try_for_each(check_lambda_domains)?;
            }
            f.values.iter().try_for_each(check_lambda_domains)
        }
        Value::FcnLambda(f) => {
            let d = f.domain().deep_normalize()?;
            check_lambda_domains(&d)
        }
        _ => Ok(()),
    }
}

/// `new FastTool("tlarepl", "tlarepl", resolver)`: SANY plus
/// `SpecProcessor` (the configuration is processed too).
fn build(tla: &Path, spec_file: Option<&Path>) -> Result<Built, Failure> {
    let args = vec![tla.display().to_string(), "-noGenerateSpecTE".into()];
    let mut opts: Options =
        driver::parse_args(&args).map_err(|m| Failure::Runtime(vec![], Some(m)))?;
    if let Some(f) = spec_file.and_then(|f| f.parent()) {
        if !f.as_os_str().is_empty() {
            // The user spec must be found by the module resolver.
            opts.extra_paths.push(f.to_path_buf());
        }
    }
    driver::reset_for_tool(&opts);
    // SANY.parse: parse errors, then semantic errors
    // (specObj.parseErrors / semanticErrors.getErrors()).
    let ms = match driver::load_spec(&opts) {
        Ok(ms) => ms,
        Err(e) => {
            let fatal = e.sany_fatal.clone().unwrap_or_else(|| e.msg.clone());
            return Err(Failure::code(
                crate::ec::TLC_PARSING_FAILED,
                vec![repl_relative(&fatal, tla)],
            ));
        }
    };
    let rep = tla_front::semantic::sany_report_opts(
        &ms,
        &opts.sany_controls,
        tla_front::semantic::ReportOptions::default(),
    );
    if rep.failed {
        let errs = rep.errors.errors();
        return Err(if errs.is_empty() {
            Failure::Runtime(
                vec![],
                Some(mp::get_message(
                    mp::NONE,
                    crate::ec::TLC_PARSING_FAILED,
                    &[],
                )),
            )
        } else {
            Failure::code(crate::ec::TLC_PARSING_FAILED, errs)
        });
    }
    driver::set_const_plan(rep.const_plan.clone());
    let compiled = match driver::compile_phase(&opts) {
        Ok(c) => c,
        Err((code, params)) if code == driver::SANY_SEMANTIC_ERROR => {
            return Err(Failure::code(
                crate::ec::TLC_PARSING_FAILED,
                vec![format!("{}\n\n{}", params[0], params[1])],
            ));
        }
        Err((code, params)) => {
            let errs = tla_front::semantic::analyze(&ms);
            if errs.is_failure() {
                return Err(Failure::code(crate::ec::TLC_PARSING_FAILED, errs.errors()));
            }
            return Err(Failure::code(code, params));
        }
    };
    driver::process_phase(compiled, &opts).map_err(|(code, params)| Failure::code(code, params))
}

/// Java names the REPL module `tlarepl.tla` (relative to its resolver).
fn repl_relative(msg: &str, tla: &Path) -> String {
    msg.replace(&tla.display().to_string(), "tlarepl.tla")
}

// ---------------------------------------------------------------------------
// jline: history
// ---------------------------------------------------------------------------

/// `DefaultHistory.DEFAULT_HISTORY_SIZE`.
const HISTORY_SIZE: usize = 500;
/// `DefaultHistory.DEFAULT_HISTORY_FILE_SIZE`.
const HISTORY_FILE_SIZE: usize = 10_000;

#[derive(Clone, Debug)]
struct Entry {
    index: usize,
    time: i64,
    line: Vec<u16>,
}

/// `org.jline.reader.impl.history.DefaultHistory` with jline's default
/// options (`HISTORY_IGNORE_SPACE`, `HISTORY_IGNORE_DUPS`,
/// `HISTORY_REDUCE_BLANKS`, `HISTORY_INCREMENTAL`, `HISTORY_TIMESTAMPED`).
/// Lines are UTF-16, like Java strings.
pub struct History {
    path: Option<PathBuf>,
    items: std::collections::VecDeque<Entry>,
    offset: usize,
    index: usize,
    last_loaded: usize,
    entries_in_file: usize,
}

fn now_millis() -> i64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

fn u16s(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

fn from_u16(s: &[u16]) -> String {
    String::from_utf16_lossy(s)
}

/// `String.trim()` on UTF-16.
fn trim16(s: &[u16]) -> &[u16] {
    let a = s.iter().position(|&c| c > 0x20).unwrap_or(s.len());
    let b = s.iter().rposition(|&c| c > 0x20).map_or(a, |i| i + 1);
    &s[a..b]
}

fn escape(s: &str) -> String {
    let mut o = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\\' => o.push_str("\\\\"),
            c => o.push(c),
        }
    }
    o
}

fn unescape(s: &str) -> Result<String, ()> {
    let mut o = String::with_capacity(s.len());
    let mut it = s.chars();
    while let Some(c) = it.next() {
        if c == '\\' {
            match it.next().ok_or(())? {
                'n' => o.push('\n'),
                'r' => o.push('\r'),
                c => o.push(c),
            }
        } else {
            o.push(c);
        }
    }
    Ok(o)
}

/// Parses one line of a history file (`addHistoryLine`).
fn parse_history_line(l: &str) -> Result<(i64, String), ()> {
    let idx = l.find(':').ok_or(())?;
    let t = java_parse_long(&l[..idx]).ok_or(())?;
    Ok((t, unescape(&l[idx + 1..])?))
}

/// `Long.parseLong` (decimal).
fn java_parse_long(s: &str) -> Option<i64> {
    let d = s.strip_prefix(['-', '+']).unwrap_or(s);
    if d.is_empty() || !d.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

/// `BufferedReader.lines()`: lines end at `\n`, `\r` or `\r\n`.
fn java_lines(text: &str) -> Vec<&str> {
    let mut out = vec![];
    let b = text.as_bytes();
    let (mut start, mut i) = (0, 0);
    while i < b.len() {
        if b[i] == b'\n' || b[i] == b'\r' {
            out.push(&text[start..i]);
            if b[i] == b'\r' && b.get(i + 1) == Some(&b'\n') {
                i += 1;
            }
            start = i + 1;
        }
        i += 1;
    }
    if start < b.len() {
        out.push(&text[start..]);
    }
    out
}

impl History {
    pub fn new(path: Option<PathBuf>) -> History {
        History {
            path,
            items: Default::default(),
            offset: 0,
            index: 0,
            last_loaded: 0,
            entries_in_file: 0,
        }
    }

    pub fn size(&self) -> usize {
        self.items.len()
    }

    /// `index()`: `offset + index`.
    fn hindex(&self) -> i64 {
        (self.offset + self.index) as i64
    }

    /// `get(index)`; out of range is an `IllegalArgumentException`.
    fn get(&self, index: i64) -> Result<&[u16], ()> {
        let idx = index - self.offset as i64;
        if idx < 0 || idx >= self.items.len() as i64 {
            return Err(());
        }
        Ok(&self.items[idx as usize].line)
    }

    fn internal_clear(&mut self) {
        self.offset = 0;
        self.index = 0;
        self.last_loaded = 0;
        self.entries_in_file = 0;
        self.items.clear();
    }

    fn internal_add(&mut self, time: i64, line: Vec<u16>) {
        let index = self.offset + self.items.len();
        self.items.push_back(Entry { index, time, line });
        self.maybe_resize();
    }

    fn maybe_resize(&mut self) {
        while self.items.len() > HISTORY_SIZE {
            self.items.pop_front();
            self.last_loaded = self.last_loaded.saturating_sub(1);
            self.offset += 1;
        }
        self.index = self.items.len();
    }

    /// `load()` (from `attach`); a failure clears the history and is
    /// logged as a warning.
    pub fn load(&mut self) {
        let Some(path) = self.path.clone() else {
            return;
        };
        if !path.exists() {
            return;
        }
        let r = std::fs::read(&path)
            .map_err(|e| e.to_string())
            .and_then(|b| String::from_utf8(b).map_err(|_| "Input length = 1".to_string()))
            .and_then(|text| {
                self.internal_clear();
                for l in java_lines(&text) {
                    let (t, line) = parse_history_line(l).map_err(|_| {
                        format!(
                            "Bad history file syntax! The history file `{}` may be an older \
                             history: please remove it or use a different history file.",
                            path.display()
                        )
                    })?;
                    self.internal_add(t, u16s(&line));
                }
                self.last_loaded = self.items.len();
                self.entries_in_file = self.offset + self.items.len();
                self.maybe_resize();
                Ok(())
            });
        if let Err(m) = r {
            self.internal_clear();
            eprintln!("{} org.jline.utils.Log logr", mp::jul_timestamp());
            eprintln!("WARNING: Failed to load history");
            eprintln!("java.lang.IllegalArgumentException: {}", m);
        }
    }

    /// `add(time, line)`.
    pub fn add(&mut self, time: i64, line: &[u16]) {
        if line.first() == Some(&(b' ' as u16)) {
            return;
        }
        let line = trim16(line).to_vec();
        if self.items.back().is_some_and(|e| e.line == line) {
            return;
        }
        self.internal_add(time, line);
        if let Err(e) = self.save() {
            eprintln!("{} org.jline.utils.Log logr", mp::jul_timestamp());
            eprintln!("WARNING: Failed to save history");
            eprintln!("java.io.IOException: {}", e);
        }
    }

    /// `save()`: appends the entries added since the last load/save.
    pub fn save(&mut self) -> std::io::Result<()> {
        let Some(path) = self.path.clone() else {
            return Ok(());
        };
        let from = self.last_loaded.min(self.items.len());
        if let Some(parent) = std::path::absolute(&path)?.parent() {
            std::fs::create_dir_all(parent)?;
        }
        let mut f = std::fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(&path)?;
        let mut buf = String::new();
        for e in self.items.iter().skip(from) {
            buf.push_str(&format!("{}:{}\n", e.time, escape(&from_u16(&e.line))));
        }
        f.write_all(buf.as_bytes())?;
        drop(f);
        self.entries_in_file += self.items.len() - from;
        if self.entries_in_file > HISTORY_FILE_SIZE + HISTORY_FILE_SIZE / 4 {
            self.trim_history(&path, HISTORY_FILE_SIZE)?;
        }
        self.last_loaded = self.items.len();
        Ok(())
    }

    /// `trimHistory`: rewrites the file without duplicates (keeping the
    /// later ones) and with at most `max` entries, and reloads it.
    fn trim_history(&mut self, path: &Path, max: usize) -> std::io::Result<()> {
        let text = std::fs::read_to_string(path)?;
        let mut all: Vec<Entry> = vec![];
        for l in java_lines(&text) {
            let (t, line) = parse_history_line(l).map_err(|_| {
                std::io::Error::new(std::io::ErrorKind::InvalidData, "bad history line")
            })?;
            all.push(Entry {
                index: all.len(),
                time: t,
                line: u16s(&line),
            });
        }
        // doTrimHistory
        let mut idx = 0;
        while idx < all.len() {
            let ridx = all.len() - idx - 1;
            let line = trim16(&all[ridx].line).to_vec();
            let mut i = ridx;
            while i > 0 {
                i -= 1;
                if trim16(&all[i].line) == line.as_slice() {
                    all.remove(i);
                }
            }
            idx += 1;
        }
        if all.len() > max {
            all.drain(..all.len() - max);
        }
        let Some(last) = all.last() else {
            return Ok(());
        };
        let first_index = last.index + 1 - all.len();
        for (i, e) in all.iter_mut().enumerate() {
            e.index = first_index + i;
        }
        let mut buf = String::new();
        for e in &all {
            buf.push_str(&format!("{}:{}\n", e.time, escape(&from_u16(&e.line))));
        }
        let parent = std::path::absolute(path)?
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_default();
        let tmp = parent.join(format!(
            "{}{}.tmp",
            path.file_name().unwrap_or_default().to_string_lossy(),
            std::process::id()
        ));
        std::fs::write(&tmp, buf)?;
        std::fs::rename(&tmp, path)?;
        self.internal_clear();
        self.offset = all[0].index;
        self.items.extend(all);
        self.last_loaded = self.items.len();
        self.entries_in_file = self.items.len();
        self.maybe_resize();
        Ok(())
    }

    /// `searchBackwards(history, term, index(), startsWith)`.
    fn search_backwards(&self, term: &[u16], starts_with: bool) -> Option<usize> {
        let end = (self.hindex() as usize - self.offset).min(self.items.len());
        self.items.iter().take(end).rev().find_map(|e| {
            let hit = if starts_with {
                e.line.starts_with(term)
            } else {
                term.is_empty() || e.line.windows(term.len()).any(|w| w == term)
            };
            hit.then_some(e.index)
        })
    }

    /// `DefaultExpander.expandHistory`; `Err` is its
    /// `IllegalArgumentException` (the line is then left unexpanded).
    pub fn expand(&self, line: &[u16]) -> Result<Vec<u16>, ()> {
        let mut in_quote = false;
        let mut sb: Vec<u16> = vec![];
        let mut escaped = false;
        let mut unicode = 0i32;
        let n = line.len();
        let mut i = 0usize;
        let ch = |c: char| c as u16;
        while i < n {
            let mut c = line[i];
            if unicode > 0 {
                unicode -= 1;
                escaped = unicode >= 0;
                sb.push(c);
            } else if escaped {
                if c == ch('u') {
                    unicode = 4;
                } else {
                    escaped = false;
                }
                sb.push(c);
            } else if c == ch('\'') {
                in_quote = !in_quote;
                sb.push(c);
            } else if in_quote {
                sb.push(c);
            } else if c == ch('\\') {
                escaped = true;
                sb.push(c);
            } else if c == ch('!') {
                if i + 1 < n {
                    i += 1;
                    c = line[i];
                    let mut neg = false;
                    let mut rep: Option<Vec<u16>> = None;
                    match char::from_u32(c as u32).unwrap_or('\u{FFFD}') {
                        '!' => {
                            if self.size() == 0 {
                                return Err(());
                            }
                            rep = Some(self.get(self.hindex() - 1)?.to_vec());
                        }
                        '#' => {
                            let copy = sb.clone();
                            sb.extend(copy);
                        }
                        '?' => {
                            let i1 = (i + 1..n).find(|&k| line[k] == ch('?')).unwrap_or(n);
                            let sc = &line[(i + 1).min(i1)..i1];
                            i = i1;
                            let idx = self.search_backwards(sc, false).ok_or(())?;
                            rep = Some(self.get(idx as i64)?.to_vec());
                        }
                        '$' => {
                            if self.size() == 0 {
                                return Err(());
                            }
                            let prev = trim16(self.get(self.hindex() - 1)?);
                            rep = Some(match prev.iter().rposition(|&c| c == ch(' ')) {
                                Some(sp) => prev[sp + 1..].to_vec(),
                                None => prev.to_vec(),
                            });
                        }
                        ' ' | '\t' => {
                            sb.push(ch('!'));
                            sb.push(c);
                        }
                        d @ ('-' | '0'..='9') => {
                            if d == '-' {
                                neg = true;
                                i += 1;
                            }
                            let i1 = i;
                            while i < n && (ch('0')..=ch('9')).contains(&line[i]) {
                                i += 1;
                            }
                            let digits = from_u16(&line[i1..i.min(n)]);
                            let idx: i64 = digits.parse::<i32>().map_err(|_| ())? as i64;
                            let size = self.size() as i64;
                            if neg && idx > 0 && idx <= size {
                                rep = Some(self.get(self.hindex() - idx)?.to_vec());
                            } else if !neg && idx > self.hindex() - size && idx <= self.hindex() {
                                rep = Some(self.get(idx - 1)?.to_vec());
                            } else {
                                return Err(());
                            }
                            // The loop's `i++` skips the character after the
                            // digits, exactly as in jline.
                        }
                        _ => {
                            let ss = &line[i..];
                            i = n;
                            let idx = self.search_backwards(ss, true).ok_or(())?;
                            rep = Some(self.get(idx as i64)?.to_vec());
                        }
                    }
                    if let Some(r) = rep {
                        sb.extend(r);
                    }
                } else {
                    sb.push(c);
                }
            } else if c == ch('^') {
                // Like jline, `i = i2 + 1` is followed by the loop's `i++`.
                let mut done = false;
                if i == 0 {
                    let i1 = (i + 1..n).find(|&k| line[k] == ch('^'));
                    let i1v = i1.map_or(-1, |v| v as i64);
                    let i2 = ((i1v + 1).max(0) as usize..n)
                        .find(|&k| line[k] == ch('^'))
                        .unwrap_or(n);
                    if i1v > 0 {
                        let i1 = i1v as usize;
                        let s1 = &line[i + 1..i1];
                        let s2 = &line[i1 + 1..i2.max(i1 + 1)];
                        let prev = self.get(self.hindex() - 1)?;
                        sb.extend(java_replace(prev, s1, s2));
                        i = i2 + 1;
                        done = true;
                    }
                }
                if !done {
                    sb.push(c);
                }
            } else {
                sb.push(c);
            }
            i += 1;
        }
        Ok(sb)
    }
}

/// `String.replace(CharSequence, CharSequence)` on UTF-16.
fn java_replace(s: &[u16], from: &[u16], to: &[u16]) -> Vec<u16> {
    let mut out = Vec::with_capacity(s.len());
    if from.is_empty() {
        // "abc".replace("", "-") == "-a-b-c-"
        for &c in s {
            out.extend_from_slice(to);
            out.push(c);
        }
        out.extend_from_slice(to);
        return out;
    }
    let mut i = 0;
    while i < s.len() {
        if s[i..].starts_with(from) {
            out.extend_from_slice(to);
            i += from.len();
        } else {
            out.push(s[i]);
            i += 1;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// jline: line reader (dumb terminal)
// ---------------------------------------------------------------------------

/// End of input in `readLine` (`EndOfFileException`, with the partial line
/// if any).
pub struct Eof(pub Option<String>);

/// `LineReaderImpl.readLine` on jline's dumb terminal.
pub struct LineReader<R: Read> {
    input: std::io::BufReader<R>,
    pub history: History,
    attached: bool,
}

impl<R: Read> LineReader<R> {
    pub fn new(input: R, history: History) -> Self {
        LineReader {
            input: std::io::BufReader::new(input),
            history,
            attached: false,
        }
    }

    fn read_byte(&mut self) -> Option<u8> {
        let mut b = [0u8; 1];
        loop {
            match self.input.read(&mut b) {
                Ok(0) => return None,
                Ok(_) => return Some(b[0]),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(_) => return None,
            }
        }
    }

    pub fn read_line(&mut self, prompt: &str) -> Result<String, Eof> {
        if !self.attached {
            self.attached = true;
            self.history.load();
        }
        out(prompt);
        let mut buf: Vec<u8> = vec![];
        loop {
            match self.read_byte() {
                None => {
                    return Err(Eof(
                        (!buf.is_empty()).then(|| String::from_utf8_lossy(&buf).into_owned())
                    ))
                }
                Some(b'\r') | Some(b'\n') => break,
                // ^G: beep.
                Some(7) => out("\x07"),
                Some(b) => buf.push(b),
            }
        }
        let line = u16s(&String::from_utf8_lossy(&buf));
        // acceptLine: history expansion (failures leave the line as is).
        let line = match self.history.expand(&line) {
            Ok(exp) => exp,
            Err(()) => line,
        };
        // finish: non-empty lines are added to the history.
        if !line.is_empty() {
            self.history.add(now_millis(), &line);
        }
        Ok(from_u16(&line))
    }
}

/// `REPL.HISTORY_PATH`: `~/.tlaplus/history.repl`.
pub fn history_path() -> Option<PathBuf> {
    let home = std::env::var_os("HOME").filter(|h| !h.is_empty())?;
    Some(PathBuf::from(home).join(".tlaplus").join("history.repl"))
}

/// `Files.createTempDirectory("tlarepl")`.
fn create_temp_dir() -> std::io::Result<PathBuf> {
    let base = std::env::temp_dir();
    let seed = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0)
        ^ ((std::process::id() as u64) << 32);
    let mut x = seed | 1;
    for _ in 0..100 {
        // xorshift
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let p = base.join(format!(
            "{}{}",
            TEMP_DIR_PREFIX,
            x % 10_000_000_000_000_000_000
        ));
        match std::fs::create_dir(&p) {
            Ok(()) => return Ok(p),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(std::io::Error::other(
        "could not create a temporary directory",
    ))
}

/// `REPL.runREPL`: returns `Err` for an exception that ends the REPL.
pub fn run_repl<R: Read>(repl: &Repl, reader: &mut LineReader<R>) -> Result<(), Fatal> {
    loop {
        let r = reader.read_line(PROMPT);
        let res = match r {
            Ok(expr) => repl.process(&expr),
            Err(Eof(partial)) => {
                if let Some(p) = partial.filter(|p| !java_is_blank(p)) {
                    eprintln!("Warning: ignoring partial line '{}'", p);
                }
                // finally: reader.getHistory().save()
                let _ = reader.history.save();
                return Ok(());
            }
        };
        let _ = reader.history.save();
        let res = res?;
        if !res.is_empty() {
            out(&format!("{}\n", res));
        }
    }
}

/// `REPL.main`.
pub fn main_with_args(args: &[String]) -> i32 {
    let temp_dir = match create_temp_dir() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("java.io.IOException: {}", e);
            return 0;
        }
    };
    let repl = Repl::new(&temp_dir);
    // RandomEnumerableValues: an unseeded generator.
    let seed = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as i64)
        .unwrap_or(0);
    crate::modules::set_random_seed(seed ^ 0x5DEECE66D);
    let cleanup = || {
        let _ = std::fs::remove_dir_all(&temp_dir);
    };
    if args.len() == 1 {
        let res = repl.process(&args[0]);
        cleanup();
        match res {
            Ok(res) => {
                if !res.is_empty() {
                    out(&format!("{}\n", res));
                }
                // TODO in Java: return the actual exit value if
                // parsing/evaluation fails.
                return 0;
            }
            // Escapes main.
            Err(f) if f.1 => {
                eprintln!("{}", f.uncaught());
                return 1;
            }
            // main: `catch (Exception e) { e.printStackTrace(); }`.
            Err(Fatal(m, _)) => {
                eprintln!("{}", m);
                return 0;
            }
        }
    }
    let stdin = std::io::stdin();
    let dumb = !(stdin.is_terminal() && std::io::stdout().is_terminal());
    if dumb {
        // TerminalBuilder.build() on a non-terminal.
        eprintln!("{} org.jline.utils.Log logr", mp::jul_timestamp());
        eprintln!(
            "WARNING: Unable to create a system terminal, creating a dumb terminal (enable \
             debug logging for more information)"
        );
    }
    out("Welcome to the TLA+ REPL!\n");
    mp::print_message(crate::ec::TLC_VERSION, &[driver::VERSION.to_string()]);
    out("Enter a constant-level TLA+ expression.\n");
    let mut reader = LineReader::new(stdin.lock(), History::new(history_path()));
    let r = run_repl(&repl, &mut reader);
    cleanup();
    match r {
        // Escapes main.
        Err(f) if f.1 => {
            eprintln!("{}", f.uncaught());
            1
        }
        // main: `catch (Exception e) { e.printStackTrace(); }`.
        Err(Fatal(m, _)) => {
            eprintln!("{}", m);
            0
        }
        Ok(()) => 0,
    }
}

//! Port of SANY's driver `tla2sany.drivers.SANY` (the `SANY` command line,
//! `SANY.parse`) with `SanySettings`, `SanyExitCode`, `SANYExitException`,
//! the `tla2sany.output` loggers (`SanyOutput`, `LogLevel`, ...) and the
//! PlusCal translation check `SpecObj.validateParseUnit` (`pcal.Validator`,
//! warnings 4803-4805).
//!
//! The phases are those of the rest of this crate: module loading
//! ([`crate::load_root_with_search_path`]), the semantic analysis and level
//! checking ([`semantic::sany_report_opts`]) and the linter; this module
//! adds SANY's progress output ("Parsing file", "Semantic processing of
//! module", "Linting of module"), the settings and the exit codes.

use crate::semantic::{self, Errors, Logged, MessageControls, ReportOptions};
use crate::{LoadEvent, ModuleSet, ModuleSource};
use std::collections::HashSet;
use std::fmt::Display;
use std::io::Write;
use std::path::{Path, PathBuf};

// ------------------------------------------------------------------ output

/// `tla2sany.output.LogLevel`
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LogLevel {
    Trace,
    Debug,
    Info,
    Warning,
    Error,
}

/// Java's `String.format` for the conversions SANY's messages use: `%s`,
/// `%d`, `%%` and `%n`. The arguments are not scanned for format
/// specifiers.
pub fn java_format(format: &str, args: &[&dyn Display]) -> String {
    let mut out = String::new();
    let mut next = 0;
    let mut it = format.chars().peekable();
    while let Some(c) = it.next() {
        if c != '%' {
            out.push(c);
            continue;
        }
        match it.next() {
            Some('%') => out.push('%'),
            Some('n') => out.push_str(LINE_SEPARATOR),
            Some('s') | Some('d') => {
                if let Some(a) = args.get(next) {
                    out.push_str(&a.to_string());
                }
                next += 1;
            }
            Some(o) => {
                out.push('%');
                out.push(o);
            }
            None => out.push('%'),
        }
    }
    out
}

/// `System.lineSeparator()`
pub const LINE_SEPARATOR: &str = if cfg!(windows) { "\r\n" } else { "\n" };

/// `tla2sany.output.SanyOutput`: where SANY logs its messages.
pub trait SanyOutput {
    /// `log(level, format, args...)`: a message logged without arguments is
    /// printed verbatim; otherwise the arguments are interpolated into it
    /// ([`java_format`]).
    fn log_args(&mut self, level: LogLevel, format: &str, args: &[&dyn Display]);

    /// `log(level, message)`: logs `message` verbatim.
    fn log(&mut self, level: LogLevel, message: &str) {
        self.log_args(level, message, &[]);
    }

    /// A line the PlusCal translator prints to `ToolIO.out` while SANY
    /// validates a module's translation (it does not go through the
    /// `SanyOutput`; for the command line both are standard output).
    fn tool_out(&mut self, line: &str) {
        println!("{}", line);
    }
}

fn format_message(format: &str, args: &[&dyn Display]) -> String {
    if args.is_empty() {
        format.to_string()
    } else {
        java_format(format, args)
    }
}

/// `tla2sany.output.SimpleSanyOutput`: prints the messages of at least the
/// given level, one `println` each.
pub struct SimpleSanyOutput<W: Write> {
    out: W,
    level: LogLevel,
}

impl<W: Write> SimpleSanyOutput<W> {
    pub fn new(out: W, level: LogLevel) -> Self {
        SimpleSanyOutput { out, level }
    }
    pub fn into_inner(self) -> W {
        self.out
    }
    pub fn get_ref(&self) -> &W {
        &self.out
    }
}

impl<W: Write> SanyOutput for SimpleSanyOutput<W> {
    fn log_args(&mut self, level: LogLevel, format: &str, args: &[&dyn Display]) {
        if level >= self.level {
            let _ = writeln!(self.out, "{}", format_message(format, args));
        }
    }
    fn tool_out(&mut self, line: &str) {
        let _ = writeln!(self.out, "{}", line);
    }
}

/// `tla2sany.output.OutErrSanyOutput`: messages of at least `error_level`
/// go to `err`, the others of at least `output_level` to `out`.
pub struct OutErrSanyOutput<'a> {
    out: &'a mut dyn Write,
    err: Option<&'a mut dyn Write>,
    output_level: LogLevel,
    error_level: LogLevel,
}

impl<'a> OutErrSanyOutput<'a> {
    /// `err == None`: errors go to `out` as well.
    pub fn new(
        out: &'a mut dyn Write,
        err: Option<&'a mut dyn Write>,
        output_level: LogLevel,
        error_level: LogLevel,
    ) -> Self {
        OutErrSanyOutput {
            out,
            err,
            output_level,
            error_level,
        }
    }
}

impl SanyOutput for OutErrSanyOutput<'_> {
    fn log_args(&mut self, level: LogLevel, format: &str, args: &[&dyn Display]) {
        if level < self.output_level {
            return;
        }
        let msg = format_message(format, args);
        match (&mut self.err, level >= self.error_level) {
            (Some(e), true) => {
                let _ = writeln!(e, "{}", msg);
            }
            _ => {
                let _ = writeln!(self.out, "{}", msg);
            }
        }
    }
    fn tool_out(&mut self, line: &str) {
        let _ = writeln!(self.out, "{}", line);
    }
}

/// `tla2sany.output.SilentSanyOutput`
pub struct SilentSanyOutput;

impl SanyOutput for SilentSanyOutput {
    fn log_args(&mut self, _: LogLevel, _: &str, _: &[&dyn Display]) {}
    fn tool_out(&mut self, _: &str) {}
}

/// A message recorded by [`RecordedSanyOutput`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedMessage {
    pub level: LogLevel,
    /// The message as printed (with its line terminator).
    pub text: String,
}

/// `tla2sany.output.RecordedSanyOutput`: records the messages of at least
/// the given level.
pub struct RecordedSanyOutput {
    level: LogLevel,
    messages: Vec<RecordedMessage>,
}

impl RecordedSanyOutput {
    pub fn new(level: LogLevel) -> Self {
        RecordedSanyOutput {
            level,
            messages: vec![],
        }
    }
    pub fn messages(&self) -> &[RecordedMessage] {
        &self.messages
    }
}

impl std::fmt::Display for RecordedSanyOutput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for m in &self.messages {
            f.write_str(&m.text)?;
        }
        Ok(())
    }
}

impl SanyOutput for RecordedSanyOutput {
    fn log_args(&mut self, level: LogLevel, format: &str, args: &[&dyn Display]) {
        if level >= self.level {
            self.messages.push(RecordedMessage {
                level,
                text: format!("{}\n", format_message(format, args)),
            });
        }
    }
}

fn log_all(out: &mut dyn SanyOutput, logged: &[Logged]) {
    for l in logged {
        let level = if l.error {
            LogLevel::Error
        } else {
            LogLevel::Warning
        };
        out.log(level, &l.text);
    }
}

// ---------------------------------------------------------------- settings

/// `tla2sany.drivers.SanyExitCode`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SanyExitCode {
    /// All is well, or `doStrictErrorCodes` is off.
    Ok,
    /// A failure during the syntax parsing phase.
    SyntaxParsingFailure,
    /// A failure during the semantic analysis or level-checking phases.
    SemanticAnalysisOrLevelCheckingFailure,
    /// Everything else: internal errors, command-line errors.
    Error,
}

impl SanyExitCode {
    /// The numerical code returned on the command line.
    pub fn code(self) -> i32 {
        match self {
            SanyExitCode::Ok => 0,
            SanyExitCode::SyntaxParsingFailure => 2,
            SanyExitCode::SemanticAnalysisOrLevelCheckingFailure => 4,
            SanyExitCode::Error => -1,
        }
    }

    /// `SanyExitCode.fromCode`
    pub fn from_code(code: i32) -> Option<SanyExitCode> {
        [
            SanyExitCode::Ok,
            SanyExitCode::SyntaxParsingFailure,
            SanyExitCode::SemanticAnalysisOrLevelCheckingFailure,
            SanyExitCode::Error,
        ]
        .into_iter()
        .find(|c| c.code() == code)
    }
}

/// `tla2sany.drivers.SanySettings`
#[derive(Clone, Debug)]
pub struct SanySettings {
    /// Whether `parse` returns the phase that failed (otherwise always OK).
    pub do_strict_error_codes: bool,
    pub do_semantic_analysis: bool,
    pub do_level_checking: bool,
    pub do_linting: bool,
    /// Validate the PlusCal translations of the root module and the
    /// modules it extends (warnings 4803-4805).
    pub validate_pcal_translation: bool,
    /// Message codes not to print (warnings only).
    pub suppressed_codes: HashSet<u32>,
    /// Message codes to treat as errors.
    pub messages_as_error_codes: HashSet<u32>,
}

impl SanySettings {
    /// `SanySettings(doSemanticAnalysis, doLevelChecking, doLinting,
    /// validatePCalTranslation, suppressedCodes, messagesAsErrorCodes)`
    /// (strict error codes).
    pub fn new(
        do_semantic_analysis: bool,
        do_level_checking: bool,
        do_linting: bool,
        validate_pcal_translation: bool,
        suppressed_codes: HashSet<u32>,
        messages_as_error_codes: HashSet<u32>,
    ) -> Self {
        SanySettings::with_strict_error_codes(
            true,
            do_semantic_analysis,
            do_level_checking,
            do_linting,
            validate_pcal_translation,
            suppressed_codes,
            messages_as_error_codes,
        )
    }

    /// The package-private seven-argument constructor.
    pub fn with_strict_error_codes(
        do_strict_error_codes: bool,
        do_semantic_analysis: bool,
        do_level_checking: bool,
        do_linting: bool,
        validate_pcal_translation: bool,
        suppressed_codes: HashSet<u32>,
        messages_as_error_codes: HashSet<u32>,
    ) -> Self {
        SanySettings {
            do_strict_error_codes,
            do_semantic_analysis,
            do_level_checking,
            do_linting,
            validate_pcal_translation,
            suppressed_codes,
            messages_as_error_codes,
        }
    }

    /// `SanySettings.defaultSettings()`
    pub fn default_settings() -> Self {
        SanySettings::new(true, true, true, true, HashSet::new(), HashSet::new())
    }

    /// `SanySettings.validAstSettings()`
    pub fn valid_ast_settings() -> Self {
        SanySettings::new(true, true, false, false, HashSet::new(), HashSet::new())
    }

    /// `SanySettings.forExternalCaller` (TLC).
    pub fn for_external_caller(
        suppressed_codes: HashSet<u32>,
        messages_as_error_codes: HashSet<u32>,
    ) -> Self {
        SanySettings::new(
            true,
            true,
            true,
            true,
            suppressed_codes,
            messages_as_error_codes,
        )
    }

    fn controls(&self) -> MessageControls {
        MessageControls {
            suppressed: self.suppressed_codes.clone(),
            as_errors: self.messages_as_error_codes.clone(),
        }
    }
}

/// `tla2sany.drivers.SANYExitException`: how `SANYmain0` ends with an
/// error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SanyExitException {
    pub exit_code: SanyExitCode,
    pub message: String,
}

impl SanyExitException {
    fn new(exit_code: SanyExitCode, message: impl Into<String>) -> Self {
        SanyExitException {
            exit_code,
            message: message.into(),
        }
    }
    /// `getExitCode()`: the code `System.exit` gets.
    pub fn exit_code(&self) -> i32 {
        self.exit_code.code()
    }
}

impl std::fmt::Display for SanyExitException {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

// ------------------------------------------------------------- the spec

/// `tla2sany.modanalyzer.SpecObj`: a spec to parse and its results.
pub struct SpecObj {
    /// The root file's name as given (`getFileName()`).
    pub file_name: String,
    /// Directories the modules are looked up in (`FilenameToStream`);
    /// `None`: SANY's default resolver (the current directory and the
    /// `TLA_LIBRARY` directories).
    pub search_path: Option<Vec<PathBuf>>,
    /// Errors and warnings of the parsing phase (incl. the PlusCal
    /// translation warnings 4803-4805).
    pub parse_errors: Errors,
    /// Errors and warnings of the semantic phases.
    pub semantic_errors: Errors,
    /// `getErrorLevel()`: the code of the phase that failed, 0 if none.
    pub error_level: i32,
    /// The loaded modules (when parsing succeeded).
    pub modules: Option<ModuleSet>,
}

impl SpecObj {
    pub fn new(file_name: &str, search_path: Option<Vec<PathBuf>>) -> Self {
        SpecObj {
            file_name: file_name.to_string(),
            search_path,
            parse_errors: Errors::new(),
            semantic_errors: Errors::new(),
            error_level: 0,
            modules: None,
        }
    }

    fn resolver_dirs(&self) -> Vec<PathBuf> {
        match &self.search_path {
            Some(p) => p.clone(),
            None => {
                let mut v = vec![cwd()];
                v.extend(crate::library_paths());
                v
            }
        }
    }

    /// The root file: the name as given (with `.tla` appended if needed),
    /// relative to the current directory or one of the search directories.
    fn find_root(&self) -> Option<RootFile> {
        let file = tla_file_name(&self.file_name);
        let p = PathBuf::from(&file);
        if p.is_file() {
            return Some(RootFile::Disk(p));
        }
        if p.is_relative() {
            for d in self.resolver_dirs() {
                let q = d.join(&file);
                if q.is_file() {
                    return Some(RootFile::Disk(q));
                }
            }
        }
        let name = module_name_of(&self.file_name);
        crate::STANDARD_MODULES
            .iter()
            .find(|(n, _)| *n == name)
            .map(|(n, src)| RootFile::Bundled(n, src))
    }
}

enum RootFile {
    Disk(PathBuf),
    Bundled(&'static str, &'static str),
}

fn cwd() -> PathBuf {
    std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

fn tla_file_name(name: &str) -> String {
    if name.ends_with(".tla") {
        name.to_string()
    } else {
        format!("{}.tla", name)
    }
}

fn module_name_of(name: &str) -> String {
    let base = name.strip_suffix(".tla").unwrap_or(name);
    Path::new(base)
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// The path of a file as SANY prints it in "Parsing file": the real path,
/// followed by the path it was looked up under if that differs.
fn parsing_file_display(found: &Path) -> String {
    let abs = if found.is_absolute() {
        found.to_path_buf()
    } else {
        cwd().join(found)
    };
    // Compared as strings: `Path` equality ignores `.` components.
    match std::fs::canonicalize(&abs) {
        Ok(real) if real.display().to_string() == abs.display().to_string() => {
            real.display().to_string()
        }
        Ok(real) => format!("{} (file:{})", real.display(), abs.display()),
        Err(_) => abs.display().to_string(),
    }
}

/// A random unsigned long as `java.nio.file.TempFileHelper` names a
/// temporary directory (`Long.toUnsignedString(random.nextLong())`).
fn random_temp_name() -> String {
    use std::hash::{BuildHasher, Hasher};
    let mut h = std::collections::hash_map::RandomState::new().build_hasher();
    h.write_u128(
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0),
    );
    h.finish().to_string()
}

/// The real path of `dir` (as given if it cannot be resolved).
fn real_dir(dir: &Path) -> PathBuf {
    std::fs::canonicalize(dir).unwrap_or_else(|_| {
        if dir.is_absolute() {
            dir.to_path_buf()
        } else {
            cwd().join(dir)
        }
    })
}

/// `FilenameToStream.getTempDirectory()` of SANY's resolver
/// (`Files.createTempDirectory("tlc-")`), into which Java extracts the
/// standard modules it reads from tla2tools.jar: one per process here.
/// Nothing is extracted (the modules are bundled in the binary), so the
/// directory is not created; only its name is printed.
fn standard_modules_temp_dir() -> &'static Path {
    static DIR: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    DIR.get_or_init(|| real_dir(&std::env::temp_dir()).join(format!("tlc-{}", random_temp_name())))
}

static METADIR: std::sync::Mutex<Option<PathBuf>> = std::sync::Mutex::new(None);

/// `TLCGlobals.metaDir` while SANY runs (TLC's `-metadir`; Java sets it
/// only for an explicit `-metadir`): where `FileUtil.createTempFile` puts
/// the extracted modules of a monolith spec (else Java's temp directory).
pub fn set_metadir(dir: Option<PathBuf>) {
    *METADIR.lock().unwrap_or_else(|e| e.into_inner()) = dir;
}

/// The `jar:file:` URL `SimpleFilenameToStream` resolves standard module
/// `module` to: the location of tla2tools.jar is the executable's here.
fn standard_module_url(module: &str) -> String {
    let jar = std::env::current_exe()
        .map(|p| std::fs::canonicalize(&p).unwrap_or(p).display().to_string())
        .unwrap_or_else(|_| "tla2tools.jar".to_string());
    format!("jar:file:{}!/tla2sany/StandardModules/{}.tla", jar, module)
}

/// SANY's "Parsing file" line (`ParseUnit.parseFile`) of a module found at
/// `source`. Bundled standard modules are printed the way Java prints the
/// copy it extracts from its jar into a fresh temporary directory
/// (`<tmp>/tlc-<random>/M.tla (jar:file:<jar>!/tla2sany/StandardModules/M.tla)`),
/// and a module defined after the root module in its file like the
/// temporary file `MonolithSpecExtractor` writes it to
/// (`<tmp or metadir>/<random>/M.tla (<root file>)`); neither file exists.
pub fn parsing_file_line(module: &str, source: &ModuleSource) -> String {
    match source {
        ModuleSource::File(p) => format!("Parsing file {}", parsing_file_display(p)),
        ModuleSource::Bundled => format!(
            "Parsing file {}/{}.tla ({})",
            standard_modules_temp_dir().display(),
            module,
            standard_module_url(module)
        ),
        ModuleSource::Monolith(root) => {
            let abs = if root.is_absolute() {
                root.clone()
            } else {
                cwd().join(root)
            };
            let parent = METADIR
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .clone()
                .unwrap_or_else(std::env::temp_dir);
            format!(
                "Parsing file {}/{}/{}.tla ({})",
                real_dir(&parent).display(),
                random_temp_name(),
                module,
                abs.display()
            )
        }
    }
}

// ------------------------------------------------- PlusCal translations

/// The text and extent (1-based lines) of module `name` for
/// `pcal.Validator`: its file's lines (for a module defined after the root
/// module in the root file, the extracted module), or `None` for a bundled
/// standard module.
fn module_text(ms: &ModuleSet, name: &str) -> Option<(Vec<String>, usize, usize)> {
    let m = ms.get_parsed(name)?;
    let file = Path::new(&*m.file);
    let text = std::fs::read_to_string(file).ok()?;
    let is_monolith = ms
        .root_file
        .as_deref()
        .is_some_and(|rf| rf == file && name != ms.root);
    let text = if is_monolith {
        crate::extract_monolith_module(&text, name)?
    } else {
        text
    };
    Some((
        pcal::trans::read_lines(&text),
        m.span.line as usize,
        m.span.end_line as usize,
    ))
}

/// `SpecObj.validateParseUnit`: validates the PlusCal translation of module
/// `name` (lines `text`, the module spanning `begin..=end`), recording the
/// warnings in `errors` and passing what the translator prints to
/// `tool_out`.
pub fn validate_parse_unit(
    name: &str,
    text: &[String],
    begin: usize,
    end: usize,
    errors: &mut Errors,
    tool_out: &mut dyn FnMut(&str),
) {
    use pcal::validator::ValidationResult as V;
    let v = pcal::validator::validate_module(text, begin, end);
    for m in &v.messages {
        tool_out(m);
    }
    let loc = format!("In module {}", name);
    let r = &v.results;
    if r.contains(&V::TlaDivergenceExists) && r.contains(&V::PcalDivergenceExists) {
        errors.add(
            semantic::code::PLUSCAL_ALGORITHM_AND_TRANSLATION_CHANGED_SINCE_LAST_TRANSLATION,
            Some(&loc),
            format!(
                "Both the PlusCal algorithm and its TLA+ translation in module {} have changed since the last translation.",
                name
            ),
        );
    } else if r.contains(&V::TlaDivergenceExists) {
        errors.add(
            semantic::code::PLUSCAL_TRANSLATION_CHANGED_SINCE_LAST_TRANSLATION,
            Some(&loc),
            format!(
                "The TLA+ translation in module {} has changed since its last translation.",
                name
            ),
        );
    } else if r.contains(&V::PcalDivergenceExists) {
        errors.add(
            semantic::code::PLUSCAL_ALGORITHM_CHANGED_SINCE_LAST_TRANSLATION,
            Some(&loc),
            format!(
                "The PlusCal algorithm in module {} has changed since its last translation.",
                name
            ),
        );
    } else if r.contains(&V::ErrorEncountered) {
        errors.add(
            semantic::code::INTERNAL_ERROR,
            Some(&loc),
            format!(
                "An unexpected problem was encountered attempting to validate the specification for {}",
                name
            ),
        );
    }
}

/// The PlusCal translation checks `SpecObj.loadSpec` does for a loaded spec
/// (`events` from [`crate::with_load_log`]): the root module, then each
/// extended module whenever an EXTENDS of it is resolved.
pub fn validate_translations(
    ms: &ModuleSet,
    events: &[LoadEvent],
    errors: &mut Errors,
    tool_out: &mut dyn FnMut(&str),
) {
    let root = ms.root.clone();
    let names = std::iter::once(&root).chain(events.iter().filter_map(|e| match e {
        LoadEvent::Extends { module } => Some(module),
        _ => None,
    }));
    for n in names {
        if let Some((text, b, e)) = module_text(ms, n) {
            validate_parse_unit(n, &text, b, e, errors, tool_out);
        }
    }
}

/// What `SANY.frontEndParse` logs (at INFO level and above) when TLC's
/// `SpecProcessor` parses a spec loaded by [`crate::load_with_extra`]
/// (`events` from [`crate::with_load_log`], the root module's "Parsing
/// file" first): the "Parsing file" lines, what the PlusCal translation
/// checks print (the root module's right after it is parsed, the extended
/// modules' after all modules are parsed) and the parsing phase's warnings.
/// `ms` is `None` if loading failed (then only the "Parsing file" lines).
/// Returns the warnings and whether one was treated as an error.
pub fn tlc_parse_phase(
    ms: Option<&ModuleSet>,
    events: &[LoadEvent],
    file_name: &str,
    ctl: &MessageControls,
    out: &mut dyn FnMut(&str),
) -> (bool, Errors) {
    let mut parse_lines = events.iter().filter_map(|e| match e {
        LoadEvent::Parse { module, source } => Some(parsing_file_line(module, source)),
        LoadEvent::Extends { .. } => None,
    });
    let mut errors = Errors::new();
    let Some(ms) = ms else {
        parse_lines.for_each(|l| out(&l));
        return (false, errors);
    };
    if let Some(l) = parse_lines.next() {
        out(&l);
    }
    if let Some((text, b, e)) = module_text(ms, &ms.root) {
        validate_parse_unit(&ms.root, &text, b, e, &mut errors, out);
    }
    parse_lines.for_each(|l| out(&l));
    for e in events {
        if let LoadEvent::Extends { module } = e {
            if let Some((text, b, e)) = module_text(ms, module) {
                validate_parse_unit(module, &text, b, e, &mut errors, out);
            }
        }
    }
    let mut logged = vec![];
    let elevated = syntax_warnings_report(file_name, &errors, ctl, &mut logged);
    for l in &logged {
        out(&l.text);
    }
    (elevated, errors)
}

/// What `SANY.frontEndSemanticAnalysis` and `frontEndLinting` log for
/// `rep`: per module "Semantic processing of module M" and its warnings and
/// errors, then the "Linting of module M" lines and the linter's warnings.
pub fn semantic_phase_output(rep: &semantic::SanyReport, out: &mut dyn FnMut(&str)) {
    for (m, logged) in &rep.modules {
        out(&format!("Semantic processing of module {}", m));
        for l in logged {
            out(&l.text);
        }
    }
    if rep.linted {
        for m in &rep.lint_modules {
            out(&format!("Linting of module {}", m));
        }
        for l in &rep.lint_output {
            out(&l.text);
        }
    }
}

/// `SANY.frontEndParse`'s report of the parsing phase's warnings
/// ("Warnings (n) during syntax parsing of ..."). Returns whether a warning
/// was treated as an error.
pub fn syntax_warnings_report(
    file_name: &str,
    warnings: &Errors,
    ctl: &MessageControls,
    out: &mut Vec<Logged>,
) -> bool {
    let visible = ctl.visible(warnings.warning_details());
    if visible.is_empty() {
        return false;
    }
    out.push(Logged::warning(format!(
        "Warnings ({}) during syntax parsing of {}:\n\n",
        visible.len(),
        file_name
    )));
    ctl.report(out, &visible)
}

// ------------------------------------------------------------ SANY.parse

/// `new TLAplusParser(out, source).parse()`: parses the text of one module,
/// logging the parse error report (`***Parse Error***`, ...) to `out` at
/// ERROR level as SANY's parser does. `None` if parsing failed.
pub fn parse_module_text(
    out: &mut dyn SanyOutput,
    source: &str,
    file: &str,
) -> Option<crate::ast::Module> {
    match crate::parse_source(source, file) {
        Ok(m) => Some(m),
        Err(e) => {
            out.log(LogLevel::Error, e.sany_report.as_deref().unwrap_or(&e.msg));
            None
        }
    }
}

/// `SANY.parse(spec, fileName, out, settings)`: parses the spec, then
/// (per `settings`) does semantic analysis, level checking and linting,
/// logging to `out`. The results are left in `spec`.
pub fn parse(
    spec: &mut SpecObj,
    out: &mut dyn SanyOutput,
    settings: &SanySettings,
) -> SanyExitCode {
    if front_end_parse(spec, out, settings).is_err() {
        return SanyExitCode::Error;
    }
    if settings.do_semantic_analysis {
        front_end_semantic_analysis(spec, out, settings);
    }
    if settings.do_strict_error_codes {
        SanyExitCode::from_code(spec.error_level).unwrap_or(SanyExitCode::Error)
    } else {
        SanyExitCode::Ok
    }
}

/// The text SANY logs when loading the spec failed.
fn parse_failure_text(spec: &SpecObj, e: &crate::FrontError) -> String {
    let base = spec
        .file_name
        .strip_suffix(".tla")
        .unwrap_or(&spec.file_name);
    match crate::sany_parse_failure_output(base, e) {
        Some(out) => out
            .replacen(
                &format!("Fatal errors while parsing TLA+ spec in file {}\n", base),
                &format!(
                    "Fatal errors while parsing TLA+ spec in file {}\n",
                    spec.file_name
                ),
                1,
            )
            .to_string(),
        None => e.to_string(),
    }
}

/// `SANY.frontEndParse`: loads (parses) all modules of the spec.
fn front_end_parse(
    spec: &mut SpecObj,
    out: &mut dyn SanyOutput,
    settings: &SanySettings,
) -> Result<(), ()> {
    let fail = |spec: &mut SpecObj| {
        spec.error_level = SanyExitCode::SyntaxParsingFailure.code();
        Err(())
    };
    let Some(root) = spec.find_root() else {
        let name = module_name_of(&spec.file_name);
        let msg = format!("Cannot find source file for module {}", name);
        out.log(
            LogLevel::Error,
            &format!(
                "\nFatal errors while parsing TLA+ spec in file {}\n\nUnknown location\n\n{}\n*** Errors: 1\n\nUnknown location\n\n{}\n\n",
                spec.file_name, msg, msg
            ),
        );
        return fail(spec);
    };
    let (root_path, parsed) = match &root {
        RootFile::Disk(p) => {
            out.log(
                LogLevel::Info,
                &parsing_file_line("", &ModuleSource::File(p.clone())),
            );
            let parsed = crate::parse_file(p).and_then(|m| {
                crate::check_file_name(&m, p)?;
                Ok(m)
            });
            (p.clone(), parsed)
        }
        RootFile::Bundled(n, src) => {
            out.log(
                LogLevel::Info,
                &parsing_file_line(n, &ModuleSource::Bundled),
            );
            let f = format!("{}.tla", n);
            (PathBuf::from(&f), crate::parse_source(src, &f))
        }
    };
    let root_module = match parsed {
        Ok(m) => m,
        Err(e) => {
            out.log(LogLevel::Error, &parse_failure_text(spec, &e));
            return fail(spec);
        }
    };
    let ctl = settings.controls();
    let mut parse_errors = Errors::new();
    // The root module's translation is validated right after it is parsed.
    if settings.validate_pcal_translation {
        if let RootFile::Disk(p) = &root {
            if let Ok(text) = std::fs::read_to_string(p) {
                let lines = pcal::trans::read_lines(&text);
                let (b, e) = (
                    root_module.span.line as usize,
                    root_module.span.end_line as usize,
                );
                let name = root_module.name.clone();
                validate_parse_unit(&name, &lines, b, e, &mut parse_errors, &mut |l| {
                    out.tool_out(l)
                });
            }
        }
    }
    let display = tla_file_name(&spec.file_name);
    let search = spec.resolver_dirs();
    let (loaded, events) = crate::with_load_log(|| {
        crate::load_root_with_search_path(root_module, &root_path, &display, search)
    });
    let mut deferred: Vec<String> = vec![];
    for ev in &events {
        match ev {
            LoadEvent::Parse { module, source } => {
                out.log(LogLevel::Info, &parsing_file_line(module, source))
            }
            LoadEvent::Extends { module } => deferred.push(module.clone()),
        }
    }
    let ms = match loaded {
        Ok(ms) => ms,
        Err(e) => {
            spec.parse_errors = parse_errors;
            out.log(LogLevel::Error, &parse_failure_text(spec, &e));
            return fail(spec);
        }
    };
    if settings.validate_pcal_translation {
        for n in &deferred {
            if let Some((text, b, e)) = module_text(&ms, n) {
                validate_parse_unit(n, &text, b, e, &mut parse_errors, &mut |l| out.tool_out(l));
            }
        }
    }
    // Display the warnings, respecting suppressed/elevated codes.
    let mut logged = vec![];
    let elevated = syntax_warnings_report(&spec.file_name, &parse_errors, &ctl, &mut logged);
    log_all(out, &logged);
    if elevated {
        spec.error_level = SanyExitCode::SyntaxParsingFailure.code();
    }
    spec.parse_errors = parse_errors;
    spec.modules = Some(ms);
    Ok(())
}

/// `SANY.frontEndSemanticAnalysis` and `frontEndLinting`.
fn front_end_semantic_analysis(
    spec: &mut SpecObj,
    out: &mut dyn SanyOutput,
    settings: &SanySettings,
) {
    let Some(ms) = &spec.modules else { return };
    let rep = semantic::sany_report_opts(
        ms,
        &settings.controls(),
        ReportOptions {
            level_checking: settings.do_level_checking,
            linting: settings.do_linting,
            failed_before: spec.error_level != 0,
        },
    );
    for (m, logged) in &rep.modules {
        out.log_args(LogLevel::Info, "Semantic processing of module %s", &[m]);
        log_all(out, logged);
    }
    if rep.linted {
        for m in &rep.lint_modules {
            out.log_args(LogLevel::Info, "Linting of module %s", &[m]);
        }
        log_all(out, &rep.lint_output);
    }
    if rep.failed {
        spec.error_level = SanyExitCode::SemanticAnalysisOrLevelCheckingFailure.code();
    }
    spec.semantic_errors = rep.errors;
}

// --------------------------------------------------------- command line

/// `SANY.printUsage`
pub fn usage() -> String {
    const B: &str = "\x1b[1m";
    const I: &str = "\x1b[3m";
    const R: &str = "\x1b[0m";
    let codes = "Message codes can be found in https://github.com/tlaplus/tlaplus/blob/master/tlatools/org.lamport.tlatools/src/tla2sany/semantic/ErrorCode.java#L38";
    let mut s = String::from("\n");
    s.push_str(&format!("{B}NAME{R}\n\n"));
    s.push_str(&format!(
        "\tSANY - provides parsing, semantic analysis, and level-checking for a TLA+ spec - {}\n\n\n",
        crate::SANY_VERSION
    ));
    s.push_str(&format!("{B}SYNOPSIS{R}\n\n"));
    s.push_str(&format!(
        "\t{B}SANY{R} [{B}-dls{R}] [{B}-error-codes{R}] [{B}-messagesAsErrors{R} {I}codes{R}] [{B}-suppressMessages{R} {I}codes{R}] FILE...\n\n"
    ));
    s.push_str(&format!("{B}DESCRIPTION{R}\n\n"));
    s.push_str(&format!(
        "\t{B}SANY{R} is a parser and syntax checker for TLA+ specifications.\n\tIt catches parsing errors and some \"semantic\" errors such as\n\tpriming an expression containing primed variables.\n\n"
    ));
    s.push_str(&format!("{B}OPTIONS{R}\n\n"));
    let opts: [(&str, &str, &str); 6] = [
        ("-d", "", "Opens the semantic graph explorer prompt. The prompt accepts the following commands:\n'cst' Prints out the concrete syntax tree.\n'dot' Emits the semantic graph to a ModuleName.dot file in the DOT graph description language.\n'mt'  Prints the module table, a list of all imported modules and their top-level definitions.\n'mt*' Prints the extended module table including built-in operator definitions.\n\nOptionally, skip the prompt and run a command directly by appending it like 'SANY -d ModuleName.tla cst'"),
        ("-error-codes", "", "Return a descriptive exit code in case of error.\n\n'2' Error during parsing.\n'4' Error during semantic analysis or level-checking."),
        ("-l", "", "Turns off level-checking."),
        ("-messagesAsErrors", "codes", "Treat specific message codes as errors; comma-separated list of message codes.\nWhen triggered, SANY exits with failure.\nMESSAGE_CODES"),
        ("-s", "", "Turns off semantic analysis and level-checking."),
        ("-suppressMessages", "codes", "Suppress specific messages; comma-separated list of message codes.\nSuppressed messages are not printed and do not cause SANY to fail.\nErrors cannot be suppressed.\n MESSAGE_CODES"),
    ];
    for (opt, arg, desc) in opts {
        if arg.is_empty() {
            s.push_str(&format!("\t{B}{opt}{R}\n"));
        } else {
            s.push_str(&format!("\t{B}{opt}{R} {I}{arg}{R}\n"));
        }
        for l in desc.replace("MESSAGE_CODES", codes).split('\n') {
            s.push_str(&format!("\t\t{}\n", l));
        }
    }
    s.push('\n');
    s
}

/// `ErrorCode.fromStandardValue` and the code's severity: `None` if the
/// code is not a SANY message code.
fn message_code(token: &str) -> Result<u32, &'static str> {
    let code: i32 = token.parse().map_err(|_| "not an integer")?;
    let code = u32::try_from(code).map_err(|_| "unknown message code")?;
    // ErrorCode.GENERAL is TLC's EC.GENERAL (1000).
    if code == 1000 || semantic::is_standard_value(code) {
        Ok(code)
    } else {
        Err("unknown message code")
    }
}

/// `SANY.SANYmain0(args)`: the `SANY` command line, printing to `out`
/// (`ToolIO.out`; `ToolIO.err` for the errors when the environment variable
/// `tla2sany.drivers.SANY.errors2stderr` is `true`, which is `err`).
pub fn sany_main0(
    args: &[String],
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Result<(), SanyExitException> {
    if args.is_empty() {
        let _ = write!(out, "{}", usage());
        return Err(SanyExitException::new(
            SanyExitCode::Error,
            "No arguments provided",
        ));
    }
    let mut do_semantic_analysis = true;
    let mut do_level_checking = true;
    let mut do_linting = true;
    let mut do_strict_error_codes = false;
    let mut suppressed: HashSet<u32> = HashSet::new();
    let mut as_errors: HashSet<u32> = HashSet::new();
    let mut i = 0;
    while i < args.len() && args[i].starts_with('-') {
        let a = args[i].as_str();
        let lower = a.to_lowercase();
        match a {
            "-S" | "-s" => do_semantic_analysis = !do_semantic_analysis,
            "-L" | "-l" => do_level_checking = !do_level_checking,
            "-G" | "-g" => do_linting = !do_linting,
            // The semantic graph explorer is not ported; `-d` is accepted.
            "-D" | "-d" => {}
            // Accepted to avoid breaking existing scripts but ignored.
            "-STAT" | "-stat" => {}
            _ if lower == "-error-codes" => do_strict_error_codes = true,
            _ if lower == "-suppressmessages" || lower == "-messagesaserrors" => {
                let suppress = lower == "-suppressmessages";
                let flag = if suppress {
                    "-suppressMessages"
                } else {
                    "-messagesAsErrors"
                };
                i += 1;
                if i >= args.len() {
                    let _ = writeln!(
                        out,
                        "Error: {} requires a comma-separated list of codes.",
                        flag
                    );
                    return Err(SanyExitException::new(
                        SanyExitCode::Error,
                        format!("{} requires an argument", flag),
                    ));
                }
                for token in args[i].split(',') {
                    let token = token.trim();
                    match message_code(token) {
                        Ok(code) => {
                            if suppress && semantic::severity(code) == semantic::ErrorLevel::Error {
                                let _ = writeln!(
                                    out,
                                    "Error: -suppressMessages: code {} is an error and cannot be suppressed.",
                                    token
                                );
                                return Err(SanyExitException::new(
                                    SanyExitCode::Error,
                                    format!("-suppressMessages: unsuppressable code: {}", token),
                                ));
                            }
                            if suppress {
                                suppressed.insert(code);
                            } else {
                                as_errors.insert(code);
                            }
                        }
                        Err(what) => {
                            let _ = writeln!(out, "Error: {}: {}: {}", flag, what, token);
                            let short = if what == "not an integer" {
                                "not an integer"
                            } else {
                                "unknown code"
                            };
                            return Err(SanyExitException::new(
                                SanyExitCode::Error,
                                format!("{}: {}: {}", flag, short, token),
                            ));
                        }
                    }
                }
            }
            _ if lower == "-help" => {
                let _ = write!(out, "{}", usage());
                return Ok(());
            }
            _ => {
                let _ = writeln!(out, "Invalid option: {}", a);
                let _ = writeln!(out, "Try 'SANY -help' for more information.");
                return Err(SanyExitException::new(
                    SanyExitCode::Error,
                    format!("Invalid option: {}", a),
                ));
            }
        }
        i += 1;
    }
    if i == args.len() {
        let _ = writeln!(out, "At least 1 filename is required.");
        let _ = writeln!(out, "Try 'SANY -help' for more information.");
        return Err(SanyExitException::new(
            SanyExitCode::Error,
            "No filename provided",
        ));
    }
    // -suppressMessages and -messagesAsErrors must not intersect.
    let mut both: Vec<u32> = suppressed.intersection(&as_errors).copied().collect();
    if !both.is_empty() {
        both.sort_unstable();
        let names: Vec<String> = both.iter().map(|c| error_code_name(*c)).collect();
        let set = format!("[{}]", names.join(", "));
        let _ = writeln!(
            out,
            "Error: The following codes were set to both -suppressMessages and -messagesAsErrors: {}",
            set
        );
        return Err(SanyExitException::new(
            SanyExitCode::Error,
            format!(
                "Options -suppressMessages and -messagesAsErrors overlap for codes: {}",
                set
            ),
        ));
    }
    let errors2stderr = std::env::var("tla2sany.drivers.SANY.errors2stderr")
        .is_ok_and(|v| v.eq_ignore_ascii_case("true"));
    let mut log = OutErrSanyOutput::new(
        out,
        if errors2stderr { Some(err) } else { None },
        LogLevel::Info,
        LogLevel::Error,
    );
    for file in &args[i..] {
        log.log_args(
            LogLevel::Info,
            "\n****** SANY2 %s\n",
            &[&crate::SANY_VERSION],
        );
        let mut spec = SpecObj::new(file, None);
        if spec.find_root().is_none() {
            let dirs: Vec<String> = crate::library_paths()
                .iter()
                .map(|d| d.display().to_string())
                .collect();
            log.tool_out(&format!(
                "File does not exist: {} while looking in these directories: {}, {}, classpath:/tla2sany/StandardModules, classpath:/",
                cwd().join(".").join(tla_file_name(file)).display(),
                cwd().display(),
                dirs.join(", ")
            ));
            log.log_args(
                LogLevel::Error,
                "Cannot find the specified file %s.",
                &[file],
            );
            return Err(SanyExitException::new(
                SanyExitCode::Error,
                format!("Cannot find file: {}", file),
            ));
        }
        let settings = SanySettings::with_strict_error_codes(
            do_strict_error_codes,
            do_semantic_analysis,
            do_level_checking,
            do_linting,
            true,
            suppressed.clone(),
            as_errors.clone(),
        );
        let result = parse(&mut spec, &mut log, &settings);
        if result != SanyExitCode::Ok {
            return Err(SanyExitException::new(
                result,
                format!("Frontend returned error code: {}", result.code()),
            ));
        }
    }
    Ok(())
}

/// The `ErrorCode` enum constant's name (as Java prints a `Set<ErrorCode>`).
fn error_code_name(code: u32) -> String {
    semantic::error_code_name(code)
        .map(str::to_string)
        .unwrap_or_else(|| code.to_string())
}

/// `SANY.SANYmain(args)` (`java tla2sany.SANY`): runs the command line on
/// standard output and returns the process exit code.
pub fn main_with_args(args: &[String]) -> i32 {
    let stdout = std::io::stdout();
    let stderr = std::io::stderr();
    let mut out = stdout.lock();
    let mut err = stderr.lock();
    let r = sany_main0(args, &mut out, &mut err);
    let _ = out.flush();
    match r {
        Ok(()) => 0,
        Err(e) => e.exit_code() & 0xFF,
    }
}

/// Helper for callers that run the PlusCal checks themselves (TLC): the
/// parse-phase warnings of a loaded spec as SANY logs them, and whether one
/// was treated as an error.
pub fn translation_warnings(
    ms: &ModuleSet,
    events: &[LoadEvent],
    file_name: &str,
    ctl: &MessageControls,
    tool_out: &mut dyn FnMut(&str),
) -> (Vec<Logged>, bool, Errors) {
    let mut errors = Errors::new();
    validate_translations(ms, events, &mut errors, tool_out);
    let mut logged = vec![];
    let elevated = syntax_warnings_report(file_name, &errors, ctl, &mut logged);
    (logged, elevated, errors)
}

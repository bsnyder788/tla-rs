//! `formatter.TLAPlusFormatter` and `formatter.SANYWrapper`.
//!
//! SANY's front end is tla-front (`tla_front::load` + the semantic
//! analysis); the syntax tree of the root module is then built by
//! [`crate::st`].

use crate::builder::Builder;
use crate::compare::{compare, AstResult};
use crate::config::FormatConfig;
use crate::st::Tree;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// The exceptions the Java formatter throws.
#[derive(Clone, Debug)]
pub enum FormatError {
    /// `IOException` (message).
    Io(String),
    /// `SanyFrontendException`: its message is the `FrontEndException`'s
    /// `toString()`.
    Frontend(String),
    /// `SanySyntaxException(parseErrors.toString())`.
    Syntax(String),
    /// `SanySemanticException(semanticErrors.toString())`.
    Semantic(String),
    /// `SanyException("Unknown SANY error ...")`.
    Sany(String),
    /// `AstVerificationException`.
    AstVerification(AstResult),
    /// A SANY exception thrown while re-parsing the formatted output (Java
    /// does not catch these in `verifyAstPreservation`).
    Verify(Box<FormatError>),
}

impl FormatError {
    /// Java `getMessage()`.
    pub fn message(&self) -> String {
        match self {
            FormatError::Io(m)
            | FormatError::Frontend(m)
            | FormatError::Syntax(m)
            | FormatError::Semantic(m)
            | FormatError::Sany(m) => m.clone(),
            FormatError::AstVerification(r) => r.format_diagnostic(),
            FormatError::Verify(e) => e.message(),
        }
    }
    /// The Java exception class.
    pub fn class_name(&self) -> &'static str {
        match self {
            FormatError::Io(_) => "java.io.IOException",
            FormatError::Frontend(_) => "formatter.exceptions.SanyFrontendException",
            FormatError::Syntax(_) => "formatter.exceptions.SanySyntaxException",
            FormatError::Semantic(_) => "formatter.exceptions.SanySemanticException",
            FormatError::Sany(_) => "formatter.exceptions.SanyException",
            FormatError::AstVerification(_) => "formatter.exceptions.AstVerificationException",
            FormatError::Verify(e) => e.class_name(),
        }
    }
}

impl std::fmt::Display for FormatError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message())
    }
}

/// Java `File.getAbsolutePath()` (no normalization).
pub fn absolute(p: &Path) -> PathBuf {
    if p.is_absolute() {
        return p.to_path_buf();
    }
    match std::env::current_dir() {
        Ok(d) => d.join(p),
        Err(_) => p.to_path_buf(),
    }
}

/// `SANYWrapper.load(file)`: run SANY's front end on the spec (its
/// directory and the `TLA_LIBRARY` directories as library paths) and return
/// the syntax tree of the root module.
pub fn sany_load(file: &Path) -> Result<Tree, FormatError> {
    let abs = absolute(file);
    // SpecObj.loadSpec: parse the root module, validate its PlusCal
    // translation, then load (and validate) the modules it extends.
    let root = tla_front::parse_file(&abs).map_err(|e| front_error(&abs, &e))?;
    let mut parse_errors = tla_front::semantic::Errors::new();
    // (A root module named unlike its file is rejected before validation.)
    if abs
        .file_stem()
        .map(|s| s.to_string_lossy() == root.name.as_str())
        == Some(true)
    {
        validate_pcal(
            &abs,
            &root.name,
            root.span.line,
            root.span.end_line,
            &mut parse_errors,
        );
    }
    let ms = match tla_front::load(&abs, &[]) {
        Ok(ms) => ms,
        Err(e) => return Err(front_error(&abs, &e)),
    };
    let extended: std::collections::HashSet<&str> = ms
        .modules
        .values()
        .flat_map(|m| m.extends.iter().map(|s| s.as_str()))
        .collect();
    for name in &ms.order {
        if *name == ms.root || !extended.contains(name.as_str()) {
            continue;
        }
        if let Some(m) = ms.get_parsed(name) {
            let f = Path::new(&*m.file);
            if f.is_file() {
                validate_pcal(f, &m.name, m.span.line, m.span.end_line, &mut parse_errors);
            }
        }
    }
    if parse_errors.is_failure() {
        return Err(FormatError::Syntax(parse_errors.to_string()));
    }
    let rep = tla_front::semantic::sany_report(&ms);
    if rep.errors.is_failure() {
        return Err(FormatError::Semantic(rep.errors.to_string()));
    }
    if rep.failed {
        return Err(FormatError::Sany(
            "Unknown SANY error (error level=3)".to_string(),
        ));
    }
    let src = read_lossy(&abs).map_err(FormatError::Io)?;
    crate::st::parse(&src).map_err(FormatError::Io)
}

/// `SpecObj.validateParseUnit`: check the PlusCal algorithm of a module
/// against its translation (the translator prints its messages to stdout).
fn validate_pcal(
    file: &Path,
    module: &str,
    begin: u32,
    end: u32,
    errors: &mut tla_front::semantic::Errors,
) {
    use pcal::validator::{validate_file, ValidationResult as V};
    let text = match read_lossy(file) {
        Ok(t) => t,
        Err(e) => {
            errors.add(
                4003,
                Some(&format!("In module {}", module)),
                format!(
                    "Encountered an exception while attempt to validate {} - {}",
                    absolute(file).display(),
                    e
                ),
            );
            return;
        }
    };
    let r = validate_file(&text, begin as i32, end as i32);
    let _ = std::io::Write::flush(&mut std::io::stdout());
    let loc = format!("In module {}", module);
    if r.contains(&V::TlaDivergenceExists) && r.contains(&V::PcalDivergenceExists) {
        errors.add(
            4803,
            Some(&loc),
            format!(
                "Both the PlusCal algorithm and its TLA+ translation in module {} have changed since the last translation.",
                module
            ),
        );
    } else if r.contains(&V::TlaDivergenceExists) {
        errors.add(
            4805,
            Some(&loc),
            format!(
                "The TLA+ translation in module {} has changed since its last translation.",
                module
            ),
        );
    } else if r.contains(&V::PcalDivergenceExists) {
        errors.add(
            4804,
            Some(&loc),
            format!(
                "The PlusCal algorithm in module {} has changed since its last translation.",
                module
            ),
        );
    } else if r.contains(&V::ErrorEncountered) {
        errors.add(
            4003,
            Some(&loc),
            format!(
                "An unexpected problem was encountered attempting to validate the specification for {}",
                module
            ),
        );
    }
}

/// The `SpecObj` parse errors of a module that could not be loaded.
fn front_error(root: &Path, e: &tla_front::FrontError) -> FormatError {
    const CNP: &str = "\n\nCould not parse module ";
    match &e.sany_fatal {
        Some(f) if f.starts_with("In module ") && f.contains(CNP) => {
            // "In module M\n\nCould not parse module M from file F": SANY
            // names the file by the path it opened.
            let module = f["In module ".len()..]
                .split('\n')
                .next()
                .unwrap_or("")
                .to_string();
            let p = Path::new(&e.file);
            let file = if p.is_absolute() {
                p.to_path_buf()
            } else if p.file_stem() == root.file_stem() {
                root.to_path_buf()
            } else {
                absolute(p)
            };
            FormatError::Syntax(format!(
                "*** Errors: 1\n\nIn module {}{}{} from file {}\n\n\n",
                module,
                CNP,
                module,
                file.display()
            ))
        }
        Some(f) => FormatError::Syntax(format!("*** Errors: 1\n\n{}\n\n\n", f)),
        None => FormatError::Syntax(format!(
            "*** Errors: 1\n\nUnknown location\n\n{}\n\n\n",
            e.msg
        )),
    }
}

fn read_lossy(p: &Path) -> Result<String, String> {
    match std::fs::read(p) {
        Ok(b) => Ok(String::from_utf8_lossy(&b).into_owned()),
        Err(e) => Err(e.to_string()),
    }
}

/// Java `Files.readString`: UTF-8, malformed input is an `IOException`.
fn read_string(p: &Path) -> Result<String, FormatError> {
    let b = std::fs::read(p).map_err(|e| FormatError::Io(e.to_string()))?;
    String::from_utf8(b).map_err(|_| FormatError::Io("Input length = 1".into()))
}

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// `Files.createTempDirectory(prefix)`.
fn create_temp_dir(prefix: &str) -> Result<PathBuf, FormatError> {
    let base = std::env::temp_dir();
    loop {
        let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let d = base.join(format!(
            "{}{}{}{}",
            prefix,
            std::process::id(),
            nanos % 1_000_000_007,
            n
        ));
        match std::fs::create_dir(&d) {
            Ok(()) => return Ok(d),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(FormatError::Io(e.to_string())),
        }
    }
}

/// `TLAPlusFormatter.getModuleName`: the regex `----\s?MODULE\s+(\w+)\s?----`
/// or "Spec".
pub fn module_name(spec: &str) -> String {
    let b: Vec<char> = spec.chars().collect();
    let ws = |c: char| matches!(c, ' ' | '\t' | '\n' | '\u{b}' | '\u{c}' | '\r');
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let starts = |i: usize, s: &str| {
        let s: Vec<char> = s.chars().collect();
        i + s.len() <= b.len() && b[i..i + s.len()] == s[..]
    };
    for i in 0..b.len() {
        if !starts(i, "----") {
            continue;
        }
        let mut j = i + 4;
        let mut opts = vec![j];
        if j < b.len() && ws(b[j]) {
            opts.push(j + 1);
        }
        // `\s?` is greedy: try with the whitespace first.
        opts.reverse();
        for &k in &opts {
            if !starts(k, "MODULE") {
                continue;
            }
            j = k + 6;
            let mut m = j;
            while m < b.len() && ws(b[m]) {
                m += 1;
            }
            if m == j {
                continue;
            }
            // `\s+` then `(\w+)`, backtracking over the whitespace run is
            // never needed (`\w` and `\s` are disjoint).
            let ns = m;
            let mut ne = ns;
            while ne < b.len() && word(b[ne]) {
                ne += 1;
            }
            if ne == ns {
                continue;
            }
            // `(\w+)` may give back characters for `\s?----` to match.
            for end in (ns + 1..=ne).rev() {
                let mut p = end;
                if starts(p, "----") || (p < b.len() && ws(b[p]) && starts(p + 1, "----")) {
                    let _ = &mut p;
                    return b[ns..end].iter().collect();
                }
            }
        }
    }
    "Spec".to_string()
}

/// `formatter.TLAPlusFormatter`.
pub struct TlaPlusFormatter {
    /// The syntax tree of the spec (`root`).
    pub root: Tree,
    output: String,
}

impl TlaPlusFormatter {
    /// `new TLAPlusFormatter(File, FormatConfig, verifyAst)`.
    pub fn from_file(
        spec: &Path,
        config: &FormatConfig,
        verify_ast: bool,
    ) -> Result<TlaPlusFormatter, FormatError> {
        let config = config.copy();
        let root = sany_load(spec)?;
        let mut f = TlaPlusFormatter {
            root,
            output: String::new(),
        };
        f.format(spec, &config, verify_ast)?;
        Ok(f)
    }

    /// `new TLAPlusFormatter(String, FormatConfig, verifyAst)`: the spec is
    /// stored in a temporary file named after its module (or `Spec.tla`).
    pub fn from_string(
        spec: &str,
        config: &FormatConfig,
        verify_ast: bool,
    ) -> Result<TlaPlusFormatter, FormatError> {
        let dir = create_temp_dir("sanyimp")?;
        let file = dir.join(format!("{}.tla", module_name(spec)));
        let r = std::fs::write(&file, spec)
            .map_err(|e| FormatError::Io(e.to_string()))
            .and_then(|_| TlaPlusFormatter::from_file(&file, config, verify_ast));
        let _ = std::fs::remove_dir_all(&dir);
        r
    }

    /// `new TLAPlusFormatter(String)` with the default configuration and
    /// verification.
    pub fn from_str_default(spec: &str) -> Result<TlaPlusFormatter, FormatError> {
        TlaPlusFormatter::from_string(spec, &FormatConfig::default(), true)
    }

    pub fn output(&self) -> &str {
        &self.output
    }

    fn format(
        &mut self,
        spec: &Path,
        config: &FormatConfig,
        verify_ast: bool,
    ) -> Result<(), FormatError> {
        let content = read_string(spec)?;
        let tree = &self.root;
        let mz = tree.zero(tree.root).unwrap_or(&[]);
        let start = tree.begin_line(mz[0]);
        let end = tree.begin_line(mz[3]);
        let (pre, post) = pre_and_post_sections(&content, start, end);
        let mut b = Builder::new(tree, config);
        b.set_original_source(&content);
        let doc = b.build(Some(tree.root));
        self.output = format!("{}{}{}", pre, doc.render(config.line_width()), post);
        if verify_ast {
            self.verify(spec)?;
        }
        Ok(())
    }

    /// `verifyAstPreservation`: re-parse the output (next to copies of the
    /// spec's sibling modules) and compare the trees.
    fn verify(&self, spec: &Path) -> Result<(), FormatError> {
        let dir = create_temp_dir("sany-verify")?;
        let r = (|| {
            let abs = absolute(spec);
            if let Some(parent) = abs.parent() {
                if let Ok(rd) = std::fs::read_dir(parent) {
                    for e in rd.flatten() {
                        let name = e.file_name();
                        if name.to_string_lossy().ends_with(".tla") && e.path().is_file() {
                            std::fs::copy(e.path(), dir.join(&name))
                                .map_err(|e| FormatError::Io(e.to_string()))?;
                        }
                    }
                }
            }
            let vf = dir.join(spec.file_name().unwrap_or_default());
            std::fs::write(&vf, &self.output).map_err(|e| FormatError::Io(e.to_string()))?;
            let formatted = match sany_load(&vf) {
                Ok(t) => t,
                Err(FormatError::Frontend(m)) => {
                    return Err(FormatError::AstVerification(AstResult::failure(format!(
                        "Formatted output failed to parse: {}",
                        m
                    ))))
                }
                Err(e) => return Err(FormatError::Verify(Box::new(e))),
            };
            let res = compare(&self.root, self.root.root, &formatted, formatted.root);
            if !res.is_match() {
                return Err(FormatError::AstVerification(res));
            }
            Ok(())
        })();
        let _ = std::fs::remove_dir_all(&dir);
        r
    }
}

/// `getPreAndPostModuleSections`: the text before the module's first line
/// and after its last line (`spec.split("\\R")`, which drops trailing empty
/// strings).
fn pre_and_post_sections(spec: &str, start_line: i32, end_line: i32) -> (String, String) {
    let mut lines = split_lines(spec);
    while lines.last().map_or(false, |l| l.is_empty()) {
        lines.pop();
    }
    let mut pre = String::new();
    let mut post = String::new();
    let mut i = 0i64;
    while i < start_line as i64 - 1 {
        pre.push_str(lines.get(i as usize).copied().unwrap_or(""));
        pre.push('\n');
        i += 1;
    }
    let mut i = end_line as i64;
    while i < lines.len() as i64 {
        post.push('\n');
        post.push_str(lines[i as usize]);
        i += 1;
    }
    if spec.ends_with('\n') {
        post.push('\n');
    }
    (pre, post)
}

/// Split at Java's `\R` line breaks.
fn split_lines(s: &str) -> Vec<&str> {
    let mut v = vec![];
    let mut start = 0;
    let mut it = s.char_indices().peekable();
    while let Some((i, c)) = it.next() {
        let brk = match c {
            '\r' => {
                if let Some(&(_, '\n')) = it.peek() {
                    it.next();
                    Some(i + 2)
                } else {
                    Some(i + 1)
                }
            }
            '\n' | '\u{b}' | '\u{c}' | '\u{85}' | '\u{2028}' | '\u{2029}' => Some(i + c.len_utf8()),
            _ => None,
        };
        if let Some(next) = brk {
            v.push(&s[start..i]);
            start = next;
        }
    }
    v.push(&s[start..]);
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn module_names() {
        assert_eq!(module_name("---- MODULE Foo ----\n===="), "Foo");
        assert_eq!(module_name("-------- MODULE Foo_1 --------"), "Foo_1");
        assert_eq!(module_name("---- MODULE Foo  ----"), "Spec");
        assert_eq!(module_name("----MODULE Foo----"), "Foo");
        assert_eq!(module_name("nothing"), "Spec");
    }

    #[test]
    fn sections() {
        let (pre, post) = pre_and_post_sections("a\nb\n---- MODULE M ----\n====\nx\n", 3, 4);
        assert_eq!(pre, "a\nb\n");
        assert_eq!(post, "\nx\n");
    }
}

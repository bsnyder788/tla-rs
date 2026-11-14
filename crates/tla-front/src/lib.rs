//! TLA+ front end: a Rust port of SANY (the Syntactic Analyzer).
//!
//! Provides lexing, parsing, and module loading (resolution of EXTENDS and
//! INSTANCE'd modules from the spec directory and the bundled standard modules).

pub mod ast;
pub mod intern;
pub mod lexer;
pub mod parser;
pub mod selectors;
pub mod semantic;
pub mod varorder;

pub use varorder::java_variable_order;

use ast::{Module, Unit};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// Standard modules shipped with the tools (identical to SANY's StandardModules).
pub const STANDARD_MODULES: &[(&str, &str)] = &[
    ("Naturals", include_str!("../std/Naturals.tla")),
    ("Integers", include_str!("../std/Integers.tla")),
    ("Reals", include_str!("../std/Reals.tla")),
    ("Sequences", include_str!("../std/Sequences.tla")),
    ("FiniteSets", include_str!("../std/FiniteSets.tla")),
    ("Bags", include_str!("../std/Bags.tla")),
    ("TLC", include_str!("../std/TLC.tla")),
    ("TLCExt", include_str!("../std/TLCExt.tla")),
    ("Json", include_str!("../std/Json.tla")),
    ("Randomization", include_str!("../std/Randomization.tla")),
    ("RealTime", include_str!("../std/RealTime.tla")),
    ("Toolbox", include_str!("../std/Toolbox.tla")),
    ("_TLCTrace", include_str!("../std/_TLCTrace.tla")),
    ("_TLCTracePlain", include_str!("../std/_TLCTracePlain.tla")),
    (
        "_TLCActionTrace",
        include_str!("../std/_TLCActionTrace.tla"),
    ),
    ("_TLCTESpec", include_str!("../std/_TLCTESpec.tla")),
    ("_JsonTrace", include_str!("../std/_JsonTrace.tla")),
    ("_CBORTrace", include_str!("../std/_CBORTrace.tla")),
    ("_DotTrace", include_str!("../std/_DotTrace.tla")),
    ("_Possible", include_str!("../std/_Possible.tla")),
    (
        "_TLAPlusCounterExample",
        include_str!("../std/_TLAPlusCounterExample.tla"),
    ),
];

pub fn is_standard_module(name: &str) -> bool {
    STANDARD_MODULES.iter().any(|(n, _)| *n == name)
}

#[derive(Debug, Clone)]
pub struct FrontError {
    pub file: String,
    pub msg: String,
    pub line: u32,
    pub col: u32,
    /// For parse errors: SANY's report (`***Parse Error***` ... residual
    /// stack trace), or the lexical error message.
    pub sany_report: Option<String>,
    /// For fatal front-end errors: the error SANY records (`In module M` /
    /// `Could not parse module ...`, or the file-name mismatch).
    pub sany_fatal: Option<String>,
}

impl std::fmt::Display for FrontError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{} at line {}, column {} in {}",
            self.msg, self.line, self.col, self.file
        )
    }
}

/// All modules reachable from a root module, keyed by name.
pub struct ModuleSet {
    pub root: String,
    pub modules: HashMap<String, Rc<Module>>,
    /// Module names in the order they were loaded (root first).
    pub order: Vec<String>,
    pub search_path: Vec<PathBuf>,
    /// The root file, used for the "monolith spec" fallback (modules defined
    /// after the root module's closing `====` in the same file).
    pub root_file: Option<PathBuf>,
    /// The modules as parsed, before subexpression names were rewritten
    /// (`selectors::rewrite`); used by the semantic analysis.
    pub parsed: HashMap<String, Rc<Module>>,
}

impl ModuleSet {
    pub fn get(&self, name: &str) -> Option<&Rc<Module>> {
        self.modules.get(name)
    }

    /// The module as parsed (before `selectors::rewrite`).
    pub fn get_parsed(&self, name: &str) -> Option<&Rc<Module>> {
        self.parsed.get(name).or_else(|| self.modules.get(name))
    }
}

pub fn parse_file(path: &Path) -> Result<Module, FrontError> {
    let src = std::fs::read_to_string(path).map_err(|e| FrontError {
        sany_report: None,
        sany_fatal: None,
        file: path.display().to_string(),
        msg: format!("Cannot read file: {}", e),
        line: 0,
        col: 0,
    })?;
    parse_source(&src, &path.display().to_string())
}

pub fn parse_source(src: &str, file: &str) -> Result<Module, FrontError> {
    parser::parse_module(src, file).map_err(|e| {
        let rep = parser::take_sany_report().unwrap_or_else(|| e.msg.clone());
        let path = Path::new(file);
        let module = path
            .file_stem()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        let fname = path
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        let fatal = format!(
            "In module {}\n\nCould not parse module {} from file {}",
            module, module, fname
        );
        FrontError {
            file: file.to_string(),
            msg: e.msg,
            line: e.line,
            col: e.col,
            sany_report: Some(rep),
            sany_fatal: Some(fatal),
        }
    })
}

/// Library directories from the `TLA_LIBRARY` environment variable (the
/// counterpart of Java's `-DTLA-Library=` system property): entries separated
/// by the platform path separator (`:` on Unix, `;` on Windows).
pub fn library_paths() -> Vec<PathBuf> {
    match std::env::var_os("TLA_LIBRARY") {
        Some(v) => std::env::split_paths(&v)
            .filter(|p| !p.as_os_str().is_empty())
            .collect(),
        None => vec![],
    }
}

/// Load a root module from a file, then transitively load every module it
/// EXTENDS or INSTANCEs.
///
/// Search order mirrors `util/SimpleFilenameToStream` + `FileUtil.toIStream`:
/// the spec's directory, `extra_paths`, the `TLA_LIBRARY` directories, the
/// bundled standard modules, and finally (monolith specs) a module of that
/// name defined later in the root file itself.
pub fn load(root_file: &Path, extra_paths: &[PathBuf]) -> Result<ModuleSet, FrontError> {
    let root = parse_file(root_file)?;
    check_file_name(&root, root_file)?;
    let dir = root_file
        .parent()
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| PathBuf::from("."));
    let mut sp = vec![dir];
    sp.extend(extra_paths.iter().cloned());
    sp.extend(library_paths());
    let mut set = load_with(root, sp, Some(root_file.to_path_buf()))?;
    set.root_file = Some(root_file.to_path_buf());
    selectors::rewrite(&mut set);
    Ok(set)
}

pub fn load_from(root: Module, search_path: Vec<PathBuf>) -> Result<ModuleSet, FrontError> {
    load_with(root, search_path, None)
}

fn load_with(
    root: Module,
    search_path: Vec<PathBuf>,
    root_file: Option<PathBuf>,
) -> Result<ModuleSet, FrontError> {
    let mut set = ModuleSet {
        root: root.name.clone(),
        modules: HashMap::new(),
        order: vec![],
        search_path,
        root_file,
        parsed: HashMap::new(),
    };
    let root = Rc::new(root);
    register(&mut set, root.clone());
    let mut work = vec![root];
    while let Some(m) = work.pop() {
        for dep in deps(&m) {
            if set.modules.contains_key(&dep) {
                continue;
            }
            let md = Rc::new(
                find_module(&set.search_path, set.root_file.as_deref(), &dep, &m.file).map_err(
                    |mut e| {
                        if e.msg.starts_with("Cannot find source file") {
                            // SpecObj: "Cannot find source file for module X imported in module M."
                            let msg = format!(
                                "Cannot find source file for module {} imported in module {}.",
                                dep, m.name
                            );
                            e.sany_fatal = Some(format!("In module {}\n\n{}", m.name, msg));
                        }
                        e
                    },
                )?,
            );
            register(&mut set, md.clone());
            work.push(md);
        }
    }
    Ok(set)
}

fn register(set: &mut ModuleSet, m: Rc<Module>) {
    // Nested modules are visible globally by name as well.
    for u in &m.units {
        if let Unit::Module(inner) = u {
            register(set, inner.clone());
        }
    }
    if !set.modules.contains_key(&m.name) {
        set.order.push(m.name.clone());
        set.modules.insert(m.name.clone(), m);
    }
}

fn deps(m: &Module) -> Vec<String> {
    let mut out = m.extends.clone();
    fn walk(units: &[Unit], out: &mut Vec<String>) {
        for u in units {
            match u {
                Unit::Instance(i) => out.push(i.module.clone()),
                Unit::Def(d) => {
                    if let ast::DefKind::Inst { inst, .. } = &d.kind {
                        out.push(inst.module.clone());
                    }
                    collect_expr_instances(d, out);
                }
                Unit::Module(inner) => {
                    out.extend(inner.extends.iter().cloned());
                    walk(&inner.units, out);
                }
                _ => {}
            }
        }
    }
    walk(&m.units, &mut out);
    out
}

fn collect_expr_instances(d: &ast::OpDef, out: &mut Vec<String>) {
    // LET-level `M == INSTANCE X` definitions.
    use ast::{DefKind, ExprKind};
    fn walk(e: &ast::Expr, out: &mut Vec<String>) {
        if let ExprKind::Let(defs, body) = &e.kind {
            for d in defs {
                match &d.kind {
                    DefKind::Inst { inst, .. } => out.push(inst.module.clone()),
                    DefKind::Op { body, .. } | DefKind::Fun { body, .. } => walk(body, out),
                }
            }
            walk(body, out);
        }
    }
    if let DefKind::Op { body, .. } = &d.kind {
        walk(body, out);
    }
}

fn find_module(
    search_path: &[PathBuf],
    root_file: Option<&Path>,
    name: &str,
    from: &str,
) -> Result<Module, FrontError> {
    for dir in search_path {
        let p = dir.join(format!("{}.tla", name));
        if p.exists() {
            let m = parse_file(&p)?;
            check_file_name(&m, &p)?;
            return Ok(m);
        }
    }
    if let Some((_, src)) = STANDARD_MODULES.iter().find(|(n, _)| *n == name) {
        return parse_source(src, &format!("{}.tla", name));
    }
    if let Some(rf) = root_file {
        if let Ok(text) = std::fs::read_to_string(rf) {
            if let Some(src) = extract_monolith_module(&text, name) {
                return parse_source(&src, &rf.display().to_string());
            }
        }
    }
    Err(FrontError {
        file: from.to_string(),
        msg: format!("Cannot find source file for module {}", name),
        line: 0,
        col: 0,
        sany_report: None,
        sany_fatal: None,
    })
}

/// The text SANY (as run by TLC) prints when parsing fails: the parser's
/// report followed by `Fatal errors while parsing TLA+ spec in file ...`.
/// `root` is the root spec's module name.
pub fn sany_parse_failure_output(root: &str, e: &FrontError) -> Option<String> {
    let mut fatal = e.sany_fatal.clone()?;
    // The root file is named as given on the command line.
    if e.file == format!("{}.tla", root) {
        if let Some(f) = Path::new(&e.file)
            .file_name()
            .map(|f| f.to_string_lossy().into_owned())
        {
            fatal = fatal.replace(
                &format!("from file {}", f),
                &format!("from file {}", e.file),
            );
        }
    }
    let fatal = &fatal;
    let mut out = String::new();
    if let Some(rep) = &e.sany_report {
        out.push_str(rep);
        out.push('\n');
    }
    out.push_str(&format!(
        "\nFatal errors while parsing TLA+ spec in file {}\n\n",
        root
    ));
    out.push_str(fatal);
    out.push('\n');
    out.push_str(&format!("*** Errors: 1\n\n{}\n\n\n", fatal));
    Some(out)
}

/// `ParseUnit`: the top-level module of a file must be named like the file.
fn check_file_name(m: &Module, path: &Path) -> Result<(), FrontError> {
    let stem = path
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    if stem == m.name {
        return Ok(());
    }
    let msg = format!(
        "File name '{}' does not match the name '{}' of the top level module it contains.",
        stem, m.name
    );
    Err(FrontError {
        file: path.display().to_string(),
        msg: msg.clone(),
        line: 0,
        col: 0,
        sany_report: None,
        sany_fatal: Some(format!("Unknown location\n\n{}", msg)),
    })
}

/// Port of `util/MonolithSpecExtractor.module`: extract the lines from a
/// line matching `-----*\s*MODULE\s+<name>\s*----*` up to and including the
/// next line starting with `====`. Line numbers of the result are relative to
/// the extracted text, exactly as in Java (which writes it to a temp file).
pub fn extract_monolith_module(text: &str, name: &str) -> Option<String> {
    let mut out = String::new();
    let mut active = false;
    for line in text.lines() {
        if active && line.starts_with("====") {
            out.push_str(line);
            out.push('\n');
            break;
        }
        if !active && is_monolith_header(line, name) {
            active = true;
            out.push_str(line);
            out.push('\n');
            continue;
        }
        if active {
            out.push_str(line);
            out.push('\n');
        }
    }
    if active {
        Some(out)
    } else {
        None
    }
}

fn is_monolith_header(line: &str, name: &str) -> bool {
    // -----*\s*MODULE\s+NAME\s*----*   (whole line)
    let b = line.as_bytes();
    let mut i = 0;
    while i < b.len() && b[i] == b'-' {
        i += 1;
    }
    if i < 4 {
        return false;
    }
    let rest = line[i..].trim_start();
    let Some(rest) = rest.strip_prefix("MODULE") else {
        return false;
    };
    if !rest.starts_with(|c: char| c.is_whitespace()) {
        return false;
    }
    let Some(rest) = rest.trim_start().strip_prefix(name) else {
        return false;
    };
    let rest = rest.trim_start();
    let dashes = rest.bytes().take_while(|&c| c == b'-').count();
    dashes >= 3 && dashes == rest.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_all_standard_modules() {
        for (n, src) in STANDARD_MODULES {
            parse_source(src, n).unwrap_or_else(|e| panic!("{}: {}", n, e));
        }
    }
}

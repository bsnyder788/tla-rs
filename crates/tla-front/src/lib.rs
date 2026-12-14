//! TLA+ front end: a Rust port of SANY (the Syntactic Analyzer).
//!
//! Provides lexing, parsing, and module loading (resolution of EXTENDS and
//! INSTANCE'd modules from the spec directory and the bundled standard modules).

pub mod ast;
mod gen_expr;
mod generator;
pub mod incremental;
pub mod intern;
pub mod intern_java;
mod level;
pub mod lexer;
pub mod location;
pub mod parser;
pub mod sany;
pub mod selectors;
pub mod semantic;
pub mod st;
pub mod st_kinds;
pub mod varorder;
pub mod xml;
pub mod xsd;

pub use generator::ConstPlanEntry;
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

/// What module loading did, in order (`SpecObj.loadSpec`): the files it
/// parsed (`ParseUnit.parseFile`, "Parsing file ...") and the EXTENDS
/// relations it resolved (each one validates the extended module's PlusCal
/// translation, `SpecObj.validateParseUnit`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoadEvent {
    /// A module file is about to be parsed: the module's name and where it
    /// was found.
    Parse {
        module: String,
        source: ModuleSource,
    },
    /// A module named in an EXTENDS was resolved.
    Extends { module: String },
}

/// Where a module's source was found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModuleSource {
    /// A file in a directory of the search path (the path as looked up).
    File(PathBuf),
    /// One of the bundled standard modules ([`STANDARD_MODULES`]).
    Bundled,
    /// A module defined after the root module in the root file
    /// (`MonolithSpecExtractor`).
    Monolith(PathBuf),
}

thread_local! {
    static LOAD_LOG: std::cell::RefCell<Option<Vec<LoadEvent>>> =
        const { std::cell::RefCell::new(None) };
}

/// Runs `f` (which loads a spec on this thread) and returns the
/// [`LoadEvent`]s of the module loading it did.
pub fn with_load_log<R>(f: impl FnOnce() -> R) -> (R, Vec<LoadEvent>) {
    let saved = LOAD_LOG.with(|l| l.borrow_mut().replace(vec![]));
    let r = f();
    let events = LOAD_LOG.with(|l| std::mem::replace(&mut *l.borrow_mut(), saved));
    (r, events.unwrap_or_default())
}

fn log_load_event(e: LoadEvent) {
    LOAD_LOG.with(|l| {
        if let Some(v) = l.borrow_mut().as_mut() {
            v.push(e);
        }
    });
}

/// `tla2sany.drivers.SANY.version`.
pub const SANY_VERSION: &str = "Version 2.2 created 08 July 2020";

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
    /// Modules loaded with the spec without being extended by the root
    /// module ([`load_with_extra`]).
    pub injected: Vec<String>,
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
    parser::parse_module_interning(src, file).map_err(|e| {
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

/// `SANY.frontEndInitialize`: the built-in operators of `Context` (and the
/// classes they initialize) intern their names before any module is parsed.
pub fn sany_initialize() {
    intern::intern_all(intern_java::SANY_INIT);
}

/// `SpecObj.validateParseUnit` of the root module (the PlusCal `Validator`)
/// asks a syntax tree node for its location, which initializes `Location`
/// (`"--unknown--"`).
pub fn validate_parse_unit() {
    intern::intern("--unknown--");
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
    load_with_extra(root_file, extra_paths, &[])
}

/// [`load`], additionally loading the modules `extra` as if the root module
/// listed them as extendees (TLC's `ParameterizedSpecObj`: the modules of
/// `-dumpTrace`, `-loadTrace` and `-postCondition` are parsed with the spec
/// but not merged into the root module's namespace).
pub fn load_with_extra(
    root_file: &Path,
    extra_paths: &[PathBuf],
    extra: &[String],
) -> Result<ModuleSet, FrontError> {
    sany_initialize();
    log_load_event(LoadEvent::Parse {
        module: String::new(),
        source: ModuleSource::File(root_file.to_path_buf()),
    });
    // (A root module that cannot be parsed is reported with a `Location`.)
    let root = parse_file(root_file);
    validate_parse_unit();
    let root = root?;
    check_file_name(&root, root_file)?;
    let dir = root_file
        .parent()
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| PathBuf::from("."));
    let mut sp = vec![dir];
    sp.extend(extra_paths.iter().cloned());
    sp.extend(library_paths());
    let mut set = load_with(root, sp, Some(root_file.to_path_buf()), extra, None)?;
    set.root_file = Some(root_file.to_path_buf());
    intern_string_literals(&set);
    selectors::rewrite(&mut set);
    Ok(set)
}

/// Load the already parsed root module `root` (read from `root_file`),
/// searching modules in exactly `search_path` and then among the bundled
/// standard modules (SANY's `SimpleFilenameToStream` as `XMLExporter` sets
/// it up: no spec directory, no `TLA_LIBRARY`).
/// `root_display` is the root file's name as given (`ParseUnit.getFileName`).
pub fn load_root_with_search_path(
    root: Module,
    root_file: &Path,
    root_display: &str,
    search_path: Vec<PathBuf>,
) -> Result<ModuleSet, FrontError> {
    let mut set = load_with(
        root,
        search_path,
        Some(root_file.to_path_buf()),
        &[],
        Some(root_display.to_string()),
    )?;
    set.root_file = Some(root_file.to_path_buf());
    intern_string_literals(&set);
    selectors::rewrite(&mut set);
    Ok(set)
}

/// `TLCDebuggerExpression.resolveDependencies` (which TLC uses for the
/// module it generates for POSSIBLE): for each of `deps` that is not
/// `loaded`, parse it and then, recursively, its dependencies that are not
/// loaded; a module counts as loaded once all of its dependencies are (so a
/// module needed twice on the way is parsed twice). Only the parse order
/// matters here: the token images take their `UniqueString` tokens.
pub fn resolve_dependencies(
    deps: &[String],
    loaded: &mut std::collections::HashSet<String>,
    search_path: &[PathBuf],
    spec_file: &Path,
) {
    fn module_deps(m: &Module) -> Vec<String> {
        let mut out: Vec<String> = m.extends.clone();
        for u in &m.units {
            match u {
                ast::Unit::Instance(i) => out.push(i.module.clone()),
                ast::Unit::Def(d) => {
                    if let ast::DefKind::Inst { inst, .. } = &d.kind {
                        out.push(inst.module.clone());
                    }
                }
                _ => {}
            }
        }
        out
    }
    fn rec(
        name: &str,
        loaded: &mut std::collections::HashSet<String>,
        sp: &[PathBuf],
        rf: &Path,
        depth: usize,
    ) {
        if depth > 32 {
            return;
        }
        let Ok(m) = find_module(sp, Some(rf), name, "") else {
            return;
        };
        for d in module_deps(&m) {
            if !loaded.contains(&d) {
                rec(&d, loaded, sp, rf, depth + 1);
            }
        }
        loaded.insert(name.to_string());
    }
    for d in deps {
        if !loaded.contains(d) {
            rec(d, loaded, search_path, spec_file, 0);
        }
    }
}

/// Like [`load_from`], also finding modules that follow the root module in
/// `spec_file` (a monolith spec) for a generated root module.
pub fn load_generated(
    root: Module,
    search_path: Vec<PathBuf>,
    spec_file: &Path,
) -> Result<ModuleSet, FrontError> {
    let set = load_with(root, search_path, Some(spec_file.to_path_buf()), &[], None)?;
    intern_string_literals(&set);
    Ok(set)
}

pub fn load_from(root: Module, search_path: Vec<PathBuf>) -> Result<ModuleSet, FrontError> {
    let set = load_with(root, search_path, None, &[], None)?;
    intern_string_literals(&set);
    Ok(set)
}

/// Intern the contents of all string literals in the order SANY creates
/// their `StringNode`s: file modules in `SpecObj.semanticAnalysisVector`
/// order (`calculateDependencies`: extendees, then instancees, then the
/// module itself, starting from the root), and within a file in the order
/// the `Generator` visits the syntax tree. (Identifiers and numbers are
/// interned earlier, by the lexer, when the files are parsed.)
pub fn intern_string_literals(set: &ModuleSet) {
    // The Generator's static fields and constructor.
    intern::intern_all(intern_java::GENERATOR_INIT);
    for n in &semantic_order(set) {
        if let Some(m) = set.modules.get(n) {
            intern_module_strings(set, m);
        }
    }
}

/// SANY's `SpecObj.semanticAnalysisVector` (`calculateDependencies`): the
/// file modules in the order their semantic graphs are generated (extendees,
/// then instancees, then the module itself, starting from the root).
pub fn semantic_order(set: &ModuleSet) -> Vec<String> {
    use ast::*;
    // Names of nested modules (not separate files).
    let mut nested: std::collections::HashSet<String> = std::collections::HashSet::new();
    fn collect_nested(m: &Module, out: &mut std::collections::HashSet<String>) {
        for u in &m.units {
            if let Unit::Module(inner) = u {
                out.insert(inner.name.clone());
                collect_nested(inner, out);
            }
        }
    }
    for m in set.modules.values() {
        collect_nested(m, &mut nested);
    }
    // Extendees and instancees of a file (its module and nested modules).
    fn file_deps(m: &Module, ext: &mut Vec<String>, inst: &mut Vec<String>) {
        ext.extend(m.extends.iter().cloned());
        fn e(x: &Expr, inst: &mut Vec<String>) {
            walk_expr(x, &mut |y| {
                if let ExprKind::Let(defs, _) = &y.kind {
                    for d in defs {
                        if let DefKind::Inst { inst: i, .. } = &d.kind {
                            inst.push(i.module.clone());
                        }
                    }
                }
            });
        }
        fn proof(p: &Proof, inst: &mut Vec<String>) {
            if let ProofKind::Steps { steps, .. } = &p.kind {
                for s in steps {
                    match &s.kind {
                        StepKind::Instance(i) => inst.push(i.module.clone()),
                        StepKind::Define(ds) => {
                            for d in ds {
                                def(d, inst);
                            }
                        }
                        _ => {}
                    }
                    if let Some(p) = &s.proof {
                        proof(p, inst);
                    }
                }
            }
        }
        fn def(d: &OpDef, inst: &mut Vec<String>) {
            match &d.kind {
                DefKind::Op { body, .. } => e(body, inst),
                DefKind::Fun { body, .. } => e(body, inst),
                DefKind::Inst { inst: i, .. } => inst.push(i.module.clone()),
            }
        }
        for u in &m.units {
            match u {
                Unit::Def(d) => def(d, inst),
                Unit::Instance(i) => inst.push(i.module.clone()),
                Unit::Module(inner) => file_deps(inner, ext, inst),
                Unit::TheoremFull(t) => {
                    if let Some(p) = &t.proof {
                        proof(p, inst);
                    }
                }
                _ => {}
            }
        }
    }
    fn calc(
        set: &ModuleSet,
        name: &str,
        nested: &std::collections::HashSet<String>,
        visiting: &mut Vec<String>,
        out: &mut Vec<String>,
    ) {
        if out.iter().any(|n| n == name) || visiting.iter().any(|n| n == name) {
            return;
        }
        let Some(m) = set.modules.get(name) else {
            return;
        };
        visiting.push(name.to_string());
        let (mut ext, mut inst) = (vec![], vec![]);
        file_deps(m, &mut ext, &mut inst);
        if name == set.root {
            // TLC's ParameterizedSpecObj adds its modules as extendees of the root.
            ext.extend(set.injected.iter().cloned());
        }
        for d in ext.iter().chain(inst.iter()) {
            if !nested.contains(d) {
                calc(set, d, nested, visiting, out);
            }
        }
        visiting.pop();
        if !out.iter().any(|n| n == name) {
            out.push(name.to_string());
        }
    }
    let mut order = vec![];
    calc(set, &set.root, &nested, &mut vec![], &mut order);
    order
}

/// Visit `e` and its subexpressions (pre-order, LET definitions included).
fn walk_expr(e: &ast::Expr, f: &mut dyn FnMut(&ast::Expr)) {
    use ast::*;
    f(e);
    let mut sub = |x: &Expr| walk_expr(x, f);
    match &e.kind {
        ExprKind::Let(defs, b) => {
            for d in defs {
                match &d.kind {
                    DefKind::Op { body, .. } => sub(body),
                    DefKind::Fun { bounds, body } => {
                        for x in bounds.iter().filter_map(|b| b.set.as_ref()) {
                            sub(x);
                        }
                        sub(body)
                    }
                    DefKind::Inst { inst, .. } => {
                        for (_, x) in &inst.subst {
                            sub(x);
                        }
                    }
                }
            }
            sub(b)
        }
        _ => semantic::for_each_child(e, &mut sub),
    }
}

/// The Generator has created its first `Selector` (whose fields intern
/// `">>"`, `"<<"` and `":"`).
static SELECTOR: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `Generator.genIdToSelector` (for each GeneralId): the first Selector's
/// fields take their tokens.
fn first_selector() {
    if !SELECTOR.swap(true, std::sync::atomic::Ordering::Relaxed) {
        intern::intern_all(&[">>", "<<", ":"]);
    }
}

/// The names `Generator.processModuleDefinition` qualifies for `I == INSTANCE
/// M`: the non-local user-defined operators and module instances in `M`'s
/// context, then its non-local theorems and assumptions. (Java takes them
/// from the context's `Hashtable`, in its iteration order; here extendees
/// come first, then `M`'s own definitions in order.)
fn instance_names(set: &ModuleSet, module: &str) -> (Vec<String>, Vec<String>) {
    use ast::*;
    fn walk(
        set: &ModuleSet,
        m: &Module,
        ops: &mut Vec<String>,
        thms: &mut Vec<String>,
        depth: usize,
    ) {
        if depth > 64 {
            return;
        }
        for e in &m.extends {
            if let Some(em) = set.modules.get(e) {
                walk(set, em, ops, thms, depth + 1);
            }
        }
        for u in &m.units {
            match u {
                Unit::Def(d) if !d.local => {
                    // SANY's name of the operator (`\\leq` for `<=`).
                    ops.push(parser::sany_canonical(&d.name).to_string());
                    if let DefKind::Inst { inst, .. } = &d.kind {
                        if let Some(im) = set.modules.get(&inst.module) {
                            let (mut o, mut t) = (vec![], vec![]);
                            walk(set, im, &mut o, &mut t, depth + 1);
                            ops.extend(o.iter().map(|x| format!("{}!{}", d.name, x)));
                            thms.extend(t.iter().map(|x| format!("{}!{}", d.name, x)));
                        }
                    }
                }
                Unit::Instance(i) if !i.local => {
                    if let Some(im) = set.modules.get(&i.module) {
                        walk(set, im, ops, thms, depth + 1);
                    }
                }
                Unit::Assume(Some(n), ..) | Unit::Theorem(Some(n), _) => thms.push(n.clone()),
                Unit::TheoremFull(t) => {
                    if let Some(n) = &t.name {
                        thms.push(n.clone());
                    }
                }
                _ => {}
            }
        }
    }
    let (mut ops, mut thms) = (vec![], vec![]);
    if let Some(m) = set.modules.get(module) {
        walk(set, m, &mut ops, &mut thms, 0);
    }
    let dedup = |v: Vec<String>| {
        let mut seen = std::collections::HashSet::new();
        v.into_iter()
            .filter(|x| seen.insert(x.clone()))
            .collect::<Vec<_>>()
    };
    (dedup(ops), dedup(thms))
}

/// Intern string-literal contents of a file module in `Generator` order.
fn intern_module_strings(set: &ModuleSet, m: &ast::Module) {
    use ast::*;
    fn ex(cx: &ModuleSet, e: &Expr) {
        let x = |y: &Expr| ex(cx, y);
        let bounds = |bs: &[Bound]| {
            for s in bs.iter().filter_map(|b| b.set.as_ref()) {
                ex(cx, s);
            }
        };
        match &e.kind {
            ExprKind::Str(s) => {
                intern::intern(s);
            }
            ExprKind::Num(_) | ExprKind::Decimal(..) | ExprKind::At => {}
            // TRUE and FALSE are identifiers (GeneralIds) in SANY.
            ExprKind::Bool(_) => first_selector(),
            ExprKind::OpApp { path, args, .. } => {
                first_selector();
                for (_, a) in path {
                    a.iter().for_each(x);
                }
                args.iter().for_each(x);
            }
            ExprKind::Op { args, .. }
            | ExprKind::And(args)
            | ExprKind::Or(args)
            | ExprKind::SetEnum(args)
            | ExprKind::Tuple(args)
            | ExprKind::Times(args) => args.iter().for_each(x),
            ExprKind::Not(a)
            | ExprKind::Prime(a)
            | ExprKind::Unchanged(a)
            | ExprKind::Enabled(a)
            | ExprKind::Always(a)
            | ExprKind::Eventually(a)
            | ExprKind::Lambda(_, a)
            | ExprKind::Label(_, a)
            | ExprKind::Field(a, _)
            | ExprKind::TemporalForall(_, a)
            | ExprKind::TemporalExists(_, a) => ex(cx, a),
            ExprKind::Implies(a, b)
            | ExprKind::Equiv(a, b)
            | ExprKind::FunSet(a, b)
            | ExprKind::BoxAction(a, b)
            | ExprKind::AngleAction(a, b)
            | ExprKind::LeadsTo(a, b)
            | ExprKind::WF(a, b)
            | ExprKind::SF(a, b)
            | ExprKind::Cdot(a, b)
            | ExprKind::WhilePlus(a, b) => {
                ex(cx, a);
                ex(cx, b)
            }
            ExprKind::If(a, b, c) => {
                ex(cx, a);
                ex(cx, b);
                ex(cx, c)
            }
            ExprKind::Case(arms, o) => {
                for (a, b) in arms {
                    ex(cx, a);
                    ex(cx, b);
                }
                if let Some(o) = o {
                    ex(cx, o)
                }
            }
            ExprKind::Let(defs, b) => {
                for d in defs {
                    def(cx, d);
                }
                ex(cx, b)
            }
            ExprKind::Forall(bs, b) | ExprKind::Exists(bs, b) | ExprKind::FunDef(bs, b) => {
                bounds(bs);
                ex(cx, b)
            }
            // processSetOfAll generates the bounds before the expression.
            ExprKind::SetMap(b, bs) => {
                bounds(bs);
                ex(cx, b)
            }
            ExprKind::Choose(bd, b) | ExprKind::SetFilter(bd, b) => {
                if let Some(s) = &bd.set {
                    ex(cx, s)
                }
                ex(cx, b)
            }
            ExprKind::FunApp(g, a) => {
                ex(cx, g);
                a.iter().for_each(x)
            }
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => {
                fs.iter().for_each(|(_, v)| ex(cx, v))
            }
            ExprKind::Except(g, upds) => {
                ex(cx, g);
                for (p, v) in upds {
                    for el in p {
                        if let ExceptPathElem::Index(ix) = el {
                            ix.iter().for_each(x);
                        }
                    }
                    ex(cx, v)
                }
            }
        }
    }
    fn def(cx: &ModuleSet, d: &OpDef) {
        match &d.kind {
            DefKind::Op { body, .. } => ex(cx, body),
            DefKind::Fun { bounds, body } => {
                for s in bounds.iter().filter_map(|b| b.set.as_ref()) {
                    ex(cx, s);
                }
                ex(cx, body)
            }
            DefKind::Inst { inst, .. } => {
                // processModuleDefinition: the substitutions, then a
                // definition `I!d` for every definition `d` of the instancee.
                inst_(cx, inst);
                let (ops, thms) = instance_names(cx, &inst.module);
                for n in ops.iter().chain(thms.iter()) {
                    intern::intern(&format!("{}!{}", d.name, n));
                }
            }
        }
    }
    fn inst_(cx: &ModuleSet, i: &Instance) {
        for (_, e) in &i.subst {
            ex(cx, e);
        }
    }
    fn ap(cx: &ModuleSet, a: &AssumeProve) {
        for x in &a.assumptions {
            match x {
                Assumption::Expr(e) => ex(cx, e),
                Assumption::New(n) => {
                    if let Some(s) = &n.set {
                        ex(cx, s)
                    }
                }
                Assumption::AssumeProve(i) => ap(cx, i),
            }
        }
        ex(cx, &a.prove)
    }
    fn stmt(cx: &ModuleSet, s: &Statement) {
        match s {
            Statement::Expr(e) => ex(cx, e),
            Statement::AssumeProve(a) => ap(cx, a),
        }
    }
    fn uh(cx: &ModuleSet, u: &UseOrHide) {
        for f in u.facts.iter().chain(u.defs.iter()) {
            if let Fact::Expr(e) = f {
                ex(cx, e)
            }
        }
    }
    fn proof(cx: &ModuleSet, p: &Proof) {
        match &p.kind {
            ProofKind::Obvious | ProofKind::Omitted => {}
            ProofKind::By(u) => uh(cx, u),
            ProofKind::Steps { steps, .. } => {
                for s in steps {
                    // Generator.generateProof: the number of a step `<1>2.`
                    // (ProofStepDotLexeme) without its dot.
                    if let Some(n) = s.name.strip_suffix('.') {
                        if n.find('>').is_some_and(|i| i + 1 < n.len()) {
                            intern::intern(n);
                        }
                    }
                    match &s.kind {
                        StepKind::UseOrHide(u) => uh(cx, u),
                        StepKind::Instance(i) => inst_(cx, i),
                        StepKind::Define(ds) => ds.iter().for_each(|d| def(cx, d)),
                        StepKind::Have(e) | StepKind::Case(e) => ex(cx, e),
                        StepKind::Take(bs) => {
                            for s in bs.iter().filter_map(|b| b.set.as_ref()) {
                                ex(cx, s)
                            }
                        }
                        StepKind::Witness(es) => es.iter().for_each(|e| ex(cx, e)),
                        StepKind::Pick(bs, e) => {
                            for s in bs.iter().filter_map(|b| b.set.as_ref()) {
                                ex(cx, s)
                            }
                            ex(cx, e)
                        }
                        StepKind::Assert { stmt: st, .. } => stmt(cx, st),
                        StepKind::Qed => {}
                    }
                    if let Some(p) = &s.proof {
                        proof(cx, p);
                    }
                }
            }
        }
    }
    fn module(cx: &ModuleSet, m: &Module) {
        for u in &m.units {
            match u {
                Unit::Def(d) => def(cx, d),
                Unit::Instance(i) => inst_(cx, i),
                Unit::Assume(_, e, _) | Unit::Theorem(_, e) => ex(cx, e),
                Unit::TheoremFull(t) => {
                    stmt(cx, &t.stmt);
                    if let Some(p) = &t.proof {
                        proof(cx, p);
                    }
                }
                Unit::UseOrHide(u) => uh(cx, u),
                Unit::Module(inner) => module(cx, inner),
                Unit::Variables(_) | Unit::Constants(_) | Unit::Recursive(_) | Unit::Separator => {}
            }
        }
    }
    module(set, m)
}

fn load_with(
    root: Module,
    search_path: Vec<PathBuf>,
    root_file: Option<PathBuf>,
    extra: &[String],
    root_display: Option<String>,
) -> Result<ModuleSet, FrontError> {
    let mut set = ModuleSet {
        root: root.name.clone(),
        modules: HashMap::new(),
        order: vec![],
        search_path,
        root_file,
        parsed: HashMap::new(),
        injected: extra.to_vec(),
    };
    let root_name = root.name.clone();
    let root_display = root_display.unwrap_or_else(|| {
        set.root_file
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| format!("{}.tla", root.name))
    });
    let root = Rc::new(root);
    register(&mut set, root.clone());
    // SpecObj.loadSpec: repeatedly resolve the first unresolved EXTENDS name
    // found by a depth-first traversal from the root
    // (findNextUnresolvedExtention), and only then INSTANCE names
    // (findNextUnresolvedInstantiation). Parse order determines the order in
    // which identifiers are interned.
    let mut resolved: HashMap<String, std::collections::HashSet<String>> = HashMap::new();
    // ParseUnit relatives (extendees, then instancees) of the file modules,
    // for SpecObj.nonCircularityTest.
    let mut pu_ext: HashMap<String, Vec<String>> = HashMap::new();
    let mut pu_inst: HashMap<String, Vec<String>> = HashMap::new();
    loop {
        let mut is_ext = true;
        let next = {
            let mut seen = std::collections::HashSet::new();
            next_unresolved(&set, &root.name, extra, &resolved, true, &mut seen)
        }
        .or_else(|| {
            is_ext = false;
            let mut seen = std::collections::HashSet::new();
            next_unresolved(&set, &root.name, extra, &resolved, false, &mut seen)
        });
        let Some((dep, from)) = next else { break };
        if !set.modules.contains_key(&dep) {
            let from_file = set
                .modules
                .get(&from)
                .map(|m| m.file.clone())
                .unwrap_or_default();
            let md = Rc::new(
                find_module(&set.search_path, set.root_file.as_deref(), &dep, &from_file).map_err(
                    |mut e| {
                        if e.msg.starts_with("Cannot find source file") {
                            // SpecObj: "Cannot find source file for module X imported in module M."
                            let msg = format!(
                                "Cannot find source file for module {} imported in module {}.",
                                dep, from
                            );
                            e.sany_fatal = Some(format!("In module {}\n\n{}", from, msg));
                        }
                        e
                    },
                )?,
            );
            register(&mut set, md);
        }
        if is_ext {
            log_load_event(LoadEvent::Extends {
                module: dep.clone(),
            });
        }
        let from_pu = file_module_of(&set, &from);
        if is_ext {
            pu_ext.entry(from_pu).or_default().push(dep.clone());
        } else {
            pu_inst.entry(from_pu).or_default().push(dep.clone());
        }
        if let Some(cycle) = circular_path(&dep, &pu_ext, &pu_inst) {
            let name = |m: &String| {
                if *m == root_name {
                    root_display.clone()
                } else {
                    format!("{}.tla", m)
                }
            };
            let mut path: Vec<String> = cycle.iter().map(name).collect();
            path.push(name(&cycle[0]));
            let msg = format!(
                "Circular dependency among .tla files; dependency cycle is:\n\n  {}",
                path.join(" --> ")
            );
            return Err(FrontError {
                file: root_display.clone(),
                msg: msg.clone(),
                line: 0,
                col: 0,
                sany_report: None,
                sany_fatal: Some(format!("Unknown location\n\n{}", msg)),
            });
        }
        resolved.entry(from).or_default().insert(dep);
    }
    Ok(set)
}

/// The file module (`ParseUnit`) a module belongs to.
fn file_module_of(set: &ModuleSet, name: &str) -> String {
    fn has(m: &Module, name: &str) -> bool {
        m.units.iter().any(|u| match u {
            Unit::Module(inner) => inner.name == name || has(inner, name),
            _ => false,
        })
    }
    for m in set.modules.values() {
        if m.name != name && has(m, name) && !is_inner_module(set, &m.name) {
            return m.name.clone();
        }
    }
    name.to_string()
}

/// `SpecObj.nonCircularityTest`: a path of parse units from `start` back to
/// itself, if any.
fn circular_path(
    start: &str,
    ext: &HashMap<String, Vec<String>>,
    inst: &HashMap<String, Vec<String>>,
) -> Option<Vec<String>> {
    fn body(
        start: &str,
        cand: &str,
        ext: &HashMap<String, Vec<String>>,
        inst: &HashMap<String, Vec<String>>,
        visited: &mut std::collections::HashSet<String>,
        path: &mut Vec<String>,
    ) -> bool {
        if !visited.insert(cand.to_string()) {
            return false;
        }
        let mut refs: Vec<String> = ext.get(cand).cloned().unwrap_or_default();
        for i in inst.get(cand).into_iter().flatten() {
            if !refs.contains(i) {
                refs.push(i.clone());
            }
        }
        for r in refs {
            if r == start {
                return true;
            }
            path.push(r.clone());
            if body(start, &r, ext, inst, visited, path) {
                return true;
            }
            path.pop();
        }
        false
    }
    let mut visited = std::collections::HashSet::new();
    let mut path = vec![start.to_string()];
    if body(start, start, ext, inst, &mut visited, &mut path) {
        Some(path)
    } else {
        None
    }
}

/// Extendees, instancees and inner modules of a module (`ModulePointer`).
/// `TLAplusParser.dependencies()`: the modules a module EXTENDS and
/// INSTANCEs (without its nested modules), in that order.
pub fn module_dependencies(m: &Module) -> Vec<String> {
    let (mut ext, inst, _) = relatives(m);
    for i in inst {
        if !ext.contains(&i) {
            ext.push(i);
        }
    }
    ext
}

fn relatives(m: &Module) -> (Vec<String>, Vec<String>, Vec<Rc<Module>>) {
    let mut inst = vec![];
    let mut inner = vec![];
    for u in &m.units {
        match u {
            Unit::Instance(i) => inst.push(i.module.clone()),
            Unit::Def(d) => {
                if let ast::DefKind::Inst { inst: i, .. } = &d.kind {
                    inst.push(i.module.clone());
                }
                collect_expr_instances(d, &mut inst);
            }
            Unit::Module(md) => inner.push(md.clone()),
            _ => {}
        }
    }
    (m.extends.clone(), inst, inner)
}

/// `SpecObj.findNextUnresolvedExtentionBody` (`ext`) /
/// `findNextUnresolvedInstantiationBody` (`!ext`): the next module name to
/// resolve and the module that refers to it. Names of inner (nested)
/// modules resolve without loading a file.
fn next_unresolved(
    set: &ModuleSet,
    name: &str,
    extra: &[String],
    resolved: &HashMap<String, std::collections::HashSet<String>>,
    ext: bool,
    seen: &mut std::collections::HashSet<String>,
) -> Option<(String, String)> {
    if !seen.insert(name.to_string()) {
        return None;
    }
    let m = set.modules.get(name)?.clone();
    let (mut exts, insts, inner) = relatives(&m);
    if name == set.root {
        // ParameterizedSpecObj: rootModule.getRelatives().addExtendee(..)
        exts.extend(extra.iter().cloned());
    }
    let is_resolved = |d: &String| {
        resolved.get(name).is_some_and(|r| r.contains(d))
            || (set.modules.contains_key(d) && is_inner_module(set, d))
    };
    let firsts = if ext { &exts } else { &insts };
    for d in firsts {
        if !is_resolved(d) {
            return Some((d.clone(), name.to_string()));
        }
    }
    for d in &exts {
        if is_resolved(d) {
            if let Some(r) = next_unresolved(set, d, extra, resolved, ext, seen) {
                return Some(r);
            }
        }
    }
    for d in &insts {
        if is_resolved(d) {
            if let Some(r) = next_unresolved(set, d, extra, resolved, ext, seen) {
                return Some(r);
            }
        }
    }
    for md in &inner {
        if let Some(r) = next_unresolved(set, &md.name, extra, resolved, ext, seen) {
            return Some(r);
        }
    }
    None
}

/// Is `name` a module nested in another module (not a file of its own)?
fn is_inner_module(set: &ModuleSet, name: &str) -> bool {
    fn has(m: &Module, name: &str) -> bool {
        m.units.iter().any(|u| match u {
            Unit::Module(inner) => inner.name == name || has(inner, name),
            _ => false,
        })
    }
    set.modules.values().any(|m| m.name != name && has(m, name))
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
            log_load_event(LoadEvent::Parse {
                module: name.to_string(),
                source: ModuleSource::File(p.clone()),
            });
            let m = parse_file(&p)?;
            check_file_name(&m, &p)?;
            return Ok(m);
        }
    }
    if let Some((_, src)) = STANDARD_MODULES.iter().find(|(n, _)| *n == name) {
        log_load_event(LoadEvent::Parse {
            module: name.to_string(),
            source: ModuleSource::Bundled,
        });
        return parse_source(src, &format!("{}.tla", name));
    }
    if let Some(rf) = root_file {
        if let Ok(text) = std::fs::read_to_string(rf) {
            if let Some(src) = extract_monolith_module(&text, name) {
                log_load_event(LoadEvent::Parse {
                    module: name.to_string(),
                    source: ModuleSource::Monolith(rf.to_path_buf()),
                });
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
pub(crate) fn check_file_name(m: &Module, path: &Path) -> Result<(), FrontError> {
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

//! SANY's semantic analysis (`tla2sany.semantic.Generator`, `SymbolTable`,
//! `Context`, and the module-loading errors of `modanalyzer`): resolves
//! names, reports SANY's semantic errors, and builds the semantic graph
//! (`crate::level`) that is then level checked exactly as SANY does.
//!
//! Expressions are in `gen_expr.rs` (including the port of
//! `Generator.selectorToNode`).

use crate::ast::DefKind;
use crate::ast::*;
use crate::level::DefKind as LDK;
use crate::level::*;
use crate::semantic::{code, ErrorDetails, Errors, NULL_LOC};
use crate::ModuleSet;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

// ----------------------------------------------------------------- symbols

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Kind {
    BuiltIn,
    Constant,
    Variable,
    Def,
    /// `M(p) == INSTANCE N`
    ModDef(String),
    Theorem,
    Recursive {
        defined: bool,
    },
    Param,
    Bound,
    /// ASSUME ... NEW declarations.
    New,
    /// Proof step names.
    Step,
}

impl Kind {
    /// The Java class of the symbol node (for unification checks).
    pub(crate) fn class(&self) -> u8 {
        match self {
            Kind::Constant | Kind::Variable | Kind::New => 1,
            Kind::Param | Kind::Bound => 2,
            Kind::Theorem | Kind::Step => 3,
            _ => 0,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Sym {
    pub kind: Kind,
    pub arity: usize,
    pub loc: String,
    /// Identity of the original definition (module + location).
    pub origin: String,
    pub local: bool,
    /// Linter: the definition is (transitively) built from declarations.
    pub decl_built: bool,
    /// The node in the semantic graph.
    pub node: Id,
}

impl Sym {
    pub(crate) fn new(kind: Kind, arity: usize, loc: String, origin: String, node: Id) -> Sym {
        Sym {
            kind,
            arity,
            loc,
            origin,
            local: false,
            decl_built: false,
            node,
        }
    }
}

/// What a module provides to modules that EXTEND or INSTANCE it.
#[derive(Clone, Debug, Default)]
pub(crate) struct ModInfo {
    /// Non-LOCAL symbols of the module's context, in insertion order
    /// (definitions, declarations, theorems, module definitions, compound
    /// names `I!Op` of named instances), including inherited ones.
    pub exports: Vec<(String, Sym)>,
    /// All CONSTANT/VARIABLE declarations (including those of extended modules).
    pub decls: Vec<(String, Sym)>,
    pub mod_id: ModId,
    /// LOCAL definitions (instantiation skips them, EXTENDS does not see them).
    pub param_free: bool,
    /// The keys of the module's `Context` (name, is a module name, local)
    /// in insertion order.
    pub ctx_keys: Vec<(String, bool, bool)>,
}

impl ModInfo {
    /// The names of the module's symbols (not module names) in the order
    /// in which `Context.getByClass` enumerates them (its `Hashtable`).
    pub(crate) fn java_order(&self) -> Vec<String> {
        let hashes: Vec<i32> = self
            .ctx_keys
            .iter()
            .map(|(n, _, _)| java_string_hash(&java_symbol_name(n)))
            .collect();
        java_hashtable_order(&hashes)
            .into_iter()
            .filter(|&i| !self.ctx_keys[i].1)
            .map(|i| self.ctx_keys[i].0.clone())
            .collect()
    }
}

#[allow(dead_code)]
impl ModInfo {
    pub(crate) fn get(&self, n: &str) -> Option<&Sym> {
        self.exports
            .iter()
            .rev()
            .find(|(k, _)| k == n)
            .map(|(_, s)| s)
    }
}

/// Built-in operators by Rust AST name (`BuiltInOperators`).
pub(crate) const BUILTINS: &[(&str, usize)] = &[
    ("STRING", 0),
    ("FALSE", 0),
    ("TRUE", 0),
    ("BOOLEAN", 0),
    ("=", 2),
    ("/=", 2),
    ("'", 1),
    ("~", 1),
    ("/\\", 2),
    ("\\/", 2),
    ("<=>", 2),
    ("=>", 2),
    ("SUBSET", 1),
    ("UNION", 1),
    ("DOMAIN", 1),
    ("\\subseteq", 2),
    ("\\in", 2),
    ("\\notin", 2),
    ("\\", 2),
    ("\\intersect", 2),
    ("\\union", 2),
    ("\\X", 2),
    ("~>", 2),
    ("[]", 1),
    ("<>", 1),
    ("ENABLED", 1),
    ("UNCHANGED", 1),
    ("\\cdot", 2),
    ("-+->", 2),
];

// ---------------------------------------------------------------- analyzer

#[allow(dead_code)]
pub(crate) struct Scope {
    pub module: String,
    /// Module name used in locations (outermost module of the file).
    pub file_mod: String,
    pub syms: HashMap<String, Sym>,
    pub locals: Vec<(String, Sym)>,
    pub mod_id: ModId,
    /// Records of the module, in SANY's `addRecord` order (for the linter).
    pub records: Vec<RecordInfo>,
    /// Records are linted only in file (non-nested) modules.
    pub file_level: bool,
    /// Source file of the module (to locate tokens).
    pub file: Rc<str>,
    /// Order in which module-level symbols were added (context order).
    pub ctx_order: Vec<String>,
    /// The keys of SANY's module `Context` hashtable in insertion order
    /// (name, is a module name): symbols and inner-module names, including
    /// those merged from extended modules.
    pub java_keys: Vec<(String, bool)>,
    pub java_key_set: HashSet<(String, bool)>,
    /// Names put into this module's own Context (a nested module also sees
    /// the symbols of the enclosing modules).
    pub own: HashSet<String>,
}

impl Scope {
    /// Record a key put into the module's `Context`.
    pub(crate) fn java_key(&mut self, n: &str, is_mod: bool) {
        let k = (n.to_string(), is_mod);
        if self.java_key_set.insert(k.clone()) {
            self.java_keys.push(k);
        }
    }
}

/// The SANY (`UniqueString`) name of a symbol given its Rust name:
/// operator names in canonical spelling, also in compound names `I!J!op`.
pub(crate) fn java_symbol_name(n: &str) -> String {
    let c = crate::parser::sany_canonical(n);
    if c != n || !n.contains('!') {
        return c.to_string();
    }
    match n.rfind('!') {
        Some(i) if i > 0 && i + 1 < n.len() && !n[..i].ends_with('!') => {
            format!(
                "{}!{}",
                java_symbol_name(&n[..i]),
                crate::parser::sany_canonical(&n[i + 1..])
            )
        }
        _ => n.to_string(),
    }
}

/// `java.lang.String.hashCode`.
pub(crate) fn java_string_hash(s: &str) -> i32 {
    let mut h: i32 = 0;
    for u in s.encode_utf16() {
        h = h.wrapping_mul(31).wrapping_add(u as i32);
    }
    h
}

/// The enumeration order of a `java.util.Hashtable` (default capacity 11,
/// load factor 0.75) into which the keys with the given hashes were put in
/// this order (each key once): indices into `hashes`.
pub(crate) fn java_hashtable_order(hashes: &[i32]) -> Vec<usize> {
    let mut cap: usize = 11;
    let mut threshold: usize = 8;
    let mut tab: Vec<Vec<usize>> = vec![vec![]; cap];
    let idx = |h: i32, cap: usize| ((h & 0x7FFF_FFFF) as usize) % cap;
    for (k, h) in hashes.iter().enumerate() {
        let count = k;
        if count >= threshold {
            // Hashtable.rehash
            let ncap = cap * 2 + 1;
            let mut ntab: Vec<Vec<usize>> = vec![vec![]; ncap];
            for i in (0..cap).rev() {
                // Chains are stored head first; moving each entry to the
                // head of its new chain reverses their relative order.
                for &e in &tab[i] {
                    ntab[idx(hashes[e], ncap)].insert(0, e);
                }
            }
            tab = ntab;
            cap = ncap;
            threshold = (ncap as f64 * 0.75) as usize;
        }
        tab[idx(*h, cap)].insert(0, k);
    }
    let mut out = vec![];
    for i in (0..cap).rev() {
        out.extend(tab[i].iter().copied());
    }
    out
}

impl Scope {
    pub(crate) fn lookup(&self, n: &str) -> Option<&Sym> {
        if let Some((_, s)) = self.locals.iter().rev().find(|(k, _)| k == n) {
            return Some(s);
        }
        self.syms.get(n)
    }
    pub(crate) fn loc(&self, s: Span) -> String {
        format!(
            "line {}, col {} to line {}, col {} of module {}",
            s.line,
            s.col,
            s.end_line,
            s.end_col.saturating_sub(1),
            self.file_mod
        )
    }
}

#[allow(dead_code)]
pub(crate) struct RecordInfo {
    pub fields: Vec<String>,
    pub field_locs: Vec<String>,
    /// Per field: is its value built from a declaration?
    pub built: Vec<bool>,
}

#[allow(dead_code)]
pub(crate) struct ModLint {
    pub records: Vec<RecordInfo>,
    /// Final module-level symbols (name -> location).
    pub syms: HashMap<String, String>,
    pub extends: Vec<String>,
}

/// Per-file `Generator` state.
#[derive(Default)]
pub(crate) struct GenState {
    /// `LSlabels` / `LSparamSeq`.
    pub ls_labels: Vec<Option<HashMap<String, Id>>>,
    pub ls_params: Vec<Vec<Vec<Id>>>,
    pub ap_depth: usize,
    pub current_goal: Option<Id>,
    pub current_goal_clause: usize,
    pub in_scope_of_ap_decl: Vec<bool>,
    /// `excStack` / `excSpecStack`.
    pub exc_stack: Vec<(Id, Id)>,
    /// Function definitions being generated (name, $NonRecursiveFcnSpec node).
    pub functions: Vec<(String, Id)>,
    pub cur_level: usize,
    pub unresolved_cnt: Vec<i32>,
    pub unresolved_sum: i32,
    pub recursive_section_count: i32,
    /// `recursiveDecls` of the current module.
    pub recursive_decls: Vec<(Id, String)>,
    /// LET-level RECURSIVE declarations of the module being analyzed.
    pub let_recursive: Rc<Vec<LetRecursive>>,
}

pub struct Analyzer<'a> {
    pub(crate) ms: &'a ModuleSet,
    pub errors: Errors,
    /// File module in which each message (by index) was reported.
    pub(crate) msg_module: Vec<String>,
    pub(crate) cur_file: Vec<String>,
    /// File modules in the order their analysis completed.
    pub(crate) file_order: Vec<String>,
    pub(crate) lint: HashMap<String, ModLint>,
    pub(crate) tokens: HashMap<String, Rc<Vec<crate::lexer::Token>>>,
    pub(crate) infos: HashMap<String, Rc<ModInfo>>,
    pub(crate) in_progress: Vec<String>,
    /// Nested modules: name -> outer file module name.
    pub(crate) nested_file: HashMap<String, String>,
    pub(crate) g: Graph,
    pub(crate) st: GenState,
    pub(crate) builtin_syms: HashMap<String, Sym>,
    /// Level-checking messages, by file module.
    pub(crate) level_msgs: Vec<(ErrorDetails, String)>,
}

impl<'a> Analyzer<'a> {
    pub fn new(ms: &'a ModuleSet) -> Self {
        let g = Graph::new();
        let mut builtin_syms = HashMap::new();
        for (n, a) in BUILTINS {
            let node = g.builtin(crate::parser::sany_canonical(n));
            builtin_syms.insert(
                n.to_string(),
                Sym::new(
                    Kind::BuiltIn,
                    *a,
                    BUILTIN_LOC.into(),
                    format!("builtin:{}", n),
                    node,
                ),
            );
        }
        Analyzer {
            ms,
            errors: Errors::new(),
            msg_module: vec![],
            cur_file: vec![],
            file_order: vec![],
            lint: HashMap::new(),
            tokens: HashMap::new(),
            infos: HashMap::new(),
            in_progress: vec![],
            nested_file: HashMap::new(),
            g,
            st: GenState::default(),
            builtin_syms,
            level_msgs: vec![],
        }
    }

    pub(crate) fn err(&mut self, c: u32, loc: &str, msg: impl Into<String>) {
        let before = self.errors.num_messages();
        self.errors.add(c, Some(loc), msg);
        if self.errors.num_messages() > before {
            self.msg_module
                .push(self.cur_file.last().cloned().unwrap_or_default());
        }
    }

    // ---------------------------------------------------------- tokens

    /// The tokens of the file module of scope `sc` (for a module defined
    /// after the root module in the root file, the extracted module text,
    /// as SANY's `MonolithSpecExtractor` parses it).
    pub(crate) fn scope_tokens(&mut self, sc: &Scope) -> Rc<Vec<crate::lexer::Token>> {
        self.file_tokens(&sc.file.clone(), &sc.file_mod.clone())
    }

    pub(crate) fn file_tokens(&mut self, file: &str, module: &str) -> Rc<Vec<crate::lexer::Token>> {
        let key = format!("{}#{}", file, module);
        if let Some(t) = self.tokens.get(&key) {
            return t.clone();
        }
        let src = std::fs::read_to_string(file)
            .ok()
            .map(|text| {
                let stem = std::path::Path::new(file)
                    .file_stem()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_default();
                if stem != module {
                    if let Some(m) = crate::extract_monolith_module(&text, module) {
                        return m;
                    }
                }
                text
            })
            .or_else(|| {
                crate::STANDARD_MODULES
                    .iter()
                    .find(|(n, _)| format!("{}.tla", n) == file)
                    .map(|(_, s)| s.to_string())
            });
        let toks = Rc::new(
            src.and_then(|s| crate::lexer::tokenize(&s).ok())
                .unwrap_or_default(),
        );
        self.tokens.insert(key, toks.clone());
        toks
    }

    /// The tokens within `span` of the module's file.
    pub(crate) fn tokens_in(&mut self, sc: &Scope, span: Span) -> Vec<crate::lexer::Token> {
        let toks = self.scope_tokens(sc);
        let start = toks.partition_point(|t| (t.line, t.col) < (span.line, span.col));
        let mut out = vec![];
        for t in &toks[start..] {
            if (t.end_line, t.end_col) > (span.end_line, span.end_col) {
                break;
            }
            out.push(t.clone());
        }
        out
    }

    /// The first token of `span` (without copying the tokens in between).
    pub(crate) fn first_token(&mut self, sc: &Scope, span: Span) -> Option<crate::lexer::Token> {
        let toks = self.scope_tokens(sc);
        let i = toks.partition_point(|t| (t.line, t.col) < (span.line, span.col));
        toks.get(i)
            .filter(|t| (t.end_line, t.end_col) <= (span.end_line, span.end_col))
            .cloned()
    }

    /// The last token of `span`.
    pub(crate) fn last_token(&mut self, sc: &Scope, span: Span) -> Option<crate::lexer::Token> {
        let toks = self.scope_tokens(sc);
        let j = toks.partition_point(|t| (t.end_line, t.end_col) <= (span.end_line, span.end_col));
        if j == 0 {
            return None;
        }
        toks.get(j - 1)
            .filter(|t| (t.line, t.col) >= (span.line, span.col))
            .cloned()
    }

    pub(crate) fn tok_span(t: &crate::lexer::Token) -> Span {
        Span {
            line: t.line,
            col: t.col,
            end_line: t.end_line,
            end_col: t.end_col,
        }
    }

    /// Location of the first identifier token `name` in `span` (a bound
    /// symbol's declaration), or of `span` itself.
    pub(crate) fn ident_loc(&mut self, sc: &Scope, span: Span, name: &str) -> String {
        let toks = self.tokens_in(sc, span);
        for t in &toks {
            if t.image == name {
                return sc.loc(Self::tok_span(t));
            }
        }
        sc.loc(span)
    }

    /// The span of the field name `name` of a record constructor (the last
    /// such identifier before the field's value).
    pub(crate) fn field_span(&mut self, sc: &Scope, rec: Span, val: Span, name: &str) -> Span {
        let toks = self.scope_tokens(sc);
        let before = |t: &crate::lexer::Token, l: u32, c: u32| (t.line, t.col) < (l, c);
        let mut found = None;
        for t in toks.iter() {
            if before(t, rec.line, rec.col) {
                continue;
            }
            if !before(t, val.line, val.col) {
                break;
            }
            if t.image == name {
                found = Some(Self::tok_span(t));
            }
        }
        found.unwrap_or(val)
    }

    // ---------------------------------------------------------- modules

    /// The analyzed info of module `name` (loading it as a file module if
    /// it was not seen as a nested module).
    pub(crate) fn info_for(&mut self, name: &str, loc: &str) -> Option<Rc<ModInfo>> {
        if let Some(i) = self.infos.get(name) {
            return Some(i.clone());
        }
        if self.in_progress.iter().any(|n| n == name) {
            let mut path = self.in_progress.clone();
            path.push(name.to_string());
            self.errors.add(
                code::MODULE_DEPENDENCIES_ARE_CIRCULAR,
                None,
                format!(
                    "Circular dependency among .tla files; dependency cycle is:\n\n  {}",
                    path.join(" -> ")
                ),
            );
            return None;
        }
        let m = match self.ms.get_parsed(name) {
            Some(m) => m.clone(),
            None => {
                self.err(
                    code::MODULE_FILE_CANNOT_BE_FOUND,
                    loc,
                    format!("Cannot find source file for module {}", name),
                );
                return None;
            }
        };
        let file_mod = self
            .nested_file
            .get(name)
            .cloned()
            .unwrap_or_else(|| name.to_string());
        Some(self.module(&m, None, &file_mod))
    }

    fn builtin_scope(&self) -> HashMap<String, Sym> {
        self.builtin_syms.clone()
    }

    /// Record a module-level symbol (context insertion order).
    fn ctx_insert(&mut self, sc: &mut Scope, n: &str, s: Sym) {
        if !sc.syms.contains_key(n) {
            sc.ctx_order.push(n.to_string());
        }
        sc.java_key(n, false);
        sc.own.insert(n.to_string());
        self.ctx_add_node(sc, s.node);
        sc.syms.insert(n.to_string(), s);
    }

    /// Add a symbol node to the module node's context lists.
    pub(crate) fn ctx_add_node(&mut self, sc: &Scope, node: Id) {
        let m = sc.mod_id;
        match self.g.kind(node) {
            NK::OpDef(d) => {
                if matches!(d.kind, LDK::UserDefined) && !self.g.mods[m].op_defs.contains(&node) {
                    self.g.mods[m].op_defs.push(node);
                }
            }
            NK::ThmDef(_) => {
                if !self.g.mods[m].thm_defs.contains(&node) {
                    self.g.mods[m].thm_defs.push(node);
                }
            }
            NK::Decl(DeclKind::Constant) => {
                if !self.g.mods[m].constant_decls.contains(&node) {
                    self.g.mods[m].constant_decls.push(node);
                }
            }
            NK::Decl(DeclKind::Variable) => {
                if !self.g.mods[m].variable_decls.contains(&node) {
                    self.g.mods[m].variable_decls.push(node);
                }
            }
            _ => {}
        }
    }

    pub(crate) fn module(
        &mut self,
        m: &Module,
        outer: Option<(HashMap<String, Sym>, Vec<(String, Sym)>)>,
        file_mod: &str,
    ) -> Rc<ModInfo> {
        if let Some(i) = self.infos.get(&m.name) {
            return i.clone();
        }
        let outer_is_none = outer.is_none();
        let saved_state = if outer_is_none {
            self.cur_file.push(m.name.clone());
            Some(std::mem::take(&mut self.st))
        } else {
            None
        };
        if self.st.unresolved_cnt.is_empty() {
            self.st.unresolved_cnt = vec![0; 101];
            self.st.in_scope_of_ap_decl = vec![false; 101];
        }
        let saved_rec_decls = std::mem::take(&mut self.st.recursive_decls);
        let saved_let_rec =
            std::mem::replace(&mut self.st.let_recursive, Rc::new(m.let_recursive.clone()));
        self.in_progress.push(m.name.clone());
        if outer_is_none {
            self.g.start_generator();
        }
        let mod_id = self.g.add_mod(&m.name);
        let (outer_syms, outer_locals) = match outer {
            Some((s, l)) => (s, l),
            None => (self.builtin_scope(), vec![]),
        };
        let mut sc = Scope {
            module: m.name.clone(),
            file_mod: file_mod.to_string(),
            syms: outer_syms,
            locals: outer_locals,
            mod_id,
            records: vec![],
            file_level: outer_is_none,
            file: m.file.clone(),
            ctx_order: vec![],
            java_keys: vec![],
            java_key_set: HashSet::new(),
            own: HashSet::new(),
        };
        if outer_is_none {
            // SymbolTable: a file module's Context starts as a copy of the
            // built-in context (`Context.duplicate`, newest first).
            for (n, _) in JAVA_BUILTINS.iter().rev() {
                sc.java_key(n, false);
            }
        }
        let mut info = ModInfo {
            mod_id,
            ..Default::default()
        };
        let mloc = sc.loc(m.span);
        self.g.mods[mod_id].loc = Rc::from(mloc.as_str());
        // EXTENDS
        for e in &m.extends {
            let Some(ei) = self.info_for(e, &mloc) else {
                continue;
            };
            for (n, is_mod, local) in &ei.ctx_keys {
                if !local {
                    sc.java_key(n, *is_mod);
                }
            }
            self.g.mods[mod_id].extends.push(ei.mod_id);
            for (n, s) in &ei.exports {
                self.merge_extend(&mut sc, n, s);
                info.exports.push((n.clone(), s.clone()));
            }
            info.decls.extend(ei.decls.iter().cloned());
            let em = ei.mod_id;
            let thms = self.g.mods[em].theorems.clone();
            self.g.mods[mod_id].theorems.extend(thms);
        }
        let mut nested_names: HashSet<String> = HashSet::new();
        for u in &m.units {
            let section = match u {
                Unit::Variables(vs) => vs.first().map(|(_, s)| ("A VARIABLE declaration", *s)),
                Unit::Constants(cs) => cs.first().map(|d| ("A declaration", d.span)),
                Unit::Module(inner) => Some(("A MODULE ", inner.span)),
                Unit::TheoremFull(t) => Some((
                    if t.proof.is_some() {
                        "A proof"
                    } else {
                        "A THEOREM"
                    },
                    t.span,
                )),
                Unit::Assume(_, e, _) => Some(("An ASSUME", e.span)),
                Unit::UseOrHide(uh) => Some(("A USE or HIDE", uh.span)),
                _ => None,
            };
            if let Some((what, span)) = section {
                if self.st.unresolved_sum > 0 {
                    let loc = sc.loc(span);
                    self.err(
                        code::RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION,
                        &loc,
                        format!(
                            "{} may not appear within a recursive definition section.",
                            what
                        ),
                    );
                }
            }
            match u {
                Unit::Variables(vs) => {
                    for (n, s) in vs {
                        let loc = sc.loc(*s);
                        let node = self
                            .g
                            .add_decl(DeclKind::Variable, VARIABLE_LEVEL, n, 0, &loc);
                        let sym = Sym::new(
                            Kind::Variable,
                            0,
                            loc.clone(),
                            format!("{}@{}", m.name, loc),
                            node,
                        );
                        if self.add_symbol(&mut sc, n, sym.clone()) {
                            info.exports.push((n.clone(), sym.clone()));
                            info.decls.push((n.clone(), sym));
                        }
                    }
                }
                Unit::Constants(cs) => {
                    for d in cs {
                        let loc = sc.loc(d.span);
                        let node = self.g.add_decl(
                            DeclKind::Constant,
                            CONSTANT_LEVEL,
                            crate::parser::sany_canonical(&d.name),
                            d.arity as i32,
                            &loc,
                        );
                        let sym = Sym::new(
                            Kind::Constant,
                            d.arity,
                            loc.clone(),
                            format!("{}@{}", m.name, loc),
                            node,
                        );
                        if self.add_symbol(&mut sc, &d.name, sym.clone()) {
                            info.exports.push((d.name.clone(), sym.clone()));
                            info.decls.push((d.name.clone(), sym));
                        }
                    }
                }
                Unit::Recursive(ds) => {
                    self.process_recursive(&mut sc, ds, true);
                }
                Unit::Def(d) => {
                    if let Some(sym) = self.definition(&mut sc, d, true) {
                        if !sym.local {
                            info.exports.push((d.name.clone(), sym));
                        }
                    }
                    // Compound names of a named instance.
                    if let DefKind::Inst { .. } = d.kind {
                        if !d.local {
                            let prefix = format!("{}!", d.name);
                            for n in sc.ctx_order.clone() {
                                if n.starts_with(&prefix)
                                    && !info.exports.iter().any(|(k, _)| *k == n)
                                {
                                    if let Some(s) = sc.syms.get(&n) {
                                        info.exports.push((n.clone(), s.clone()));
                                    }
                                }
                            }
                        }
                    }
                }
                Unit::Instance(i) => {
                    let iloc = sc.loc(i.span);
                    if let Some((ti, defs)) = self.instance(&mut sc, i, None, true) {
                        let _ = ti;
                        for (n, s) in defs {
                            let mut s = s.clone();
                            s.local = i.local;
                            self.add_instance_symbol(&mut sc, &n, s.clone(), &iloc);
                            if !i.local {
                                info.exports.push((n.clone(), s));
                            }
                        }
                    }
                }
                Unit::Assume(name, e, _) => {
                    let saved_ls = self.st.ls_labels.len();
                    if name.is_some() {
                        self.push_ls();
                    }
                    let expr = self.expr(&mut sc, e);
                    let stmt_span = self.assume_span(&sc, e.span);
                    let stmt_loc = sc.loc(stmt_span);
                    let mut def = None;
                    if let Some(n) = name {
                        let labels = self.pop_ls();
                        let loc = sc.loc(stmt_span);
                        let node = self.g.add(
                            NK::ThmDef(Box::new(ThmDefData {
                                params: vec![],
                                body: Some(expr),
                                max_levels: vec![],
                                weights: vec![],
                                min_max_level: None,
                                op_level_cond: None,
                                is_leibniz: false,
                                is_leibniz_arg: None,
                                labels: labels.map(Rc::new),
                                is_theorem: false,
                                suffices: false,
                                local: false,
                                source: None,
                                module: Some(mod_id),
                            })),
                            n,
                            0,
                            &loc,
                        );
                        def = Some(node);
                        let sym = Sym::new(
                            Kind::Theorem,
                            0,
                            loc.clone(),
                            format!("{}@{}", m.name, loc),
                            node,
                        );
                        if self.add_definition(&mut sc, n, sym.clone(), stmt_span) {
                            info.exports.push((n.clone(), sym));
                        }
                    }
                    self.st.ls_labels.truncate(saved_ls);
                    self.st.ls_params.truncate(saved_ls);
                    let an = self.g.add(NK::Assume { expr, def }, "", 0, &stmt_loc);
                    self.g.mods[mod_id].top_level.push(an);
                }
                Unit::Theorem(name, e) => {
                    // Legacy form (not produced by the parser).
                    let body = self.expr(&mut sc, e);
                    let loc = sc.loc(e.span);
                    let t = self.g.add(
                        NK::Theorem {
                            def: None,
                            body,
                            proof: None,
                        },
                        "",
                        0,
                        &loc,
                    );
                    let _ = name;
                    self.g.mods[mod_id].top_level.push(t);
                    self.g.mods[mod_id].theorems.push(t);
                }
                Unit::TheoremFull(t) => {
                    if let Some(x) = self.theorem(&mut sc, t) {
                        info.exports.push(x);
                    }
                }
                Unit::UseOrHide(u) => {
                    let n = self.use_or_hide(&mut sc, u);
                    self.g.mods[mod_id].top_level.push(n);
                }
                Unit::Module(inner) => {
                    let iloc = sc.loc(inner.span);
                    if m.extends.contains(&inner.name) || nested_names.contains(&inner.name) {
                        let other = self
                            .ms
                            .get_parsed(&inner.name)
                            .map(|o| sc.loc(o.span))
                            .unwrap_or_else(|| NULL_LOC.into());
                        self.err(
                            code::MODULE_REDEFINED,
                            &iloc,
                            format!(
                                "Multiply-defined module '{}': this definition or declaration conflicts \nwith the one at {}.",
                                inner.name, other
                            ),
                        );
                    }
                    nested_names.insert(inner.name.clone());
                    self.nested_file
                        .insert(inner.name.clone(), file_mod.to_string());
                    let syms = sc.syms.clone();
                    let locals = sc.locals.clone();
                    let ii = self.module(inner, Some((syms, locals)), file_mod);
                    self.g.mods[mod_id].inner.push(ii.mod_id);
                    sc.java_key(&inner.name, true);
                }
                Unit::Separator => {}
            }
        }
        self.check_undefined_recursive(&sc);
        if outer_is_none {
            let syms = sc
                .syms
                .iter()
                .filter(|(_, s)| s.kind != Kind::BuiltIn)
                .map(|(n, s)| (n.clone(), s.loc.clone()))
                .collect();
            self.lint.insert(
                m.name.clone(),
                ModLint {
                    records: std::mem::take(&mut sc.records),
                    syms,
                    extends: m.extends.clone(),
                },
            );
        }
        info.param_free = info.decls.is_empty();
        info.ctx_keys = sc
            .java_keys
            .iter()
            .map(|(n, is_mod)| {
                let local = !*is_mod && sc.syms.get(n).is_some_and(|s| s.local);
                (n.clone(), *is_mod, local)
            })
            .collect();
        // ModuleNode.getConstantDecls / getVariableDecls.
        {
            let mut consts = vec![];
            let mut vars = vec![];
            for n in info.java_order() {
                if let Some(s) = sc.syms.get(&n) {
                    match self.g.kind(s.node) {
                        NK::Decl(DeclKind::Constant) => consts.push(s.node),
                        NK::Decl(DeclKind::Variable) => vars.push(s.node),
                        _ => {}
                    }
                }
            }
            consts.reverse();
            vars.reverse();
            self.g.mods[mod_id].java_consts = consts;
            self.g.mods[mod_id].java_vars = vars;
        }
        self.in_progress.pop();
        // Level checking (SANY: only if there were no errors so far).
        if outer_is_none {
            // Level checking (SANY does it only if there were no errors so
            // far; the caller filters accordingly).
            self.g.errs.clear();
            self.g.check_module(mod_id, 1);
            let errs = std::mem::take(&mut self.g.errs);
            for e in errs {
                self.level_msgs.push((
                    ErrorDetails {
                        code: e.code,
                        location: e.loc.to_string(),
                        message: e.msg,
                    },
                    m.name.clone(),
                ));
            }
            self.file_order.push(m.name.clone());
            self.cur_file.pop();
        }
        self.st.recursive_decls = saved_rec_decls;
        self.st.let_recursive = saved_let_rec;
        if let Some(s) = saved_state {
            self.st = s;
        }
        let info = Rc::new(info);
        self.infos.insert(m.name.clone(), info.clone());
        info
    }

    /// The span of an ASSUME statement (from its keyword) given its
    /// expression.
    fn assume_span(&mut self, sc: &Scope, e: Span) -> Span {
        let e = self.paren_span(sc, e);
        let toks = self.scope_tokens(sc);
        let end = toks.partition_point(|t| (t.line, t.col) < (e.line, e.col));
        for t in toks[..end].iter().rev() {
            if let crate::lexer::Tok::Kw(k) = &t.tok {
                if matches!(*k, "ASSUME" | "ASSUMPTION") {
                    return Span {
                        line: t.line,
                        col: t.col,
                        end_line: e.end_line,
                        end_col: e.end_col,
                    };
                }
            }
        }
        e
    }

    /// `Context.mergeExtendContext`.
    fn merge_extend(&mut self, sc: &mut Scope, n: &str, s: &Sym) {
        match sc.syms.get(n) {
            None => {
                self.ctx_insert(sc, n, s.clone());
            }
            Some(old) => {
                if old.origin == s.origin {
                    // Already visible from an enclosing module: still part
                    // of this (nested) module's own Context.
                    if !sc.own.contains(n) {
                        sc.own.insert(n.to_string());
                        self.ctx_add_node(sc, s.node);
                    }
                    return;
                }
                let kind_of = |s: &Sym| {
                    if s.kind.class() == 1 {
                        "declaration"
                    } else {
                        "definition"
                    }
                };
                if old.kind.class() == s.kind.class() {
                    let (k, l) = (kind_of(old), old.loc.clone());
                    let loc = s.loc.clone();
                    self.err(
                        code::EXTENDED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY,
                        &loc,
                        format!(
                            "Warning: the {} of '{}' conflicts with \nits {} at {}.",
                            k, n, k, l
                        ),
                    );
                } else {
                    let (k1, k2, l) = (kind_of(s), kind_of(old), old.loc.clone());
                    let loc = s.loc.clone();
                    self.err(
                        code::EXTENDED_MODULES_SYMBOL_UNIFICATION_CONFLICT,
                        &loc,
                        format!(
                            "The {} of '{}' conflicts with \nits {} at {}.",
                            k1, n, k2, l
                        ),
                    );
                }
            }
        }
    }

    /// `SymbolTable.addSymbol` (declarations, parameters, bound symbols).
    pub(crate) fn add_symbol(&mut self, sc: &mut Scope, n: &str, s: Sym) -> bool {
        let cur = sc.lookup(n).cloned();
        match cur {
            None => {
                if matches!(s.kind, Kind::Param | Kind::Bound | Kind::New | Kind::Step) {
                    sc.locals.push((n.to_string(), s));
                } else {
                    self.ctx_insert(sc, n, s);
                }
                true
            }
            Some(c) => {
                if c.origin == s.origin {
                    return true;
                }
                if c.kind == Kind::BuiltIn {
                    let loc = s.loc.clone();
                    self.err(
                        code::BUILT_IN_SYMBOL_REDEFINED,
                        &loc,
                        format!(
                            "Symbol {} is a built-in operator, and cannot be redefined.",
                            n
                        ),
                    );
                    return false;
                }
                let loc = s.loc.clone();
                self.err(
                    code::SYMBOL_REDEFINED,
                    &loc,
                    format!(
                        "Multiply-defined symbol '{}': this definition or declaration conflicts \nwith the one at {}.",
                        n, c.loc
                    ),
                );
                false
            }
        }
    }

    /// Symbols imported by an unnamed INSTANCE (`SymbolTable.addSymbol`).
    fn add_instance_symbol(&mut self, sc: &mut Scope, n: &str, s: Sym, loc: &str) {
        match sc.syms.get(n).cloned() {
            None => {
                self.ctx_insert(sc, n, s);
            }
            Some(c) => {
                if c.origin == s.origin {
                    return;
                }
                if c.kind == Kind::BuiltIn {
                    self.err(
                        code::BUILT_IN_SYMBOL_REDEFINED,
                        loc,
                        format!(
                            "Symbol {} is a built-in operator, and cannot be redefined.",
                            n
                        ),
                    );
                } else if c.kind.class() != s.kind.class() || c.arity != s.arity {
                    self.err(
                        code::SYMBOL_REDEFINED,
                        loc,
                        format!(
                            "Multiply-defined symbol '{}': this definition or declaration conflicts \nwith the one at {}.",
                            n, c.loc
                        ),
                    );
                } else {
                    self.err(
                        code::INSTANCED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY,
                        loc,
                        format!("Multiple declarations or definitions for symbol {}.  \nThis duplicates the one at {}.", n, c.loc),
                    );
                }
            }
        }
    }

    /// Adding an operator/function/theorem definition (Generator: "Operator
    /// %s already defined or declared.", RECURSIVE handling).
    pub(crate) fn add_definition(&mut self, sc: &mut Scope, n: &str, s: Sym, span: Span) -> bool {
        let loc = sc.loc(span);
        match sc.lookup(n).cloned() {
            None => {
                self.ctx_insert(sc, n, s);
                true
            }
            Some(c) if c.kind == Kind::BuiltIn => {
                self.err(
                    code::BUILT_IN_SYMBOL_REDEFINED,
                    &loc,
                    format!(
                        "Symbol {} is a built-in operator, and cannot be redefined.",
                        n
                    ),
                );
                false
            }
            Some(_) => {
                self.err(
                    code::SYMBOL_REDEFINED,
                    &loc,
                    format!("Operator {} already defined or declared.", n),
                );
                false
            }
        }
    }

    pub(crate) fn add_local_def(&mut self, sc: &mut Scope, n: &str, s: Sym, span: Span) -> bool {
        let loc = sc.loc(span);
        match sc.lookup(n).cloned() {
            None => {
                sc.locals.push((n.to_string(), s));
                true
            }
            Some(c) if c.kind == Kind::BuiltIn => {
                self.err(
                    code::BUILT_IN_SYMBOL_REDEFINED,
                    &loc,
                    format!(
                        "Symbol {} is a built-in operator, and cannot be redefined.",
                        n
                    ),
                );
                false
            }
            Some(_) => {
                self.err(
                    code::SYMBOL_REDEFINED,
                    &loc,
                    format!("Operator {} already defined or declared.", n),
                );
                false
            }
        }
    }

    // ------------------------------------------------------- recursion

    /// `processRecursive`.
    pub(crate) fn process_recursive(&mut self, sc: &mut Scope, ds: &[OpDecl], top: bool) {
        if self.st.unresolved_sum == 0 {
            self.st.recursive_section_count += 1;
        }
        let lvl = self.st.cur_level;
        self.st.unresolved_cnt[lvl] += ds.len() as i32;
        self.st.unresolved_sum += ds.len() as i32;
        for d in ds {
            let loc = sc.loc(d.span);
            // buildParameter's OpDeclNode (not kept).
            self.g.skip_uids(1);
            let params: Vec<Id> = (0..d.arity)
                .map(|_| self.g.add(NK::FormalParam, "", 0, ""))
                .collect();
            let mut od = OpDefData::new(LDK::UserDefined, params, None);
            od.is_defined = false;
            od.in_recursive = true;
            od.in_recursive_section = true;
            od.recursive_section = self.st.recursive_section_count;
            od.let_in_level = lvl as i32;
            od.module = Some(sc.mod_id);
            let node = self.g.add(
                NK::OpDef(Box::new(od)),
                crate::parser::sany_canonical(&d.name),
                d.arity as i32,
                &loc,
            );
            self.g.mods[sc.mod_id].rec_section.push(node);
            self.st.recursive_decls.push((node, d.name.clone()));
            let sym = Sym::new(
                Kind::Recursive { defined: false },
                d.arity,
                loc.clone(),
                format!("{}@{}", sc.module, loc),
                node,
            );
            if top {
                self.add_symbol(sc, &d.name, sym);
            } else {
                match sc.lookup(&d.name).cloned() {
                    None => sc.locals.push((d.name.clone(), sym)),
                    Some(_) => {
                        self.add_symbol(sc, &d.name, sym);
                    }
                }
            }
        }
    }

    /// `setOpDefNodeRecursionFields`.
    pub(crate) fn set_recursion_fields(&mut self, sc: &Scope, node: Id) {
        let lvl = self.st.cur_level;
        let sum = self.st.unresolved_sum;
        let cnt = self.st.unresolved_cnt[lvl];
        let sec = self.st.recursive_section_count;
        if let Some(d) = self.g.opdef_mut(node) {
            d.let_in_level = lvl as i32;
            if sum > 0 {
                d.recursive_section = sec;
                d.in_recursive_section = cnt > 0;
            }
        }
        if sum > 0 {
            self.g.mods[sc.mod_id].rec_section.push(node);
        }
    }

    /// `endOpDefNode` for a definition of a RECURSIVE-declared operator.
    pub(crate) fn end_recursive(&mut self, node: Id) {
        let lvl = self.st.cur_level;
        if let Some(d) = self.g.opdef_mut(node) {
            d.is_defined = true;
            if d.in_recursive {
                self.st.unresolved_cnt[lvl] -= 1;
                self.st.unresolved_sum -= 1;
            }
        }
    }

    /// `checkForUndefinedRecursiveOps`.
    pub(crate) fn check_undefined_recursive(&mut self, _sc: &Scope) {
        let lvl = self.st.cur_level;
        if self.st.unresolved_cnt.get(lvl).copied().unwrap_or(0) > 0 {
            let decls = self.st.recursive_decls.clone();
            for (n, name) in decls {
                let d = self.g.opdef(n).unwrap();
                if d.let_in_level == lvl as i32 && d.in_recursive && !d.is_defined {
                    let loc = self.g.nodes[n].loc.to_string();
                    self.err(
                        code::RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED,
                        &loc,
                        format!(
                            "Symbol {} declared in RECURSIVE statement but not defined.",
                            name
                        ),
                    );
                }
            }
        }
    }

    // ---------------------------------------------------------- labels

    pub(crate) fn push_ls(&mut self) {
        self.st.ls_labels.push(None);
        self.st.ls_params.push(vec![]);
    }

    pub(crate) fn pop_ls(&mut self) -> Option<HashMap<String, Id>> {
        self.st.ls_params.pop();
        self.st.ls_labels.pop().flatten()
    }

    pub(crate) fn in_opdef(&self) -> bool {
        !self.st.ls_labels.is_empty()
    }

    pub(crate) fn push_formal_params(&mut self, ps: Vec<Id>) {
        if !self.in_opdef() {
            return;
        }
        self.st.ls_params.last_mut().unwrap().push(ps);
    }

    pub(crate) fn pop_formal_params(&mut self) {
        if !self.in_opdef() {
            return;
        }
        self.st.ls_params.last_mut().unwrap().pop();
    }

    pub(crate) fn no_labels_allowed(&self) -> bool {
        (2..=self.st.ap_depth).any(|i| self.st.in_scope_of_ap_decl.get(i).copied().unwrap_or(false))
    }

    // ---------------------------------------------------------- definitions

    pub(crate) fn new_param(
        &mut self,
        sc: &Scope,
        name: &str,
        arity: usize,
        loc: &str,
    ) -> (Id, Sym) {
        let node = self.g.add(
            NK::FormalParam,
            crate::parser::sany_canonical(name),
            arity as i32,
            loc,
        );
        let s = Sym::new(
            Kind::Param,
            arity,
            loc.to_string(),
            format!("param@{}@{}#{}", sc.module, node, name),
            node,
        );
        (node, s)
    }

    /// Locations of the parameters of the definition `d` (the syntax nodes
    /// `processOperator` / `processModuleDefinition` give the
    /// `FormalParamNode`s: `f(_, _)` and `_+_` include their underscores).
    pub(crate) fn def_param_locs(
        &mut self,
        sc: &Scope,
        d: &OpDef,
        params: &[Param],
    ) -> Vec<String> {
        use crate::lexer::Tok;
        let fallback = || vec![sc.loc(d.span); params.len()];
        if params.is_empty() {
            return vec![];
        }
        // The tokens of the left-hand side (up to `==`).
        let all = self.scope_tokens(sc);
        let start = all.partition_point(|t| (t.line, t.col) < (d.span.line, d.span.col));
        let mut toks: Vec<crate::lexer::Token> = vec![];
        for t in &all[start..] {
            if (t.end_line, t.end_col) > (d.span.end_line, d.span.end_col)
                || matches!(&t.tok, Tok::Sym(x) if x == "==")
            {
                break;
            }
            toks.push(t.clone());
        }
        if matches!(toks.first().map(|t| &t.tok), Some(Tok::Kw("LOCAL"))) {
            toks.remove(0);
        }
        if toks.is_empty() {
            return fallback();
        }
        let span_of = |a: &crate::lexer::Token, b: &crate::lexer::Token| Span {
            line: a.line,
            col: a.col,
            end_line: b.end_line,
            end_col: b.end_col,
        };
        let is_open = |t: &crate::lexer::Token| matches!(&t.tok, Tok::Sym(s) if s == "(");
        if toks.len() > 1 && is_open(&toks[1]) && matches!(&toks[0].tok, Tok::Ident(_)) {
            // Name(p1, ..., pn)
            let mut out = vec![];
            let mut depth = 0;
            let mut start: Option<usize> = None;
            for i in 1..toks.len() {
                let t = &toks[i];
                let sym = match &t.tok {
                    Tok::Sym(s) => s.as_str(),
                    _ => "",
                };
                if sym == "(" {
                    depth += 1;
                    if depth == 1 {
                        continue;
                    }
                }
                if depth == 1 && (sym == "," || sym == ")") {
                    if let Some(st) = start.take() {
                        out.push(sc.loc(span_of(&toks[st], &toks[i - 1])));
                    }
                    if sym == ")" {
                        break;
                    }
                    continue;
                }
                if sym == ")" {
                    depth -= 1;
                }
                if start.is_none() {
                    start = Some(i);
                }
            }
            if out.len() == params.len() {
                return out;
            }
            return fallback();
        }
        let tl = |t: &crate::lexer::Token| sc.loc(Self::tok_span(t));
        if params.len() == 2 && toks.len() >= 3 {
            return vec![tl(&toks[0]), tl(&toks[2])];
        }
        if params.len() == 1 && toks.len() >= 2 {
            if toks[0].image == params[0].name() {
                return vec![tl(&toks[0])];
            }
            return vec![tl(&toks[1])];
        }
        fallback()
    }

    /// Check a definition and add it to the scope (module level when
    /// `top`, else as a local, e.g. in LET). Returns the symbol. LET-level
    /// module definitions append their instance node to `insts`.
    pub(crate) fn definition(&mut self, sc: &mut Scope, d: &OpDef, top: bool) -> Option<Sym> {
        self.definition_in(sc, d, top, None)
    }

    pub(crate) fn definition_in(
        &mut self,
        sc: &mut Scope,
        d: &OpDef,
        top: bool,
        mut let_out: Option<&mut (Vec<Id>, Vec<Id>)>,
    ) -> Option<Sym> {
        let loc = sc.loc(d.span);
        let origin = format!("{}@{}", sc.module, loc);
        let gname = crate::parser::sany_canonical(&d.name).to_string();
        match &d.kind {
            DefKind::Op { params, body } => {
                let base = sc.locals.len();
                let rec = match sc.lookup(&d.name) {
                    Some(s) if s.kind == (Kind::Recursive { defined: false }) => Some(s.clone()),
                    _ => None,
                };
                let mut pnodes = vec![];
                let plocs = self.def_param_locs(sc, d, params);
                for (p, ploc) in params.iter().zip(&plocs) {
                    let (pn, ps) = self.new_param(sc, p.name(), p.arity(), ploc);
                    pnodes.push(pn);
                    self.add_symbol(sc, p.name(), ps);
                }
                let mut is_rec = false;
                let mut rec_node = None;
                if let Some(r) = &rec {
                    let rd = self.g.opdef(r.node).unwrap();
                    if rd.let_in_level == self.st.cur_level as i32 {
                        is_rec = true;
                        let mut ok = rd.params.len() == params.len();
                        if ok {
                            for p in params {
                                ok = p.arity() == 0;
                            }
                        }
                        if !ok {
                            self.err(
                                code::RECURSIVE_OPERATOR_DECLARATION_DEFINITION_ARITY_MISMATCH,
                                &loc,
                                format!(
                                    "Definition of {} has different arity than its RECURSIVE declaration.",
                                    d.name
                                ),
                            );
                        }
                        let od = self.g.opdef_mut(r.node).unwrap();
                        od.params = pnodes.clone();
                        let n = pnodes.len();
                        od.max_levels.resize(n, 3);
                        od.weights.resize(n, 0);
                        od.is_leibniz_arg.resize(n, true);
                        rec_node = Some(r.node);
                    } else {
                        self.err(
                            code::RECURSIVE_OPERATOR_DEFINED_IN_WRONG_LET_IN_LEVEL,
                            &loc,
                            format!(
                                "Recursive operator {} defined at wrong LET/IN level.",
                                d.name
                            ),
                        );
                    }
                }
                self.push_ls();
                let body_node = self.expr(sc, body);
                let labels = self.pop_ls();
                let decl_built = self.decl_built(sc, body);
                sc.locals.truncate(base);
                let node = if is_rec {
                    let n = rec_node.unwrap();
                    self.end_recursive(n);
                    {
                        let od = self.g.opdef_mut(n).unwrap();
                        od.body = Some(body_node);
                        od.labels = labels.map(Rc::new);
                        // endOpDefNode keeps the declaration's localness
                        // (false): a LOCAL recursive operator is not local.
                    }
                    self.g.nodes[n].loc = Rc::from(loc.as_str());
                    self.g.nodes[n].arity = params.len() as i32;
                    n
                } else {
                    let mut od = OpDefData::new(LDK::UserDefined, pnodes, Some(body_node));
                    od.labels = labels.map(Rc::new);
                    od.local = d.local;
                    od.module = Some(sc.mod_id);
                    let n = self
                        .g
                        .add(NK::OpDef(Box::new(od)), &gname, params.len() as i32, &loc);
                    self.set_recursion_fields(sc, n);
                    n
                };
                let sym = Sym {
                    local: d.local,
                    decl_built,
                    ..Sym::new(Kind::Def, params.len(), loc.clone(), origin, node)
                };
                if is_rec {
                    // Replaces the RECURSIVE declaration's symbol.
                    let mut s = sym.clone();
                    s.origin = rec.unwrap().origin;
                    s.local = false;
                    if let Some(slot) = sc.locals.iter_mut().rev().find(|(k, _)| *k == d.name) {
                        slot.1 = s.clone();
                    } else {
                        sc.syms.insert(d.name.clone(), s.clone());
                    }
                    if top {
                        self.ctx_add_node(sc, node);
                    }
                    if let Some(lo) = let_out.as_deref_mut() {
                        lo.0.push(node);
                    }
                    return Some(s);
                }
                let ok = if top {
                    self.add_definition(sc, &d.name, sym.clone(), d.span)
                } else {
                    self.add_local_def(sc, &d.name, sym.clone(), d.span)
                };
                if let Some(lo) = let_out.as_deref_mut() {
                    lo.0.push(node);
                }
                if ok {
                    Some(sym)
                } else {
                    None
                }
            }
            DefKind::Fun { bounds, body } => self.function_def(sc, d, bounds, body, top, let_out),
            DefKind::Inst { params, inst } => {
                let base = sc.locals.len();
                let mut pnodes = vec![];
                let plocs = self.def_param_locs(sc, d, params);
                for (p, ploc) in params.iter().zip(&plocs) {
                    let (pn, ps) = self.new_param(sc, p.name(), p.arity(), ploc);
                    pnodes.push(pn);
                    self.add_symbol(sc, p.name(), ps);
                }
                let r = self.instance(sc, inst, Some((&d.name, &pnodes, d.local, d.span)), top);
                sc.locals.truncate(base);
                // The module instance node itself.
                let mut od = OpDefData::new(LDK::ModuleInstance, pnodes.clone(), None);
                od.local = d.local;
                let node = self
                    .g
                    .add(NK::OpDef(Box::new(od)), &gname, params.len() as i32, &loc);
                let sym = Sym {
                    local: d.local,
                    ..Sym::new(
                        Kind::ModDef(inst.module.clone()),
                        params.len(),
                        loc.clone(),
                        origin,
                        node,
                    )
                };
                if let Some((inst_node, defs)) = r {
                    if let Some(lo) = let_out.as_deref_mut() {
                        for (_, s) in &defs {
                            lo.0.push(s.node);
                        }
                        lo.1.push(inst_node);
                    } else if top {
                        self.g.mods[sc.mod_id].top_level.retain(|x| *x != inst_node);
                        // Named instances are InstanceNodes of the module.
                        self.g.mods[sc.mod_id].top_level.push(inst_node);
                    }
                    for (n, s) in defs {
                        if top {
                            if sc.syms.contains_key(&n) {
                                continue;
                            }
                            self.ctx_insert(sc, &n, s);
                        } else {
                            sc.locals.push((n, s));
                        }
                    }
                }
                if let Some(lo) = let_out.as_deref_mut() {
                    lo.0.push(node);
                }
                let ok = if top {
                    self.add_definition(sc, &d.name, sym.clone(), d.span)
                } else {
                    self.add_local_def(sc, &d.name, sym.clone(), d.span)
                };
                if ok {
                    Some(sym)
                } else {
                    None
                }
            }
        }
    }

    /// `processFunction`.
    fn function_def(
        &mut self,
        sc: &mut Scope,
        d: &OpDef,
        bounds: &[Bound],
        body: &Expr,
        top: bool,
        mut let_out: Option<&mut (Vec<Id>, Vec<Id>)>,
    ) -> Option<Sym> {
        let loc = sc.loc(d.span);
        let origin = format!("{}@{}", sc.module, loc);
        let base = sc.locals.len();
        let (ranges, bvars, tuples, flat) = self.quant_bounds(sc, bounds, d.span);
        let existing = sc.lookup(&d.name).cloned();
        let fcn_decl = self.g.add(NK::FormalParam, &d.name, 0, &loc);
        let oan = self.g.add(
            NK::OpAppl(Box::new(OpApplData {
                op: self.g.builtin("$NonRecursiveFcnSpec"),
                operands: vec![],
                ranges,
                unbounded: vec![fcn_decl],
                bounded: bvars,
                tuples,
                sub_expression_of: None,
            })),
            "",
            0,
            &loc,
        );
        let mut node = None;
        let mut is_rec = false;
        match &existing {
            None => {
                let mut od = OpDefData::new(LDK::UserDefined, vec![], Some(oan));
                od.local = d.local;
                od.module = Some(sc.mod_id);
                let n = self.g.add(NK::OpDef(Box::new(od)), &d.name, 0, &loc);
                self.set_recursion_fields(sc, n);
                node = Some(n);
            }
            Some(s) if s.kind == (Kind::Recursive { defined: false }) => {
                let rd = self.g.opdef(s.node).unwrap();
                if rd.let_in_level == self.st.cur_level as i32 {
                    is_rec = true;
                    if s.arity == 0 {
                        self.end_recursive(s.node);
                        let od = self.g.opdef_mut(s.node).unwrap();
                        od.body = Some(oan);
                        self.g.nodes[s.node].loc = Rc::from(loc.as_str());
                    } else {
                        self.err(
                            code::RECURSIVE_OPERATOR_DECLARATION_DEFINITION_ARITY_MISMATCH,
                            &loc,
                            format!(
                                "Function {} has operator arguments in its RECURSIVE declaration.",
                                d.name
                            ),
                        );
                    }
                    node = Some(s.node);
                } else {
                    self.err(
                        code::RECURSIVE_OPERATOR_DEFINED_IN_WRONG_LET_IN_LEVEL,
                        &loc,
                        format!(
                            "Recursive function {} defined at wrong LET/IN level.",
                            d.name
                        ),
                    );
                }
            }
            Some(s) if s.kind == Kind::BuiltIn => {
                self.err(
                    code::BUILT_IN_SYMBOL_REDEFINED,
                    &loc,
                    format!(
                        "Symbol {} is a built-in operator, and cannot be redefined.",
                        d.name
                    ),
                );
            }
            Some(_) => {
                self.err(
                    code::SYMBOL_REDEFINED,
                    &loc,
                    format!("Function name `{}' already defined or declared.", d.name),
                );
            }
        }
        let sym = node.map(|n| Sym {
            local: d.local,
            ..Sym::new(Kind::Def, 0, loc.clone(), origin.clone(), n)
        });
        // The function is visible in its own body (as the function's
        // bound symbol when not yet defined, else its definition).
        if let Some(s) = &sym {
            if is_rec {
                let mut s2 = s.clone();
                s2.origin = existing.as_ref().unwrap().origin.clone();
                if let Some(slot) = sc.locals.iter_mut().rev().find(|(k, _)| *k == d.name) {
                    slot.1 = s2;
                } else {
                    sc.syms.insert(d.name.clone(), s2);
                }
            } else if top {
                self.ctx_insert(sc, &d.name, s.clone());
            } else {
                sc.locals.push((d.name.clone(), s.clone()));
            }
        }
        if existing.is_none() {
            // In Java the body sees the function name as fcnDeclForRecursion
            // (a FormalParamNode); `recursionCheck` turns the spec recursive.
            let fs = Sym::new(
                Kind::Bound,
                0,
                loc.clone(),
                format!("fcn@{}", fcn_decl),
                fcn_decl,
            );
            sc.locals.push((d.name.clone(), fs));
        }
        self.st.functions.push((d.name.clone(), oan));
        self.push_ls();
        self.push_formal_params(flat);
        let body_node = self.expr(sc, body);
        self.pop_formal_params();
        let labels = self.pop_ls();
        self.st.functions.pop();
        let nrfs = self.g.builtin("$NonRecursiveFcnSpec");
        if let NK::OpAppl(a) = &mut self.g.nodes[oan].kind {
            a.operands = vec![Some(body_node)];
            if a.op == nrfs {
                a.unbounded = vec![];
            }
        }
        let decl_built = self.decl_built(sc, body);
        sc.locals.truncate(base);
        if let Some(n) = node {
            if let Some(od) = self.g.opdef_mut(n) {
                od.labels = labels.map(Rc::new);
            }
            // LET definitions are not in the module's Context.
            if top {
                self.ctx_add_node(sc, n);
            }
            if let Some(lo) = let_out.as_deref_mut() {
                lo.0.push(n);
            }
        }
        let sym = sym.map(|s| Sym { decl_built, ..s });
        if let Some(s) = &sym {
            if is_rec {
                let mut s2 = s.clone();
                s2.origin = existing.as_ref().unwrap().origin.clone();
                if let Some(slot) = sc.locals.iter_mut().rev().find(|(k, _)| *k == d.name) {
                    slot.1 = s2;
                } else {
                    sc.syms.insert(d.name.clone(), s2);
                }
            } else if top {
                sc.syms.insert(d.name.clone(), s.clone());
            } else {
                sc.locals.push((d.name.clone(), s.clone()));
            }
        }
        sym
    }

    /// `processQuantBoundArgs`: generates the ranges, then binds the
    /// identifiers. Returns (ranges, bound symbols, tuple flags, flattened).
    pub(crate) fn quant_bounds(
        &mut self,
        sc: &mut Scope,
        bs: &[Bound],
        span: Span,
    ) -> (Vec<Id>, Vec<Vec<Id>>, Vec<bool>, Vec<Id>) {
        let mut ranges = vec![];
        for b in bs {
            let r = match &b.set {
                Some(s) => self.expr(sc, s),
                None => self.g.null,
            };
            ranges.push(r);
        }
        let mut bvars = vec![];
        let mut tuples = vec![];
        let mut flat = vec![];
        for b in bs {
            let mut v = vec![];
            for n in b.names() {
                let id = match &b.set {
                    // The identifier declared right before its `\in S`.
                    Some(set) => {
                        let toks = self.scope_tokens(sc);
                        let at = (set.span.line, set.span.col);
                        let lo = toks.partition_point(|t| (t.line, t.col) < (span.line, span.col));
                        let hi = toks.partition_point(|t| (t.line, t.col) < at);
                        let found = toks[lo..hi.max(lo)]
                            .iter()
                            .rev()
                            .find(|t| t.image == n)
                            .map(Self::tok_span);
                        match found {
                            Some(sp) => {
                                let l = sc.loc(sp);
                                self.bind_at(sc, &n, l)
                            }
                            None => self.bind(sc, &n, span),
                        }
                    }
                    None => self.bind(sc, &n, span),
                };
                v.push(id);
                flat.push(id);
            }
            tuples.push(matches!(b.pat, BoundPat::Tuple(_)));
            bvars.push(v);
        }
        (ranges, bvars, tuples, flat)
    }

    /// `span` extended to a `LOCAL` keyword right before it (SANY's syntax
    /// node of a LOCAL definition or instance starts there).
    pub(crate) fn with_local_kw(&mut self, sc: &Scope, span: Span) -> Span {
        let toks = self.scope_tokens(sc);
        let i = toks.partition_point(|t| (t.line, t.col) < (span.line, span.col));
        if i > 0 && matches!(toks[i - 1].tok, crate::lexer::Tok::Kw("LOCAL")) {
            let t = &toks[i - 1];
            return Span {
                line: t.line,
                col: t.col,
                end_line: span.end_line,
                end_col: span.end_col,
            };
        }
        span
    }

    /// Bind a bound identifier (`FormalParamNode`).
    pub(crate) fn bind(&mut self, sc: &mut Scope, n: &str, span: Span) -> Id {
        let loc = self.ident_loc(sc, span, n);
        self.bind_at(sc, n, loc)
    }

    /// [`Self::bind`] with the given location.
    pub(crate) fn bind_at(&mut self, sc: &mut Scope, n: &str, loc: String) -> Id {
        let node = self.g.add(NK::FormalParam, n, 0, &loc);
        let s = Sym::new(
            Kind::Bound,
            0,
            loc.clone(),
            format!("bound@{}@{}", node, n),
            node,
        );
        self.add_symbol(sc, n, s);
        node
    }

    // ----------------------------------------------------------- instances

    /// `processSubst` + `generateInstance` / `processModuleDefinition`.
    /// `named` is `(name, params, local, def span)` for `I(p) == INSTANCE M`.
    /// Returns the InstanceNode and the symbols it defines.
    pub(crate) fn instance(
        &mut self,
        sc: &mut Scope,
        i: &Instance,
        named: Option<(&str, &[Id], bool, Span)>,
        top: bool,
    ) -> Option<(Id, Vec<(String, Sym)>)> {
        let ispan = if i.local && named.is_none() {
            self.with_local_kw(sc, i.span)
        } else {
            i.span
        };
        let iloc = sc.loc(ispan);
        let def_span = named.map(|n| n.3).unwrap_or(i.span);
        let ti = self.info_for(&i.module, &iloc)?;
        let tm = ti.mod_id;
        // instanceeModule.setInstantiated(true)
        self.g.mods[tm].instantiated = true;
        // processSubst: the declarations of the instancee in the order of
        // its Context hashtable; the template SubstInNode, then the implicit
        // substitutions `c <- c` for those whose name resolves here.
        let jdecls: Vec<(String, Sym)> = ti
            .java_order()
            .into_iter()
            .filter_map(|n| {
                ti.decls
                    .iter()
                    .rev()
                    .find(|(k, _)| *k == n)
                    .map(|(k, s)| (k.clone(), s.clone()))
            })
            .collect();
        self.g.skip_uids(1);
        let mut implicit: HashMap<String, Id> = HashMap::new();
        // The implicit substitutions have the location of the INSTANCE
        // statement or of the module definition.
        let sloc = if named.is_some() {
            sc.loc(def_span)
        } else {
            iloc.clone()
        };
        for (n, d) in &jdecls {
            if let Some(s) = sc.lookup(n).cloned() {
                let node = if d.arity > 0 {
                    self.g
                        .add(NK::OpArg { op: s.node }, "", s.arity as i32, &sloc)
                } else {
                    self.appl_sym(s.node, vec![], &sloc)
                };
                implicit.insert(n.clone(), node);
            }
        }
        // Implicit substitutions: declarations with a symbol of the same name.
        let mut substs: Vec<(String, Id, Option<Id>)> = ti
            .decls
            .iter()
            .map(|(n, s)| (n.clone(), s.node, None))
            .collect();
        let mut explicit_order: Vec<String> = vec![];
        let mut seen: HashSet<&str> = HashSet::new();
        for (n, e) in &i.subst {
            if !seen.insert(n.as_str()) {
                self.err(
                    code::INSTANCE_SUBSTITUTION_SYMBOL_REDEFINED_MULTIPLE_TIMES,
                    &iloc,
                    format!("Multiple substitutions for symbol '{}' in substitution.", n),
                );
            }
            let decl = ti
                .decls
                .iter()
                .rev()
                .find(|(k, _)| k == n)
                .map(|(_, s)| s.clone());
            match decl {
                None => {
                    self.err(
                        code::INSTANCE_SUBSTITUTION_ILLEGAL_SYMBOL_REDEFINITION,
                        &iloc,
                        format!(
                            "Identifier '{}' is not a legal target of a substitution. \nA legal target must be a declared CONSTANT or VARIABLE in the module being instantiated. \n(Also, check the spelling of the identifier.)",
                            n
                        ),
                    );
                    self.expr(sc, e);
                }
                Some(d) => {
                    let v = if d.arity > 0 {
                        self.subst_op_arg(sc, e, d.arity, n)
                    } else {
                        self.expr(sc, e)
                    };
                    if let Some(slot) = substs.iter_mut().find(|(k, _, _)| k == n) {
                        slot.2 = Some(v);
                    }
                    explicit_order.push(n.clone());
                }
            }
        }
        for (n, dnode, v) in substs.iter_mut() {
            if v.is_some() {
                continue;
            }
            let d = ti
                .decls
                .iter()
                .rev()
                .find(|(k, _)| k == n)
                .unwrap()
                .1
                .clone();
            match sc.lookup(n).cloned() {
                None => {
                    self.err(
                        code::INSTANCE_SUBSTITUTION_MISSING_SYMBOL,
                        &iloc,
                        format!("Substitution missing for symbol {} declared at {} \nand instantiated in module {}.", n, d.loc, sc.module),
                    );
                }
                Some(s) => {
                    if s.arity != d.arity {
                        self.err(
                            code::INSTANCE_SUBSTITUTION_OPERATOR_CONSTANT_INCORRECT_ARITY,
                            &iloc,
                            format!("An operator must be substituted for symbol '{}', and it must have arity {}.", n, d.arity),
                        );
                    }
                    *v = implicit.get(n.as_str()).copied();
                }
            }
            let _ = dnode;
        }
        // SubstInNode.substs: the implicit substitutions in declaration
        // order (explicit ones replacing them), then the other explicit ones.
        let mut order: Vec<String> = jdecls
            .iter()
            .filter(|(n, _)| implicit.contains_key(n))
            .map(|(n, _)| n.clone())
            .collect();
        for n in explicit_order {
            if !order.contains(&n) {
                order.push(n);
            }
        }
        let substs: Rc<Vec<(Id, Id)>> = Rc::new(
            order
                .iter()
                .filter_map(|n| {
                    substs
                        .iter()
                        .find(|(k, _, _)| k == n)
                        .and_then(|(_, d, v)| v.map(|v| (*d, v)))
                })
                .collect(),
        );
        let def_loc = sc.loc(def_span);
        let local = named.map(|n| n.2).unwrap_or(i.local);
        let mut out: Vec<(String, Sym)> = vec![];
        let param_free = ti.param_free;
        let decl_names: HashSet<&String> = ti.decls.iter().map(|(n, _)| n).collect();
        // generateInstance / processModuleDefinition: the OpDefNodes of the
        // instancee's Context in hashtable order, then its
        // ThmOrAssumpDefNodes.
        let mut ops: Vec<(String, Sym)> = vec![];
        let mut thms: Vec<(String, Sym)> = vec![];
        for n in ti.java_order() {
            if let Some((_, s)) = ti.exports.iter().rev().find(|(k, _)| *k == n) {
                match self.g.kind(s.node) {
                    NK::OpDef(_) => ops.push((n, s.clone())),
                    NK::ThmDef(_) => thms.push((n, s.clone())),
                    _ => {}
                }
            }
        }
        let ordered: Vec<(String, Sym)> = ops.into_iter().chain(thms).collect();
        match named {
            Some((name, params, _, _)) => {
                for (n, s) in &ordered {
                    if decl_names.contains(n) || s.local {
                        continue;
                    }
                    let qn = format!("{}!{}", name, n);
                    match self.g.kind(s.node).clone() {
                        NK::OpDef(od) if od.kind == LDK::UserDefined => {
                            let mut ps = params.to_vec();
                            ps.extend(od.params.iter().copied());
                            let body = if !substs.is_empty() {
                                od.body.map(|b| {
                                    self.add_subst_in(
                                        sc.mod_id,
                                        NK::SubstIn {
                                            substs: substs.clone(),
                                            body: b,
                                            module: tm,
                                            ap: false,
                                        },
                                        &def_loc,
                                    )
                                })
                            } else {
                                od.body
                            };
                            let mut nd = OpDefData::new(LDK::UserDefined, ps.clone(), body);
                            nd.labels = od.labels.clone();
                            nd.local = local;
                            nd.source = Some(od.source.unwrap_or(s.node));
                            nd.module = Some(sc.mod_id);
                            let gq = format!("{}!{}", name, self.g.name(s.node));
                            let node =
                                self.g
                                    .add(NK::OpDef(Box::new(nd)), &gq, ps.len() as i32, &def_loc);
                            self.set_recursion_fields(sc, node);
                            out.push((
                                qn,
                                Sym {
                                    local,
                                    ..Sym::new(
                                        Kind::Def,
                                        ps.len(),
                                        def_loc.clone(),
                                        format!("{}#{}", s.origin, def_loc),
                                        node,
                                    )
                                },
                            ));
                        }
                        NK::OpDef(od) if od.kind == LDK::ModuleInstance => {
                            let mut ps = params.to_vec();
                            ps.extend(od.params.iter().copied());
                            let mut nd = OpDefData::new(LDK::ModuleInstance, ps.clone(), None);
                            nd.local = local;
                            let gq = format!("{}!{}", name, self.g.name(s.node));
                            let node =
                                self.g
                                    .add(NK::OpDef(Box::new(nd)), &gq, ps.len() as i32, &def_loc);
                            out.push((
                                qn,
                                Sym {
                                    local,
                                    ..Sym::new(
                                        s.kind.clone(),
                                        ps.len(),
                                        def_loc.clone(),
                                        format!("{}#{}", s.origin, def_loc),
                                        node,
                                    )
                                },
                            ));
                        }
                        NK::ThmDef(td) => {
                            let mut ps = params.to_vec();
                            ps.extend(td.params.iter().copied());
                            let body = if !substs.is_empty() {
                                td.body.map(|b| {
                                    self.add_subst_in(
                                        sc.mod_id,
                                        NK::SubstIn {
                                            substs: substs.clone(),
                                            body: b,
                                            module: tm,
                                            ap: true,
                                        },
                                        &def_loc,
                                    )
                                })
                            } else {
                                td.body
                            };
                            let mut nd = (*td).clone();
                            nd.params = ps.clone();
                            nd.body = body;
                            nd.local = local;
                            nd.source = Some(td.source.unwrap_or(s.node));
                            let gq = format!("{}!{}", name, self.g.name(s.node));
                            let node = self.g.add(
                                NK::ThmDef(Box::new(nd)),
                                &gq,
                                ps.len() as i32,
                                &def_loc,
                            );
                            out.push((
                                qn,
                                Sym {
                                    local,
                                    ..Sym::new(
                                        Kind::Theorem,
                                        ps.len(),
                                        def_loc.clone(),
                                        format!("{}#{}", s.origin, def_loc),
                                        node,
                                    )
                                },
                            ));
                        }
                        _ => {}
                    }
                }
                let inode = self.g.add(
                    NK::Instance {
                        module: tm,
                        substs,
                        params: params.to_vec(),
                    },
                    name,
                    0,
                    &def_loc,
                );
                if local {
                    self.g.x.inst_local.insert(inode);
                }
                if top {
                    for (_, s) in &out {
                        self.ctx_add_node(sc, s.node);
                    }
                }
                Some((inode, out))
            }
            None => {
                for (n, s) in &ordered {
                    if decl_names.contains(n) || s.local {
                        continue;
                    }
                    match self.g.kind(s.node).clone() {
                        NK::OpDef(od) if od.kind == LDK::UserDefined => {
                            let orig_pf = od.module.map(|m| self.mod_param_free(m)).unwrap_or(true);
                            let node = if !param_free && !orig_pf {
                                let body = od.body.map(|b| {
                                    self.add_subst_in(
                                        sc.mod_id,
                                        NK::SubstIn {
                                            substs: substs.clone(),
                                            body: b,
                                            module: tm,
                                            ap: false,
                                        },
                                        &iloc,
                                    )
                                });
                                let mut nd =
                                    OpDefData::new(LDK::UserDefined, od.params.clone(), body);
                                nd.labels = od.labels.clone();
                                nd.local = local;
                                nd.source = Some(od.source.unwrap_or(s.node));
                                nd.module = Some(sc.mod_id);
                                let nm = self.g.name(s.node);
                                self.g.add(
                                    NK::OpDef(Box::new(nd)),
                                    &nm,
                                    od.params.len() as i32,
                                    &iloc,
                                )
                            } else if local {
                                let mut nd = (*od).clone();
                                nd.local = true;
                                nd.source = Some(od.source.unwrap_or(s.node));
                                let nm = self.g.name(s.node);
                                self.g.add(
                                    NK::OpDef(Box::new(nd)),
                                    &nm,
                                    od.params.len() as i32,
                                    &iloc,
                                )
                            } else {
                                s.node
                            };
                            self.set_recursion_fields(sc, node);
                            let mut s2 = s.clone();
                            s2.node = node;
                            out.push((n.clone(), s2));
                        }
                        NK::ThmDef(td) => {
                            let orig_pf = td.module.map(|m| self.mod_param_free(m)).unwrap_or(true);
                            let node = if !param_free && !orig_pf {
                                let body = td.body.map(|b| {
                                    self.add_subst_in(
                                        sc.mod_id,
                                        NK::SubstIn {
                                            substs: substs.clone(),
                                            body: b,
                                            module: tm,
                                            ap: true,
                                        },
                                        &iloc,
                                    )
                                });
                                let mut nd = (*td).clone();
                                nd.body = body;
                                nd.local = local;
                                let nm = self.g.name(s.node);
                                self.g.add(NK::ThmDef(Box::new(nd)), &nm, 0, &iloc)
                            } else {
                                s.node
                            };
                            let mut s2 = s.clone();
                            s2.node = node;
                            if top {
                                out.push((n.clone(), s2));
                            } else {
                                out.push((n.clone(), s2));
                            }
                        }
                        NK::OpDef(od) if od.kind == LDK::ModuleInstance => {
                            // Not imported (generateInstance skips them),
                            // but their compound names are.
                        }
                        _ => {}
                    }
                }
                let inode = self.g.add(
                    NK::Instance {
                        module: tm,
                        substs,
                        params: vec![],
                    },
                    "",
                    0,
                    &iloc,
                );
                if local {
                    self.g.x.inst_local.insert(inode);
                }
                if top {
                    self.g.mods[sc.mod_id].top_level.push(inode);
                }
                Some((inode, out))
            }
        }
    }

    /// Add a `SubstInNode` / `APSubstInNode` made in module `from`.
    pub(crate) fn add_subst_in(&mut self, from: ModId, kind: NK, loc: &str) -> Id {
        let id = self.g.add(kind, "", 0, loc);
        self.g.x.subst_from.insert(id, from);
        id
    }

    fn mod_param_free(&self, m: ModId) -> bool {
        self.g.mods[m].constant_decls.is_empty() && self.g.mods[m].variable_decls.is_empty()
    }

    // ------------------------------------------------------------ proofs

    /// `processTheorem`. Returns the named theorem's export.
    fn theorem(&mut self, sc: &mut Scope, t: &Theorem) -> Option<(String, Sym)> {
        let base = sc.locals.len();
        let loc = sc.loc(t.span);
        let named = t.name.is_some();
        let saved_ls = self.st.ls_labels.len();
        let tadn = if let Some(n) = &t.name {
            self.push_ls();
            let d = ThmDefData {
                params: vec![],
                body: None,
                max_levels: vec![],
                weights: vec![],
                min_max_level: None,
                op_level_cond: None,
                is_leibniz: false,
                is_leibniz_arg: None,
                labels: None,
                is_theorem: true,
                suffices: false,
                local: false,
                source: None,
                module: Some(sc.mod_id),
            };
            Some(self.g.add(NK::ThmDef(Box::new(d)), n, 0, &loc))
        } else {
            None
        };
        let (body, is_ap) = match &t.stmt {
            Statement::Expr(e) => (self.expr(sc, e), false),
            Statement::AssumeProve(ap) => {
                self.st.current_goal = tadn;
                let b = self.assume_prove(sc, ap);
                self.st.current_goal = None;
                (b, true)
            }
        };
        let mut named_sym = None;
        if let (Some(n), Some(td)) = (&t.name, tadn) {
            let labels = self.pop_ls();
            if let NK::ThmDef(d) = &mut self.g.nodes[td].kind {
                d.body = Some(body);
                d.labels = labels.map(Rc::new);
            }
            let sym = Sym::new(
                Kind::Theorem,
                0,
                loc.clone(),
                format!("{}@{}", sc.module, loc),
                td,
            );
            // The theorem's name is outside the scope of the ASSUME's
            // declarations.
            let ap_locals: Vec<(String, Sym)> = sc.locals.drain(base..).collect();
            if self.add_definition(sc, n, sym.clone(), t.span) {
                named_sym = Some((n.clone(), sym));
            }
            sc.locals.extend(ap_locals);
        }
        self.st.ls_labels.truncate(saved_ls);
        self.st.ls_params.truncate(saved_ls);
        let _ = named;
        let proof = t.proof.as_ref().map(|p| self.proof(sc, p));
        if is_ap {
            if let NK::AssumeProve(a) = &mut self.g.nodes[body].kind {
                a.in_proof = false;
            }
        }
        sc.locals.truncate(base);
        let tn = self.g.add(
            NK::Theorem {
                def: tadn,
                body,
                proof,
            },
            "",
            0,
            &loc,
        );
        self.g.mods[sc.mod_id].top_level.push(tn);
        self.g.mods[sc.mod_id].theorems.push(tn);
        named_sym
    }

    /// `generateAssumeProve`. Declarations stay in scope (the caller
    /// truncates `sc.locals`).
    pub(crate) fn assume_prove(&mut self, sc: &mut Scope, ap: &AssumeProve) -> Id {
        match &ap.label {
            Some(l) => {
                let loc = sc.loc(ap.span);
                self.label_at(sc, ap.span, &loc, l, crate::gen_expr::LabelBody::AP(ap))
            }
            None => self.assume_prove_inner(sc, ap),
        }
    }

    pub(crate) fn assume_prove_inner(&mut self, sc: &mut Scope, ap: &AssumeProve) -> Id {
        let cg = if self.st.ap_depth == 0 {
            self.st.current_goal
        } else {
            None
        };
        // generateAssumeProve creates the AssumeProveNode first.
        let ap_uid = self.g.take_uid();
        self.st.ap_depth += 1;
        let depth = self.st.ap_depth;
        let n = ap.assumptions.len();
        let mut in_scope = vec![false; n + 1];
        if depth < self.st.in_scope_of_ap_decl.len() {
            self.st.in_scope_of_ap_decl[depth] = false;
        }
        let base = sc.locals.len();
        if depth == 1 {
            self.st.current_goal_clause = 0;
        }
        let mut assumes = vec![];
        for (i, a) in ap.assumptions.iter().enumerate() {
            in_scope[i + 1] = in_scope[i];
            let node = match a {
                Assumption::AssumeProve(inner) => self.assume_prove(sc, inner),
                Assumption::New(ns) => {
                    let set = ns.set.as_ref().map(|s| self.expr(sc, s));
                    let (kind, level) = match ns.kind {
                        NewKind::Constant => (DeclKind::NewConstant, CONSTANT_LEVEL),
                        NewKind::Variable => (DeclKind::NewVariable, VARIABLE_LEVEL),
                        NewKind::State => (DeclKind::NewState, VARIABLE_LEVEL),
                        NewKind::Action => (DeclKind::NewAction, ACTION_LEVEL),
                        NewKind::Temporal => (DeclKind::NewTemporal, TEMPORAL_LEVEL),
                    };
                    let dloc = sc.loc(ns.decl.span);
                    let decl = self.g.add_decl(
                        kind,
                        level,
                        crate::parser::sany_canonical(&ns.decl.name),
                        ns.decl.arity as i32,
                        &dloc,
                    );
                    let s = Sym::new(
                        Kind::New,
                        ns.decl.arity,
                        dloc.clone(),
                        format!("new@{}@{}", decl, dloc),
                        decl,
                    );
                    self.add_symbol(sc, &ns.decl.name, s);
                    in_scope[i + 1] = true;
                    if depth < self.st.in_scope_of_ap_decl.len() {
                        self.st.in_scope_of_ap_decl[depth] = true;
                    }
                    let nloc = sc.loc(ns.span);
                    self.g.add(NK::NewSymb { decl, set }, "", 0, &nloc)
                }
                Assumption::Expr(e) => self.expr_or_lap(sc, e, true),
            };
            assumes.push(node);
            if depth == 1 {
                self.st.current_goal_clause += 1;
            }
        }
        let prove = self.expr(sc, &ap.prove);
        if depth != 1 {
            sc.locals.truncate(base);
        }
        self.st.ap_depth -= 1;
        // The node starts at ASSUME (a labeled ASSUME/PROVE's span starts at
        // its label).
        let mut apspan = ap.span;
        {
            let toks = self.scope_tokens(sc);
            let i = toks.partition_point(|t| (t.line, t.col) < (ap.span.line, ap.span.col));
            if let Some(t) = toks[i..].iter().find(|t| {
                matches!(
                    t.tok,
                    crate::lexer::Tok::Kw("ASSUME") | crate::lexer::Tok::Kw("[]ASSUME")
                )
            }) {
                apspan = Self::tok_span(t).join(ap.span);
            }
        }
        let loc = sc.loc(apspan);
        self.g.add_with_uid(
            NK::AssumeProve(Box::new(APData {
                assumes,
                prove,
                in_scope_of_decl: in_scope,
                goal: cg,
                suffices: false,
                in_proof: true,
                boxed: ap.boxed,
            })),
            "",
            0,
            &loc,
            ap_uid,
        )
    }

    /// If `e` is an infix expression (SANY's `N_InfixExpr`), its operator
    /// node and operands.
    fn infix_parts<'e>(&mut self, sc: &Scope, e: &'e Expr) -> Option<(Id, &'e Expr, &'e Expr)> {
        let (op, l, r): (Option<Id>, &Expr, &Expr) = match &e.kind {
            ExprKind::Op { name, args } if args.len() == 2 => {
                (sc.lookup(name).map(|s| s.node), &args[0], &args[1])
            }
            ExprKind::And(v) if v.len() == 2 => (Some(self.g.builtin("\\land")), &v[0], &v[1]),
            ExprKind::Or(v) if v.len() == 2 => (Some(self.g.builtin("\\lor")), &v[0], &v[1]),
            ExprKind::Implies(a, b) => (Some(self.g.builtin("=>")), a, b),
            ExprKind::Equiv(a, b) => (Some(self.g.builtin("\\equiv")), a, b),
            ExprKind::LeadsTo(a, b) => (Some(self.g.builtin("~>")), a, b),
            ExprKind::Cdot(a, b) => (Some(self.g.builtin("\\cdot")), a, b),
            ExprKind::WhilePlus(a, b) => (Some(self.g.builtin("-+->")), a, b),
            _ => return None,
        };
        let ls = self.paren_span(sc, l.span);
        if (ls.line, ls.col) != (e.span.line, e.span.col) {
            return None;
        }
        Some((op?, l, r))
    }

    /// From the step's keyword (after the step name and one space) to `end`.
    fn step_kw_span(&mut self, sc: &Scope, s: &ProofStep, end: Span) -> Span {
        // The step's body starts at the token after the step number.
        let toks = self.scope_tokens(sc);
        let i = toks.partition_point(|t| (t.line, t.col) < (s.span.line, s.span.col));
        if let Some(t) = toks.get(i + 1) {
            if (t.line, t.col) <= (end.end_line, end.end_col) {
                return Span {
                    line: t.line,
                    col: t.col,
                    end_line: end.end_line,
                    end_col: end.end_col,
                };
            }
        }
        let col = s.span.col + s.name.chars().count() as u32 + 1;
        Span {
            line: s.span.line,
            col,
            end_line: end.end_line,
            end_col: end.end_col,
        }
    }

    /// The step-number token of a step.
    fn step_token(&mut self, sc: &Scope, s: &ProofStep) -> Option<crate::lexer::Token> {
        let toks = self.scope_tokens(sc);
        let i = toks.partition_point(|t| (t.line, t.col) < (s.span.line, s.span.col));
        toks.get(i).cloned()
    }

    /// `generateProof`.
    pub(crate) fn proof(&mut self, sc: &mut Scope, p: &Proof) -> Id {
        let ploc = sc.loc(p.span);
        let steps = match &p.kind {
            ProofKind::Obvious | ProofKind::Omitted => {
                let n = self.g.add(NK::LeafProof { facts: vec![] }, "", 0, &ploc);
                let info = UohInfo {
                    omitted: matches!(p.kind, ProofKind::Omitted),
                    ..Default::default()
                };
                self.g.x.uoh.insert(n, info);
                return n;
            }
            ProofKind::By(u) => {
                let n = self.use_or_hide(sc, u);
                let facts = match self.g.kind(n) {
                    NK::UseOrHide { facts } => facts.clone(),
                    _ => vec![],
                };
                let mut info = self.g.x.uoh.get(&n).cloned().unwrap_or_default();
                info.hide = false;
                let lp = self.g.add(NK::LeafProof { facts }, "", 0, &ploc);
                self.g.x.uoh.insert(lp, info);
                return lp;
            }
            ProofKind::Steps { steps, .. } => steps,
        };
        let base = sc.locals.len();
        let mut out = vec![];
        let mut insts = vec![];
        // `prevIsInfix` / `prevRHS` of generateProof (`@`-steps).
        let mut prev_rhs: Option<Id> = None;
        for s in steps {
            let this_prev = prev_rhs.take();
            // Step number.
            let tok = self.step_token(sc, s);
            let mut step_num: Option<String> = None;
            if let Some(t) = &tok {
                if let crate::lexer::Tok::Step(k, img) = &t.tok {
                    if !matches!(
                        k,
                        crate::lexer::StepTok::Unnumbered | crate::lexer::StepTok::Bare
                    ) {
                        let b = img.as_bytes();
                        if b.len() > 1 && (b[1] == b'*' || b[1] == b'+') {
                            let l = sc.loc(Self::tok_span(t));
                            self.err(
                                code::PROOF_STEP_WITH_IMPLICIT_LEVEL_CANNOT_HAVE_NAME,
                                &l,
                                "<*> and <+> cannot be used for a named step.",
                            );
                        }
                        let n = s.name.trim_end_matches('.').to_string();
                        step_num = Some(n);
                    }
                }
            }
            let step_loc = sc.loc(s.span);
            let step_tok_loc = tok
                .as_ref()
                .map(|t| sc.loc(Self::tok_span(t)))
                .unwrap_or_else(|| step_loc.clone());
            if step_num.is_some() {
                self.push_ls();
            }
            let tadn = step_num.as_ref().map(|n| {
                let d = ThmDefData {
                    params: vec![],
                    body: None,
                    max_levels: vec![],
                    weights: vec![],
                    min_max_level: None,
                    op_level_cond: None,
                    is_leibniz: false,
                    is_leibniz_arg: None,
                    labels: None,
                    is_theorem: true,
                    suffices: false,
                    local: false,
                    source: None,
                    module: Some(sc.mod_id),
                };
                self.g.add(NK::ThmDef(Box::new(d)), n, 0, &step_tok_loc)
            });
            let mut pf_num_node: Option<Id> = None;
            match &s.kind {
                StepKind::Define(defs) => {
                    let mut ds = vec![];
                    for d in defs {
                        let mut lo = (vec![], vec![]);
                        self.definition_in(sc, d, false, Some(&mut lo));
                        if let Some(last) = lo.0.last() {
                            ds.push(*last);
                        }
                        insts.extend(lo.1);
                    }
                    let dl = {
                        let sp = self.step_kw_span(sc, s, s.span);
                        sc.loc(sp)
                    };
                    let n = self.g.add(NK::DefStep { defs: ds }, "", 0, &dl);
                    pf_num_node = Some(n);
                    out.push(n);
                }
                StepKind::UseOrHide(u) => {
                    let n = self.use_or_hide(sc, u);
                    // The node of a USE/HIDE step is the whole step.
                    self.g.nodes[n].loc = Rc::from(step_loc.as_str());
                    pf_num_node = Some(n);
                    out.push(n);
                }
                StepKind::Instance(i) => {
                    if let Some((inode, defs)) = self.instance(sc, i, None, false) {
                        for (n, s2) in defs {
                            if sc.lookup(&n).is_none() {
                                sc.locals.push((n, s2));
                            }
                        }
                        pf_num_node = Some(inode);
                        out.push(inode);
                    }
                }
                _ => {
                    let mut is_ap = false;
                    let mut suffices = false;
                    let mut pick_names: Vec<(String, Sym)> = vec![];
                    // The locals an ASSUME/PROVE step declares.
                    let mut ap_range: (usize, usize) = (0, 0);
                    let body = match &s.kind {
                        StepKind::Assert {
                            suffices: suf,
                            stmt,
                        } => {
                            suffices = *suf;
                            match stmt {
                                Statement::AssumeProve(ap) => {
                                    is_ap = true;
                                    self.st.current_goal = tadn;
                                    let b0 = sc.locals.len();
                                    let b = self.assume_prove(sc, ap);
                                    ap_range = (b0, sc.locals.len());
                                    if let NK::AssumeProve(a) = &mut self.g.nodes[b].kind {
                                        a.suffices = suffices;
                                    }
                                    self.st.current_goal = None;
                                    b
                                }
                                Statement::Expr(e) if !suffices => {
                                    let infix = self.infix_parts(sc, e);
                                    let x = match (&infix, this_prev) {
                                        (Some((op, lhs, rhs)), Some(prev))
                                            if matches!(lhs.kind, ExprKind::At) =>
                                        {
                                            // An @-step: @ stands for the
                                            // right side of the previous step.
                                            let r = self.expr(sc, rhs);
                                            let ll = sc.loc(lhs.span);
                                            let nop = self.appl("$Nop", vec![Some(prev)], &ll);
                                            let el = sc.loc(e.span);
                                            self.appl_sym(*op, vec![Some(nop), Some(r)], &el)
                                        }
                                        _ => self.expr(sc, e),
                                    };
                                    if infix.is_some() {
                                        if let Some(a) = self.g.opappl(x) {
                                            if a.operands.len() > 1 {
                                                prev_rhs = a.operands[1];
                                            }
                                        }
                                    }
                                    x
                                }
                                Statement::Expr(e) => {
                                    let x = self.expr(sc, e);
                                    if suffices {
                                        let l = {
                                            let sp = self.step_kw_span(sc, s, e.span);
                                            sc.loc(sp)
                                        };
                                        self.appl("$Suffices", vec![Some(x)], &l)
                                    } else {
                                        x
                                    }
                                }
                            }
                        }
                        StepKind::Have(e) | StepKind::Case(e) => {
                            let x = self.expr(sc, e);
                            let l = {
                                let sp = self.step_kw_span(sc, s, e.span);
                                sc.loc(sp)
                            };
                            let op = if matches!(s.kind, StepKind::Have(_)) {
                                "$Have"
                            } else {
                                "$Pfcase"
                            };
                            self.appl(op, vec![Some(x)], &l)
                        }
                        StepKind::Take(bs) => {
                            let l = {
                                let sp = self.step_kw_span(sc, s, s.span);
                                sc.loc(sp)
                            };
                            let (ranges, bvars, tuples, _) = self.quant_bounds(sc, bs, s.span);
                            if bs.iter().all(|b| b.set.is_some()) {
                                self.appl_full("$Take", vec![], ranges, vec![], bvars, tuples, &l)
                            } else {
                                let flat: Vec<Id> = bvars.into_iter().flatten().collect();
                                self.appl_full("$Take", vec![], vec![], flat, vec![], vec![], &l)
                            }
                        }
                        StepKind::Pick(bs, e) => {
                            let b0 = sc.locals.len();
                            let (ranges, bvars, tuples, flat) = self.quant_bounds(sc, bs, s.span);
                            self.push_formal_params(flat.clone());
                            let x = self.expr(sc, e);
                            self.pop_formal_params();
                            pick_names = sc.locals.drain(b0..).collect();
                            let l = {
                                let sp = self.step_kw_span(sc, s, e.span);
                                sc.loc(sp)
                            };
                            if bs.iter().all(|b| b.set.is_some()) {
                                self.appl_full(
                                    "$Pick",
                                    vec![Some(x)],
                                    ranges,
                                    vec![],
                                    bvars,
                                    tuples,
                                    &l,
                                )
                            } else {
                                self.appl_full(
                                    "$Pick",
                                    vec![Some(x)],
                                    vec![],
                                    flat,
                                    vec![],
                                    vec![],
                                    &l,
                                )
                            }
                        }
                        StepKind::Witness(es) => {
                            let xs: Vec<Option<Id>> =
                                es.iter().map(|e| Some(self.expr(sc, e))).collect();
                            let sp = self.step_kw_span(
                                sc,
                                s,
                                es.last().map(|e| e.span).unwrap_or(s.span),
                            );
                            let l = sc.loc(sp);
                            self.appl("$Witness", xs, &l)
                        }
                        StepKind::Qed => {
                            // The QED keyword.
                            let l = {
                                let sp = self.step_kw_span(sc, s, s.span);
                                let qed = Span {
                                    end_line: sp.line,
                                    end_col: sp.col + 3,
                                    ..sp
                                };
                                sc.loc(qed)
                            };
                            self.appl("$Qed", vec![], &l)
                        }
                        _ => unreachable!(),
                    };
                    if let (Some(n), Some(td)) = (&step_num, tadn) {
                        let labels = self.pop_ls();
                        if let NK::ThmDef(d) = &mut self.g.nodes[td].kind {
                            d.body = Some(body);
                            d.labels = labels.map(Rc::new);
                            d.suffices = suffices;
                        }
                        let sym = Sym::new(
                            Kind::Step,
                            0,
                            step_tok_loc.clone(),
                            format!("step@{}", td),
                            td,
                        );
                        // Steps shadow earlier steps of the same name.
                        sc.locals.push((n.clone(), sym));
                    }
                    // Declarations of an ASSUME/PROVE are visible in its own
                    // proof (non-SUFFICES) or in the rest of the proof
                    // (SUFFICES); PICK names in the rest of the proof.
                    let proof = if let Some(pf) = &s.proof {
                        if is_ap && suffices {
                            // Not visible in its own proof.
                            let names: Vec<(String, Sym)> =
                                sc.locals.drain(ap_range.0..ap_range.1).collect();
                            let r = self.proof(sc, pf);
                            sc.locals.extend(names);
                            Some(r)
                        } else {
                            Some(self.proof(sc, pf))
                        }
                    } else {
                        None
                    };
                    if is_ap && !suffices {
                        sc.locals.drain(ap_range.0..ap_range.1);
                    }
                    if is_ap {
                        if let NK::AssumeProve(a) = &mut self.g.nodes[body].kind {
                            a.in_proof = false;
                        }
                    }
                    sc.locals.extend(pick_names);
                    let th = self.g.add(
                        NK::Theorem {
                            def: tadn,
                            body,
                            proof,
                        },
                        "",
                        0,
                        &step_loc,
                    );
                    if suffices {
                        self.g.x.suffices.insert(th);
                    }
                    out.push(th);
                    continue;
                }
            }
            if step_num.is_some() {
                let labels = self.pop_ls();
                let _ = labels;
            }
            if let (Some(n), Some(pn)) = (&step_num, pf_num_node) {
                let mut od = OpDefData::new(LDK::NumberedProofStep, vec![], None);
                od.step_node = Some(pn);
                let node = self.g.add(NK::OpDef(Box::new(od)), n, 0, &step_loc);
                let sym = Sym::new(
                    Kind::Step,
                    0,
                    step_loc.clone(),
                    format!("step@{}", node),
                    node,
                );
                sc.locals.push((n.clone(), sym));
            }
            if let Some(pf) = &s.proof {
                self.proof(sc, pf);
            }
        }
        sc.locals.truncate(base);
        let n = self
            .g
            .add(NK::NonLeafProof { steps: out, insts }, "", 0, &ploc);
        if let ProofKind::Steps { level, .. } = &p.kind {
            self.g.x.proof_level.insert(n, *level);
        }
        n
    }

    /// `generateUseOrHide`.
    pub(crate) fn use_or_hide(&mut self, sc: &mut Scope, u: &UseOrHide) -> Id {
        let mut facts = vec![];
        for f in &u.facts {
            match f {
                Fact::Module(m) => {
                    if let Some(mid) = self.module_ref(sc, m) {
                        let n = self.g.add_no_uid(NK::ModuleRef(mid), m, 0, "");
                        facts.push(n);
                    } else {
                        facts.push(self.g.null);
                    }
                }
                Fact::Expr(e) => {
                    let n = match &e.kind {
                        ExprKind::OpApp { .. } => self.selector_expr(sc, e, 0, true, false),
                        _ => self.expr(sc, e),
                    };
                    if u.kind == UseKind::Hide {
                        // UseOrHideNode.factCheck
                        let ok = match self.g.kind(n) {
                            NK::OpAppl(a) => {
                                a.operands.is_empty() && matches!(self.g.kind(a.op), NK::ThmDef(_))
                            }
                            NK::ModuleRef(_) | NK::Null => true,
                            NK::OpDef(d) => d.kind == LDK::NumberedProofStep,
                            NK::AssumeProve(_) | NK::NewSymb { .. } => true,
                            _ => false,
                        };
                        if !ok {
                            let loc = sc.loc(e.span);
                            self.err(
                                code::USE_OR_HIDE_FACT_NOT_VALID,
                                &loc,
                                "The only expression allowed as a fact in a HIDE is \nthe name of a theorem, assumption, or step.",
                            );
                        }
                    }
                    facts.push(n);
                }
            }
        }
        let mut defs = vec![];
        for f in &u.defs {
            match f {
                Fact::Expr(e) => {
                    let n = match &e.kind {
                        ExprKind::OpApp { .. } => self.selector_expr(sc, e, -1, false, true),
                        _ => self.expr(sc, e),
                    };
                    let ok = match self.g.kind(n) {
                        NK::OpDef(_) => true,
                        NK::ThmDef(_) => !self.g.name(n).starts_with('<'),
                        _ => false,
                    };
                    if ok {
                        defs.push(n);
                    }
                }
                Fact::Module(m) => {
                    if let Some(mid) = self.module_ref(sc, m) {
                        defs.push(self.g.add_no_uid(NK::ModuleRef(mid), m, 0, ""));
                    }
                }
            }
        }
        let loc = sc.loc(u.span);
        let n = self.g.add(NK::UseOrHide { facts }, "", 0, &loc);
        self.g.x.uoh.insert(
            n,
            UohInfo {
                defs,
                only: u.only,
                hide: u.kind == UseKind::Hide,
                omitted: false,
            },
        );
        n
    }

    /// `symbolTable.resolveModule(name)`, or the current module.
    fn module_ref(&self, sc: &Scope, m: &str) -> Option<ModId> {
        if m == sc.module {
            return Some(sc.mod_id);
        }
        self.infos.get(m).map(|i| i.mod_id)
    }
}

/// The result of [`run`]: generation messages and level-checking
/// messages, each with the file module it was reported in.
pub(crate) struct GenOutput {
    pub msgs: Vec<(ErrorDetails, String)>,
    pub level: Vec<(ErrorDetails, String)>,
    pub const_plan: Vec<ConstPlanEntry>,
}

/// An item of TLC's `SpecProcessor.processConstantDefns`, in its order:
/// for each module of `ExternalModuleTable.getModuleNodes()` (SANY's
/// semantic order) that `processConstantDefns()` (not an instantiated
/// module with parameters), its constants (`getConstantDecls()`: a
/// substitution `c <- d` evaluates `d`), then its zero-arity user-defined
/// operators (`getOpDefs()`, the context's insertion order) whose module of
/// origin `processConstantDefns()`, then the same for its inner modules.
/// TLC evaluates the constant-level ones (TLC's own level bound) unless a
/// value is already known.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstPlanEntry {
    /// The module whose context lists the symbol.
    pub module: String,
    /// The symbol's name in that context (`I!Op` for named instances).
    pub name: String,
    /// A declared constant (else an operator definition).
    pub constant: bool,
    /// Identity of the semantic node (EXTENDS shares nodes, instances copy
    /// them).
    pub node: usize,
}

impl Analyzer<'_> {
    fn processes_constant_defns(&self, m: ModId) -> bool {
        !self.g.mods[m].instantiated || self.mod_param_free(m)
    }

    /// The items of `SpecProcessor.processConstantDefns` (see
    /// [`ConstPlanEntry`]).
    pub(crate) fn const_plan(&self) -> Vec<ConstPlanEntry> {
        let mut out = vec![];
        for name in crate::semantic_order(self.ms) {
            let Some(info) = self.infos.get(&name) else {
                continue;
            };
            let m = info.mod_id;
            if m < self.g.mods.len() && self.processes_constant_defns(m) {
                self.const_plan_module(m, &mut out);
            }
        }
        out
    }

    fn const_plan_module(&self, m: ModId, out: &mut Vec<ConstPlanEntry>) {
        let md = &self.g.mods[m];
        for &c in &md.java_consts {
            out.push(ConstPlanEntry {
                module: md.name.clone(),
                name: self.g.nodes[c].name.to_string(),
                constant: true,
                node: c,
            });
        }
        for &d in &md.op_defs {
            let n = &self.g.nodes[d];
            let NK::OpDef(od) = &n.kind else {
                continue;
            };
            if od.kind != LDK::UserDefined || n.arity != 0 {
                continue;
            }
            if let Some(om) = od.module {
                if om < self.g.mods.len() && !self.processes_constant_defns(om) {
                    continue;
                }
            }
            out.push(ConstPlanEntry {
                module: md.name.clone(),
                name: n.name.to_string(),
                constant: false,
                node: d,
            });
        }
        for &i in &md.inner {
            self.const_plan_module(i, out);
        }
    }
}

impl<'a> Analyzer<'a> {
    /// Generate the semantic graphs of all file modules in SANY's order
    /// (`SpecObj.semanticAnalysisVector`), ending with the root module.
    pub(crate) fn generate_all(&mut self) {
        let ms = self.ms;
        for name in crate::semantic_order(ms) {
            if name == ms.root {
                continue;
            }
            if let Some(m) = ms.get_parsed(&name) {
                let m = m.clone();
                self.module(&m, None, &name);
            }
        }
        if let Some(root) = ms.get_parsed(&ms.root) {
            let root = root.clone();
            self.module(&root, None, &ms.root.clone());
        }
    }
}

/// Run SANY's semantic generation and level checking on the root module.
pub(crate) fn run(ms: &ModuleSet) -> GenOutput {
    let mut a = Analyzer::new(ms);
    a.generate_all();
    let msgs = a
        .errors
        .messages()
        .iter()
        .cloned()
        .enumerate()
        .map(|(i, m)| {
            let md = a
                .msg_module
                .get(i)
                .cloned()
                .unwrap_or_else(|| ms.root.clone());
            (m, md)
        })
        .collect();
    GenOutput {
        msgs,
        level: std::mem::take(&mut a.level_msgs),
        const_plan: a.const_plan(),
    }
}

/// [`run`] on a thread with a large stack (deeply nested expressions);
/// `None` if it panicked.
pub(crate) fn run_isolated(ms: &ModuleSet) -> Option<GenOutput> {
    struct P(*const ModuleSet);
    // SAFETY: the calling thread blocks until the worker finishes, so the
    // module set (which contains `Rc`s) is never accessed concurrently.
    unsafe impl Send for P {}
    struct R(Option<GenOutput>);
    unsafe impl Send for R {}
    let p = P(ms as *const ModuleSet);
    let h = std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || {
            let p = p;
            let ms = unsafe { &*p.0 };
            R(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(ms))).ok())
        })
        .ok()?;
    h.join().ok().and_then(|r| r.0)
}

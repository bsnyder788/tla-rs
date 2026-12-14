//! Name resolution and lowering of the SANY-level AST into TLC's IR.
//!
//! Handles EXTENDS (namespace merging), INSTANCE (with explicit/implicit
//! substitution and parameters), LET, operator parameters, builtin overrides
//! for standard modules, and configuration overrides (`c <- d`, `c = v`).

use crate::builtins::{override_for, Bi};
use crate::ir::*;
use crate::value::{intern, EvalError, Value};
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;
use tla_front::ast::{self, DefKind, ExprKind, Span, Unit};
use tla_front::ModuleSet;

/// The message of a compile error for a decimal literal (TLC reports it as
/// `EC.TLC_CANT_HANDLE_REAL_NUMBERS` with the literal as parameter).
pub const REAL_NUMBERS_PREFIX: &str = "TLC does not support real numbers: ";

/// The TLC error (code, parameters) of a compile error message reported
/// as `EC.GENERAL`, except for decimal literals
/// (`SpecProcessor.processConstants`: `Assert.fail(TLC_CANT_HANDLE_REAL_NUMBERS,
/// decimalNode.toString())`).
#[cold]
pub fn general_error(m: String) -> (i32, Vec<String>) {
    match m.strip_prefix(REAL_NUMBERS_PREFIX) {
        Some(num) => (
            crate::ec::TLC_CANT_HANDLE_REAL_NUMBERS,
            vec![num.to_string()],
        ),
        None => (crate::ec::GENERAL, vec![m]),
    }
}

#[derive(Debug, Clone)]
pub struct CompileError {
    pub msg: String,
    pub module: String,
    pub span: Span,
}

type CResult<T> = Result<T, CompileError>;
/// Name -> (entry, is_local).
type Namespace = HashMap<String, (Entry, bool)>;

#[derive(Debug)]
pub struct OpInfo {
    pub name: String,
    /// Total number of argument slots (instance params + own params).
    pub nargs: usize,
    pub own_params: usize,
    /// Names of the operator's own parameters (`OpDefNode.getParams()`).
    pub params: Vec<String>,
    /// The parameters' syntax images (`getHumanReadableImage`: `a`,
    /// `F(_,_)`, `_++_`), for `OpDefNode.getSignature`.
    pub param_images: Vec<String>,
    pub body: Option<IrRef>,
    /// For function definitions `f[x \in S] == e`.
    pub fcn: Option<(Vec<BoundIr>, IrRef)>,
    pub module: u32,
    pub span: Span,
    pub primed: bool,
    /// Zero-arity and constant-level: TLC evaluates it once
    /// (SpecProcessor.processConstantDefns); the value is memoized here.
    pub constant: bool,
    /// The definition lies on a cycle of definitions referring to each
    /// other (a RECURSIVE operator, a recursive function definition):
    /// evaluating it checks the remaining stack (`crate::stack`).
    pub recursive: bool,
    /// `constant || recursive` (one test on the evaluator's hot path).
    pub special: bool,
    pub cached: std::sync::OnceLock<Value>,
    /// `cached` was set by `SpecProcessor.processConstantDefns` (TLC's
    /// `defns` then map the name to the value: e.g. a POSTCONDITION naming
    /// it "cannot be a constant").
    pub startup_value: std::sync::atomic::AtomicBool,
    /// Defined in an INSTANCE with substitutions: (action name `M!Op`,
    /// location of the INSTANCE, its module). Java's getActions does not
    /// split through such a SubstInNode.
    pub inst_action: Option<(String, Span, u32)>,
    /// With the debugger, for a definition of an INSTANCE with
    /// substitutions (and without parameters): the substitutions
    /// (`SubstInNode.getSubsts()`), compiled in the instantiating module.
    pub inst_subst: Option<Arc<Vec<(String, IrRef)>>>,
    /// The definition a configuration substitution `c <- d` (or
    /// `[M] c <- d`) refers to by `c`: an alias of `d` (see [`SubstAlias`]).
    pub subst_of: Option<Arc<SubstAlias>>,
}

/// A reference `c` to a configuration substitution `c <- d` (zero-arity `d`)
/// compiles to a call of an alias of `d`. TLC sets `c`'s tool object to `d`'s
/// `OpDefNode`, so `Tool.evalAppl` evaluates `d`'s *body* at every reference
/// to `c` (`SpecProcessor.processConstantDefns` caches the value of `d`
/// itself only, unless `-Dtlc2.tool.impl.SpecProcessor.aggressiveConstantCaching`):
/// side effects (`Print`, `TLCSet`, `RandomElement`, ...) recur, coverage
/// counts `d`'s body under the reference and the debugger shows its frames.
///
/// The alias evaluates `d`'s body each time (it is not `constant`), except
/// for a constant-level `d` whose body is pure ([`subst_pure`]) without
/// coverage and debugger: then re-evaluating is invisible as long as each
/// result is an equal, stateless value, so the alias caches its first
/// result if that is [`Value::is_stateless`] (no lazily represented set,
/// whose conversion would be shared) -- not deep-normalized (records keep
/// their field order, like the fresh value Java computes), only its sets
/// ([`Value::normalize_sets`]) -- and else (`no_cache`) evaluates the body
/// every time.
#[derive(Debug)]
pub struct SubstAlias {
    pub target: OpId,
    pub no_cache: std::sync::atomic::AtomicBool,
}

#[derive(Clone, Debug)]
enum Entry {
    Var(usize),
    Const(usize),
    Op(OpId),
    Bi(Bi),
    /// Value from the configuration overriding a definition.
    Lit(Value),
    /// Named instance definition `M(p) == INSTANCE ...` (index into inst_defs).
    InstDef(usize),
    /// Constant/variable of an instantiated module, substituted.
    Subst,
}

struct InstInfo {
    parent: usize,
    /// Total instance-parameter slots of this instance (parent's + own).
    total: usize,
    own_params: Vec<String>,
    subst: HashMap<String, ast::Expr>,
    /// For LET-level instances: length of the scope at the LET; operators of
    /// this instance are expanded inline at their use sites.
    let_scope: Option<usize>,
    /// Name prefix of definitions of a named instance (`M` for `M!Op`).
    label: Option<String>,
    /// Location of the INSTANCE (Java's SubstInNode location) and its module.
    def_span: Span,
    def_module: u32,
}

struct Ctx {
    module: Rc<ast::Module>,
    mod_idx: u32,
    /// name -> (entry, local)
    ns: HashMap<String, (Entry, bool)>,
    inst: Option<Rc<InstInfo>>,
    inst_key: usize,
}

impl Ctx {
    fn prefix(&self) -> usize {
        self.inst.as_ref().map(|i| i.total).unwrap_or(0)
    }
}

struct InstDefInfo {
    ctx: usize,
    params: Vec<String>,
    inst: ast::Instance,
    /// Instance ctx created on first use.
    created: Option<usize>,
    let_scope: Option<usize>,
    name: String,
    def_span: Span,
}

#[derive(Clone)]
enum SK {
    Val,
    Op,
    /// A LET definition of the given arity; for an operator with parameters
    /// whose body is a numeral or a string, that literal (see
    /// [`literal_body`]).
    LetDef(usize, Option<Value>),
    Hidden,
    /// LET-level `B == INSTANCE M`: occupies a (dummy) slot; used via `B!Op`.
    Inst(usize),
}

#[derive(Clone)]
struct ScopeEnt {
    name: String,
    kind: SK,
}

/// Configuration-derived inputs to compilation.
#[derive(Default, Clone)]
pub struct Overrides {
    /// Constant (or definition) name -> value.
    pub values: HashMap<String, Value>,
    /// `lhs <- rhs` substitutions in the root namespace.
    pub subst: HashMap<String, String>,
    /// `[Mod] lhs <- rhs` substitutions.
    pub mod_subst: HashMap<(String, String), String>,
    /// Values of constants declared in a given module (TLC's
    /// `ParameterizedSpecObj.processConstantsForModule`: `-dumpTrace` and
    /// `-loadTrace` set the file constants of their modules).
    pub mod_values: HashMap<(String, String), Value>,
    /// User overrides matched against the spec's modules (`overrides.rs`).
    pub user: Option<Arc<crate::overrides::Resolution>>,
}

impl std::fmt::Debug for Spec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Spec({})", self.root_module)
    }
}

pub struct Spec {
    pub module_names: Vec<String>,
    pub root_module: String,
    pub vars: Vec<crate::value::IStr>,
    pub consts: Vec<String>,
    pub ops: Vec<OpInfo>,
    /// Root-namespace operator ids by name (for cfg lookups).
    pub root_ops: HashMap<String, OpId>,
    pub root_values: HashMap<String, Value>,
    pub assumes: Vec<(IrRef, Option<String>)>,
    /// User overrides referenced by `Bi::UserOp`/`UserEval`/`UserCallable`.
    pub user_ops: Vec<crate::overrides::UserOp>,
    /// `SpecProcessor.processConstantDefns`: the plan and, per entry, the
    /// operator to evaluate at startup (see `Compiler::const_plan_ops`).
    pub const_plan: Vec<(tla_front::ConstPlanEntry, Option<OpId>)>,
}

impl Spec {
    pub fn var_index(&self, name: &str) -> Option<usize> {
        self.vars.iter().position(|v| v.as_str() == name)
    }
}

pub struct Compiler<'a> {
    ms: &'a ModuleSet,
    ov: Overrides,
    ctxs: Vec<Ctx>,
    ctx_cache: HashMap<(String, usize), usize>,
    inst_defs: Vec<InstDefInfo>,
    next_inst_key: usize,
    ops: Vec<OpInfo>,
    op_src: Vec<(Rc<ast::OpDef>, usize)>,
    work: Vec<OpId>,
    vars: Vec<crate::value::IStr>,
    consts: Vec<String>,
    module_names: Vec<String>,
    root_ctx: usize,
    inline_depth: usize,
    /// Nested module name -> (enclosing ctx inst_key -> enclosing namespace
    /// at the point where the nested module appears).
    nested_outer: HashMap<String, HashMap<usize, Namespace>>,
    /// Name of the operator whose body is being compiled (for cyclic
    /// redefinitions `Init <- ReDefInit` where ReDefInit refers to Init).
    current_op: Option<String>,
    /// Nesting depth of configuration-substitution right-hand sides being
    /// compiled.
    subst_depth: u32,
    /// The location of the EXCEPT clauses being compiled (SANY's location
    /// of `@`: the clause `![e] = v`).
    at_spans: Vec<Span>,
    /// Definitions overridden by the configuration (`NoPid = NoPid`), by
    /// AST node: Java sets the override on the OpDefNode itself, so it also
    /// applies to references from INSTANCE'd modules.
    overridden_defs: HashMap<*const ast::OpDef, crate::value::Value>,
    /// Modules loaded for -dumpTrace & co. that the root does not extend.
    injected: std::collections::HashSet<String>,
    /// Operators with an override that falls back to their definition.
    fallback_overrides: HashMap<OpId, Bi>,
    /// User overrides referenced so far (`Spec::user_ops`).
    user_ops: Vec<crate::overrides::UserOp>,
    /// Value-level user overrides by `Resolved` (one entry each).
    user_shared: HashMap<*const crate::overrides::Resolved, Bi>,
    /// Aliases of substituted definitions (`c <- d`), by `d` (see [`SubstAlias`]).
    subst_aliases: HashMap<OpId, OpId>,
}

fn err<T>(msg: impl Into<String>, module: &str, span: Span) -> CResult<T> {
    Err(CompileError {
        msg: msg.into(),
        module: module.to_string(),
        span,
    })
}

impl<'a> Compiler<'a> {
    pub fn new(ms: &'a ModuleSet, ov: Overrides) -> Self {
        Compiler {
            ms,
            ov,
            ctxs: vec![],
            ctx_cache: HashMap::new(),
            inst_defs: vec![],
            next_inst_key: 1,
            ops: vec![],
            op_src: vec![],
            work: vec![],
            // TLC orders state variables like SANY's getVariableDecls() (a
            // reversed java.util.Hashtable enumeration); this order determines
            // state printing and fingerprints.
            vars: tla_front::java_variable_order(ms)
                .iter()
                .map(|v| intern(v))
                .collect(),
            consts: vec![],
            module_names: vec![],
            root_ctx: 0,
            inline_depth: 0,
            nested_outer: HashMap::new(),
            current_op: None,
            subst_depth: 0,
            at_spans: vec![],
            overridden_defs: HashMap::new(),
            fallback_overrides: HashMap::new(),
            user_ops: vec![],
            user_shared: HashMap::new(),
            subst_aliases: HashMap::new(),
            injected: {
                fn ext(ms: &ModuleSet, m: &str, out: &mut std::collections::HashSet<String>) {
                    if !out.insert(m.to_string()) {
                        return;
                    }
                    if let Some(md) = ms.get(m) {
                        for e in &md.extends {
                            ext(ms, e, out);
                        }
                    }
                }
                let mut visible = std::collections::HashSet::new();
                ext(ms, &ms.root, &mut visible);
                ms.injected
                    .iter()
                    .filter(|m| !visible.contains(*m))
                    .cloned()
                    .collect()
            },
        }
    }

    fn mod_idx(&mut self, name: &str) -> u32 {
        if let Some(i) = self.module_names.iter().position(|m| m == name) {
            return i as u32;
        }
        self.module_names.push(name.to_string());
        (self.module_names.len() - 1) as u32
    }

    /// Get or build the context for `module` under instance `inst`.
    fn ctx_for(
        &mut self,
        module: &str,
        inst: Option<Rc<InstInfo>>,
        inst_key: usize,
    ) -> CResult<usize> {
        if let Some(&c) = self.ctx_cache.get(&(module.to_string(), inst_key)) {
            return Ok(c);
        }
        let m = match self.ms.get(module) {
            Some(m) => m.clone(),
            None => {
                return err(
                    format!("Cannot find source file for module {}", module),
                    module,
                    Span::default(),
                )
            }
        };
        let mod_idx = self.mod_idx(module);
        let id = self.ctxs.len();
        self.ctxs.push(Ctx {
            module: m.clone(),
            mod_idx,
            ns: HashMap::new(),
            inst: inst.clone(),
            inst_key,
        });
        self.ctx_cache.insert((module.to_string(), inst_key), id);
        let mut ns: HashMap<String, (Entry, bool)> = HashMap::new();
        // A nested module sees the enclosing module's symbols defined before it.
        let outer_key = match &inst {
            Some(info) => self.ctxs[info.parent].inst_key,
            None => inst_key,
        };
        if let Some(by_key) = self.nested_outer.get(module) {
            if let Some(outer) = by_key.get(&outer_key).or_else(|| by_key.get(&0)) {
                for (k, (e, _)) in outer {
                    ns.insert(k.clone(), (e.clone(), true));
                }
            }
        }
        for e in &m.extends {
            let c = self.ctx_for(e, inst.clone(), inst_key)?;
            for (k, (v, local)) in self.ctxs[c].ns.iter() {
                if !local {
                    ns.insert(k.clone(), (v.clone(), false));
                }
            }
        }
        let is_std = tla_front::is_standard_module(module);
        for u in &m.units {
            match u {
                Unit::Variables(vs) => {
                    for (v, _) in vs {
                        if inst.is_none() {
                            let iv = intern(v);
                            let idx = match self.vars.iter().position(|x| *x == iv) {
                                Some(i) => i,
                                None => {
                                    self.vars.push(iv);
                                    self.vars.len() - 1
                                }
                            };
                            ns.insert(v.clone(), (Entry::Var(idx), false));
                        } else {
                            ns.insert(v.clone(), (Entry::Subst, false));
                        }
                    }
                }
                Unit::Constants(cs) => {
                    for c in cs {
                        if inst.is_none() {
                            let idx = match self.consts.iter().position(|x| *x == c.name) {
                                Some(i) => i,
                                None => {
                                    self.consts.push(c.name.clone());
                                    self.consts.len() - 1
                                }
                            };
                            ns.insert(c.name.clone(), (Entry::Const(idx), false));
                        } else {
                            ns.insert(c.name.clone(), (Entry::Subst, false));
                        }
                    }
                }
                Unit::Def(d) => {
                    let entry = match &d.kind {
                        DefKind::Inst { params, inst: i } => {
                            self.inst_defs.push(InstDefInfo {
                                ctx: id,
                                params: params.iter().map(|p| p.name().to_string()).collect(),
                                inst: i.clone(),
                                created: None,
                                let_scope: None,
                                name: d.name.clone(),
                                def_span: d.span,
                            });
                            Entry::InstDef(self.inst_defs.len() - 1)
                        }
                        _ if self
                            .ov
                            .user
                            .as_ref()
                            .is_some_and(|u| u.get(module, &d.name).is_some()) =>
                        {
                            // A user override (SpecProcessor.processModuleOverrides
                            // sets it on the definition's body, so it applies
                            // wherever the definition is used, also through
                            // INSTANCE): it takes precedence over TLC's own.
                            let r = self
                                .ov
                                .user
                                .as_ref()
                                .unwrap()
                                .get(module, &d.name)
                                .unwrap()
                                .clone();
                            Entry::Bi(self.user_entry(
                                r,
                                d.clone(),
                                id,
                                inst.as_ref().map(|i| i.total).unwrap_or(0),
                            ))
                        }
                        _ => {
                            if let Some(b) =
                                if is_std || crate::builtins::has_community_overrides(module) {
                                    override_for(module, &d.name)
                                } else {
                                    None
                                }
                            {
                                Entry::Bi(b)
                            } else {
                                let op = self.new_op(
                                    d.clone(),
                                    id,
                                    inst.as_ref().map(|i| i.total).unwrap_or(0),
                                );
                                if let Some(b) =
                                    crate::builtins::fallback_override_for(module, &d.name)
                                {
                                    self.fallback_overrides.insert(op, b);
                                }
                                Entry::Op(op)
                            }
                        }
                    };
                    ns.insert(d.name.clone(), (entry, d.local));
                }
                Unit::Instance(i) => {
                    let c = self.make_instance(
                        id,
                        i,
                        vec![],
                        inst.as_ref().map(|x| x.total).unwrap_or(0),
                        None,
                        None,
                        i.span,
                    )?;
                    let entries: Vec<(String, Entry)> = self.ctxs[c]
                        .ns
                        .iter()
                        .filter(|(_, (_, l))| !l)
                        .filter(|(_, (e, _))| !matches!(e, Entry::Subst))
                        .map(|(k, (e, _))| (k.clone(), e.clone()))
                        .collect();
                    for (k, e) in entries {
                        ns.insert(k, (e, i.local));
                    }
                }
                Unit::Recursive(_)
                | Unit::Assume(..)
                | Unit::Theorem(..)
                | Unit::TheoremFull(_)
                | Unit::UseOrHide(_)
                | Unit::Separator => {}
                Unit::Module(inner) => {
                    self.nested_outer
                        .entry(inner.name.clone())
                        .or_default()
                        .insert(inst_key, ns.clone());
                }
            }
        }
        // Apply configuration overrides in the root instance.
        if inst_key == 0 {
            for (k, v) in &self.ov.values {
                if let Some((e, _)) = ns.get(k) {
                    if let Entry::Op(op) = e {
                        let def = Rc::as_ptr(&self.op_src[*op].0);
                        self.overridden_defs.insert(def, v.clone());
                    }
                    if matches!(e, Entry::Op(_) | Entry::Bi(_)) {
                        ns.insert(k.clone(), (Entry::Lit(v.clone()), false));
                    }
                }
            }
        } else if !self.overridden_defs.is_empty() {
            // An INSTANCE'd module referring to an overridden definition.
            for (e, _) in ns.values_mut() {
                if let Entry::Op(op) = e {
                    let def = Rc::as_ptr(&self.op_src[*op].0);
                    if let Some(v) = self.overridden_defs.get(&def) {
                        *e = Entry::Lit(v.clone());
                    }
                }
            }
        }
        self.ctxs[id].ns = ns;
        Ok(id)
    }

    /// The builtin standing for a user override of definition `d` (in
    /// context `ctx`). The definition is compiled too: an `@Evaluation`
    /// evaluates it when it returns no value (`evalPure`), and it names
    /// actions.
    fn user_entry(
        &mut self,
        r: Arc<crate::overrides::Resolved>,
        d: Rc<ast::OpDef>,
        ctx: usize,
        prefix: usize,
    ) -> Bi {
        if !r.is_evaluation() {
            if let Some(b) = self.user_shared.get(&Arc::as_ptr(&r)) {
                return *b;
            }
            // The definition (for the name and location of an action).
            let op = self.new_op(d, ctx, prefix);
            let u = crate::overrides::UserOp::new(r.clone(), Some(op));
            let b = u.bi(self.user_ops.len());
            self.user_ops.push(u);
            self.user_shared.insert(Arc::as_ptr(&r), b);
            return b;
        }
        let op = self.new_op(d, ctx, prefix);
        let u = crate::overrides::UserOp::new(r, Some(op));
        let b = u.bi(self.user_ops.len());
        self.user_ops.push(u);
        b
    }

    /// A reference to the definition `d` of a configuration substitution
    /// `c <- d`: a zero-argument call of `d` becomes a call of `d`'s alias
    /// (see [`SubstAlias`]; its body is copied from `d` in `finish`).
    fn subst_alias_ref(&mut self, r: IrRef) -> IrRef {
        let IrKind::Call(id, a) = &r.kind else {
            return r;
        };
        if !a.is_empty() || self.ops[*id].nargs != 0 {
            return r;
        }
        let target = *id;
        let alias = match self.subst_aliases.get(&target) {
            Some(&a) => a,
            None => {
                let t = &self.ops[target];
                let info = OpInfo {
                    name: t.name.clone(),
                    nargs: t.nargs,
                    own_params: t.own_params,
                    params: t.params.clone(),
                    param_images: t.param_images.clone(),
                    body: None,
                    fcn: None,
                    module: t.module,
                    span: t.span,
                    primed: true,
                    constant: false,
                    recursive: false,
                    special: false,
                    cached: std::sync::OnceLock::new(),
                    startup_value: Default::default(),
                    inst_action: None,
                    inst_subst: None,
                    subst_of: Some(Arc::new(SubstAlias {
                        target,
                        no_cache: std::sync::atomic::AtomicBool::new(false),
                    })),
                };
                self.ops.push(info);
                let src = self.op_src[target].clone();
                self.op_src.push(src);
                let a = self.ops.len() - 1;
                self.subst_aliases.insert(target, a);
                a
            }
        };
        let n = Ir::new(IrKind::Call(alias, vec![]), r.span, r.module);
        n.primed
            .store(r.is_primed(), std::sync::atomic::Ordering::Relaxed);
        n.state
            .store(r.uses_state(), std::sync::atomic::Ordering::Relaxed);
        n
    }

    fn new_op(&mut self, d: Rc<ast::OpDef>, ctx: usize, prefix: usize) -> OpId {
        let own = d.arity();
        let module = self.ctxs[ctx].mod_idx;
        let (params, param_images) = match &d.kind {
            DefKind::Op { params, .. } => (
                params.iter().map(|p| p.name().to_string()).collect(),
                params.iter().map(param_image).collect(),
            ),
            _ => (vec![], vec![]),
        };
        self.ops.push(OpInfo {
            name: d.name.clone(),
            nargs: prefix + own,
            own_params: own,
            params,
            param_images,
            body: None,
            fcn: None,
            module,
            span: d.span,
            primed: true,
            constant: false,
            recursive: false,
            special: false,
            cached: std::sync::OnceLock::new(),
            startup_value: Default::default(),
            inst_action: None,
            inst_subst: None,
            subst_of: None,
        });
        if let Some(info) = &self.ctxs[ctx].inst {
            if self.module_has_decls(&self.ctxs[ctx].module.name.clone()) {
                let name = match &info.label {
                    Some(l) => format!("{}!{}", l, self.ops.last().unwrap().name),
                    None => self.ops.last().unwrap().name.clone(),
                };
                self.ops.last_mut().unwrap().inst_action =
                    Some((name, info.def_span, info.def_module));
            }
        }
        self.op_src.push((d, ctx));
        let id = self.ops.len() - 1;
        if !self.is_inline_ctx(ctx) {
            self.work.push(id);
        }
        id
    }

    /// The substitutions of the instances whose definitions were compiled
    /// (`OpInfo::inst_subst`; the debugger shows them in the context).
    fn inst_substs(&mut self) {
        let mut cache: HashMap<usize, Arc<Vec<(String, IrRef)>>> = HashMap::new();
        let mut id = 0;
        while id < self.ops.len() {
            if self.ops[id].inst_action.is_some() && self.ops[id].inst_subst.is_none() {
                let ctx = self.op_src[id].1;
                if let Some(info) = self.ctxs[ctx].inst.clone() {
                    let key = self.ctxs[ctx].inst_key;
                    let parent = info.parent;
                    if info.own_params.is_empty()
                        && info.let_scope.is_none()
                        && self.ctxs[parent].prefix() == 0
                    {
                        if !cache.contains_key(&key) {
                            let mut names: Vec<String> = self.ctxs[ctx]
                                .ns
                                .iter()
                                .filter(|(_, (e, _))| matches!(e, Entry::Subst))
                                .map(|(n, _)| n.clone())
                                .collect();
                            names.sort();
                            let mut out = vec![];
                            for n in names {
                                let r = match info.subst.get(&n).cloned() {
                                    Some(e) => self.expr(parent, &mut vec![], &e),
                                    None => self.op_app(
                                        parent,
                                        &mut vec![],
                                        &[],
                                        &n,
                                        &[],
                                        Span::default(),
                                    ),
                                };
                                if let Ok(ir) = r {
                                    out.push((n, ir));
                                }
                            }
                            cache.insert(key, Arc::new(out));
                        }
                        self.ops[id].inst_subst = cache.get(&key).cloned();
                    }
                }
            }
            id += 1;
        }
    }

    /// Does a module (with its extensions) declare CONSTANTs or VARIABLEs, i.e.
    /// does instantiating it produce a non-empty substitution?
    fn module_has_decls(&self, module: &str) -> bool {
        fn go(ms: &ModuleSet, m: &str, seen: &mut Vec<String>) -> bool {
            if seen.iter().any(|x| x == m) {
                return false;
            }
            seen.push(m.to_string());
            let Some(md) = ms.get(m) else { return false };
            md.units
                .iter()
                .any(|u| matches!(u, Unit::Variables(_) | Unit::Constants(_)))
                || md.extends.iter().any(|e| go(ms, e, seen))
        }
        go(self.ms, module, &mut vec![])
    }

    fn is_inline_ctx(&self, ctx: usize) -> bool {
        self.ctxs[ctx]
            .inst
            .as_ref()
            .map(|i| i.let_scope.is_some())
            .unwrap_or(false)
    }

    /// Expand a call to an operator of a LET-level instance inline.
    fn inline_call(
        &mut self,
        ctx: usize,
        scope: &mut Vec<ScopeEnt>,
        id: OpId,
        args: &[ast::Expr],
        sp: Span,
    ) -> CResult<IrRef> {
        self.inline_depth += 1;
        if self.inline_depth > 64 {
            self.inline_depth = 0;
            return err(
                "Recursive operator in a LET-level INSTANCE is not supported",
                &self.mname(ctx),
                sp,
            );
        }
        let (d, octx) = self.op_src[id].clone();
        let r = (|| -> CResult<IrRef> {
            match &d.kind {
                DefKind::Op { params, body } => {
                    // The arguments become LET definitions, whose bodies are
                    // evaluated with all LET slots pushed: compile them with
                    // (hidden) entries for those slots so local indices match.
                    let base = scope.len();
                    for _ in args {
                        scope.push(ScopeEnt {
                            name: String::new(),
                            kind: SK::Hidden,
                        });
                    }
                    let mut defs = vec![];
                    for a in args {
                        let ir = match self.expr(ctx, scope, a) {
                            Ok(ir) => ir,
                            Err(e) => {
                                scope.truncate(base);
                                return Err(e);
                            }
                        };
                        defs.push(LetDef {
                            name: String::new(),
                            arity: 0,
                            params: vec![],
                            body: ir,
                            fcn: None,
                            recursive: false,
                        });
                    }
                    scope.truncate(base);
                    for p in params {
                        scope.push(ScopeEnt {
                            name: p.name().to_string(),
                            kind: SK::LetDef(0, None),
                        });
                    }
                    let b = self.expr(octx, scope, body);
                    scope.truncate(base);
                    let b = b?;
                    if defs.is_empty() {
                        return Ok(b);
                    }
                    Ok(self.mk(ctx, IrKind::Let(Arc::new(defs), b), sp))
                }
                _ => err(
                    "Function definitions in a LET-level INSTANCE are not supported",
                    &self.mname(ctx),
                    sp,
                ),
            }
        })();
        self.inline_depth -= 1;
        r
    }

    #[allow(clippy::too_many_arguments)]
    fn make_instance(
        &mut self,
        parent: usize,
        i: &ast::Instance,
        own_params: Vec<String>,
        parent_total: usize,
        let_scope: Option<usize>,
        label: Option<String>,
        def_span: Span,
    ) -> CResult<usize> {
        let subst: HashMap<String, ast::Expr> = i.subst.iter().cloned().collect();
        let def_module = self.ctxs[parent].mod_idx;
        let info = Rc::new(InstInfo {
            parent,
            total: parent_total + own_params.len(),
            own_params,
            subst,
            let_scope,
            label,
            def_span,
            def_module,
        });
        let key = self.next_inst_key;
        self.next_inst_key += 1;
        self.ctx_for(&i.module, Some(info), key)
    }

    // ------------------------------------------------------------ driver

    fn ensure_root(&mut self) -> CResult<()> {
        if self.ctxs.is_empty() {
            let root = self.ms.root.clone();
            self.root_ctx = self.ctx_for(&root, None, 0)?;
        }
        Ok(())
    }

    /// Compile everything (assumptions and all referenced operators).
    pub fn compile(self) -> CResult<Spec> {
        self.finish()
    }

    pub fn finish(self) -> CResult<Spec> {
        self.finish_with_const_plan(&[])
    }

    /// [`Self::finish`], also resolving (and compiling) the definitions
    /// `SpecProcessor.processConstantDefns` evaluates (`Spec::const_plan`).
    pub fn finish_with_const_plan(mut self, plan: &[tla_front::ConstPlanEntry]) -> CResult<Spec> {
        self.ensure_root()?;
        let root = self.ms.root.clone();
        // Assumptions (root module and extended modules).
        let mut assumes = vec![];
        let order = self.assume_modules(&root);
        for mname in order {
            let c = self.ctx_for(&mname, None, 0)?;
            let m = self.ctxs[c].module.clone();
            for u in &m.units {
                // Tool.checkAssumptions skips assumptions declared with AXIOM.
                if let Unit::Assume(name, e, false) = u {
                    let mut scope = vec![];
                    let ir = self.expr(c, &mut scope, e)?;
                    assumes.push((ir, name.clone()));
                }
            }
        }
        self.drain()?;
        if crate::debug::configured() {
            self.inst_substs();
            self.drain()?;
        }
        let plan_ops = self.const_plan_ops(plan);
        let mut root_ops = HashMap::new();
        let mut root_values = HashMap::new();
        for (k, (e, _)) in self.ctxs[self.root_ctx].ns.clone() {
            match e {
                Entry::Op(id) => {
                    root_ops.insert(k, id);
                }
                Entry::Lit(v) => {
                    root_values.insert(k, v);
                }
                _ => {}
            }
        }
        // Aliases of substituted definitions (`c <- d`) share d's body.
        for (&t, &a) in &self.subst_aliases {
            let (body, fcn, ia, is) = {
                let o = &self.ops[t];
                (
                    o.body.clone(),
                    o.fcn.clone(),
                    o.inst_action.clone(),
                    o.inst_subst.clone(),
                )
            };
            let o = &mut self.ops[a];
            o.body = body;
            o.fcn = fcn;
            o.inst_action = ia;
            o.inst_subst = is;
        }
        let mut spec = Spec {
            module_names: self.module_names,
            root_module: root,
            vars: self.vars,
            consts: self.consts,
            ops: self.ops,
            root_ops,
            root_values,
            assumes,
            user_ops: self.user_ops,
            const_plan: plan.iter().cloned().zip(plan_ops).collect(),
        };
        mark_primed_all(&mut spec);
        mark_recursive(&mut spec);
        // An alias caches (see SubstAlias) only for a pure constant-level
        // body without coverage and debugger.
        let caching = !crate::coverage::on() && !crate::debug::configured();
        for i in 0..spec.ops.len() {
            if spec.ops[i].subst_of.is_some() && spec.ops[i].constant {
                let pure = caching
                    && spec.ops[i]
                        .body
                        .as_ref()
                        .is_some_and(|b| subst_pure(&spec, b, &mut vec![false; spec.ops.len()]));
                if !pure {
                    spec.ops[i].constant = false;
                }
            }
        }
        for op in spec.ops.iter_mut() {
            op.special = op.constant || op.recursive;
        }
        Ok(spec)
    }

    fn assume_modules(&self, root: &str) -> Vec<String> {
        // Extended modules first (depth first), then root.
        fn go(ms: &ModuleSet, n: &str, out: &mut Vec<String>) {
            if out.iter().any(|x| x == n) {
                return;
            }
            if let Some(m) = ms.get(n) {
                for e in &m.extends {
                    go(ms, e, out);
                }
            }
            out.push(n.to_string());
        }
        let mut out = vec![];
        go(self.ms, root, &mut out);
        out
    }

    /// Compile an expression given as a name of a root-level operator or a
    /// standalone expression (used for cfg INIT/NEXT/INVARIANT/...).
    pub fn compile_all_ops(&mut self) -> CResult<()> {
        self.drain()
    }

    /// Compile every definition of the root module and its extensions (like
    /// SANY, which analyses all definitions, referenced or not).
    pub fn check_all(&mut self) -> CResult<()> {
        self.ensure_root()?;
        self.drain()
    }

    fn drain(&mut self) -> CResult<()> {
        while let Some(id) = self.work.pop() {
            if self.ops[id].body.is_some() || self.ops[id].fcn.is_some() {
                continue;
            }
            let (d, ctx) = self.op_src[id].clone();
            self.current_op = Some(d.name.clone());
            let prefix = self.ctxs[ctx].prefix();
            let mut scope: Vec<ScopeEnt> = (0..prefix)
                .map(|_| ScopeEnt {
                    name: String::new(),
                    kind: SK::Hidden,
                })
                .collect();
            match &d.kind {
                DefKind::Op { params, body } => {
                    for p in params {
                        scope.push(ScopeEnt {
                            name: p.name().to_string(),
                            kind: if p.arity() > 0 { SK::Op } else { SK::Val },
                        });
                    }
                    let ir = self.expr(ctx, &mut scope, body)?;
                    self.ops[id].body = Some(ir);
                }
                DefKind::Fun { bounds, body } => {
                    let bs = self.bounds(ctx, &mut scope, bounds)?;
                    let ir = self.expr(ctx, &mut scope, body)?;
                    crate::ir::set_param_names(&ir, bound_names(bounds), refers_to(&ir, id));
                    let n: usize = bs.iter().map(|b| b.slots()).sum();
                    scope.truncate(scope.len() - n);
                    let mname = self.module_names[self.ctxs[ctx].mod_idx as usize].clone();
                    self.ops[id].fcn = Some((bs, ir));
                    self.ops[id].body =
                        Some(Ir::new(IrKind::RecFcn(id), d.span, self.ctxs[ctx].mod_idx));
                    let _ = mname;
                }
                DefKind::Inst { .. } => unreachable!(),
            }
        }
        Ok(())
    }

    // ------------------------------------------------------- expressions

    fn mname(&self, ctx: usize) -> String {
        self.module_names[self.ctxs[ctx].mod_idx as usize].clone()
    }

    fn mk(&self, ctx: usize, kind: IrKind, span: Span) -> IrRef {
        Ir::new(kind, span, self.ctxs[ctx].mod_idx)
    }

    fn lookup_scope(scope: &[ScopeEnt], name: &str) -> Option<(usize, SK)> {
        for (i, e) in scope.iter().enumerate().rev() {
            if e.name == name {
                LOOKED_UP.with(|l| {
                    if let Some(v) = &mut *l.borrow_mut() {
                        v.push(name.to_string());
                    }
                });
                return Some((scope.len() - 1 - i, e.kind.clone()));
            }
        }
        None
    }

    fn bounds(
        &mut self,
        ctx: usize,
        scope: &mut Vec<ScopeEnt>,
        bs: &[ast::Bound],
    ) -> CResult<Vec<BoundIr>> {
        // All bound sets are evaluated outside the scope of the bound variables
        // (TLC's ContextEnumerator evaluates every domain in the enclosing
        // context), so each set is compiled in the scope before any bound
        // variable is pushed; the variables are pushed afterwards.
        let mut sets = vec![];
        for b in bs {
            sets.push(match &b.set {
                Some(s) => self.expr(ctx, scope, s)?,
                None => {
                    return err(
                        "TLC cannot handle an unbounded quantifier here.",
                        &self.mname(ctx),
                        Span::default(),
                    )
                }
            });
        }
        let mut out = vec![];
        for (b, set) in bs.iter().zip(sets) {
            match &b.pat {
                ast::BoundPat::Names(ns) => {
                    for n in ns {
                        scope.push(ScopeEnt {
                            name: n.clone(),
                            kind: SK::Val,
                        });
                    }
                    out.push(BoundIr::Names(ns.len(), set));
                }
                ast::BoundPat::Tuple(ns) => {
                    for n in ns {
                        scope.push(ScopeEnt {
                            name: n.clone(),
                            kind: SK::Val,
                        });
                    }
                    out.push(BoundIr::Tuple(ns.len(), set));
                }
            }
        }
        Ok(out)
    }

    fn pop(scope: &mut Vec<ScopeEnt>, bs: &[BoundIr]) {
        let n: usize = bs.iter().map(|b| b.slots()).sum();
        scope.truncate(scope.len() - n);
    }

    fn exprs(
        &mut self,
        ctx: usize,
        scope: &mut Vec<ScopeEnt>,
        es: &[ast::Expr],
    ) -> CResult<Vec<IrRef>> {
        es.iter().map(|e| self.expr(ctx, scope, e)).collect()
    }

    fn expr(&mut self, ctx: usize, scope: &mut Vec<ScopeEnt>, e: &ast::Expr) -> CResult<IrRef> {
        let r = self.expr0(ctx, scope, e)?;
        if crate::debug::configured() {
            debug_info::record(
                &r,
                scope,
                matches!(e.kind, ExprKind::Num(_) | ExprKind::Str(_)),
            );
        }
        Ok(r)
    }

    fn expr0(&mut self, ctx: usize, scope: &mut Vec<ScopeEnt>, e: &ast::Expr) -> CResult<IrRef> {
        let sp = e.span;
        let k = match &e.kind {
            ExprKind::Num(n) => match n.parse::<i32>() {
                Ok(i) => IrKind::Lit(Value::Int(i)),
                Err(_) => return err(format!("Integer overflow: {}", n), &self.mname(ctx), sp),
            },
            ExprKind::Decimal(a, b) => {
                return err(
                    format!("{}{}.{}", REAL_NUMBERS_PREFIX, a, b),
                    &self.mname(ctx),
                    sp,
                )
            }
            ExprKind::Str(s) => IrKind::Lit(Value::str(s)),
            ExprKind::Bool(b) => IrKind::Lit(Value::Bool(*b)),
            ExprKind::OpApp { path, name, args } => {
                return self.op_app(ctx, scope, path, name, args, sp)
            }
            ExprKind::Op { name, args } => return self.builtin_op(ctx, scope, name, args, sp),
            ExprKind::And(v) => IrKind::And(self.exprs(ctx, scope, v)?),
            ExprKind::Or(v) => IrKind::Or(self.exprs(ctx, scope, v)?),
            ExprKind::Not(a) => IrKind::Not(self.expr(ctx, scope, a)?),
            ExprKind::Implies(a, b) => {
                IrKind::Implies(self.expr(ctx, scope, a)?, self.expr(ctx, scope, b)?)
            }
            ExprKind::Equiv(a, b) => {
                IrKind::Equiv(self.expr(ctx, scope, a)?, self.expr(ctx, scope, b)?)
            }
            ExprKind::If(c, a, b) => IrKind::If(
                self.expr(ctx, scope, c)?,
                self.expr(ctx, scope, a)?,
                self.expr(ctx, scope, b)?,
            ),
            ExprKind::Case(arms, other) => {
                let mut v = vec![];
                for (c, r) in arms {
                    v.push((self.expr(ctx, scope, c)?, self.expr(ctx, scope, r)?));
                }
                let o = match other {
                    Some(o) => Some(self.expr(ctx, scope, o)?),
                    None => None,
                };
                IrKind::Case(v, o)
            }
            ExprKind::Let(defs, body) => {
                let base = scope.len();
                // All LET definitions are in scope of each other (later ones
                // after earlier ones; RECURSIVE permits forward references).
                for d in defs {
                    let lit = match &d.kind {
                        DefKind::Op { params, body } if !params.is_empty() => literal_body(body),
                        _ => None,
                    };
                    scope.push(ScopeEnt {
                        name: d.name.clone(),
                        kind: SK::LetDef(d.arity(), lit),
                    });
                }
                let mut lets = vec![];
                // The local names each definition refers to (also in nested
                // LETs), for `LetDef::recursive`.
                let mut refs: Vec<Vec<String>> = vec![];
                for d in defs.iter() {
                    match &d.kind {
                        DefKind::Op { params, body } => {
                            for p in params {
                                scope.push(ScopeEnt {
                                    name: p.name().to_string(),
                                    kind: if p.arity() > 0 { SK::Op } else { SK::Val },
                                });
                            }
                            let prev = LOOKED_UP.with(|l| l.replace(Some(vec![])));
                            let ir = self.expr(ctx, scope, body);
                            let seen = LOOKED_UP.with(|l| l.replace(prev)).unwrap_or_default();
                            LOOKED_UP.with(|l| {
                                if let Some(v) = &mut *l.borrow_mut() {
                                    v.extend(seen.iter().cloned());
                                }
                            });
                            let ir = ir?;
                            scope.truncate(scope.len() - params.len());
                            refs.push(seen);
                            lets.push(LetDef {
                                name: d.name.clone(),
                                arity: params.len(),
                                params: params.iter().map(|p| p.name().to_string()).collect(),
                                body: ir,
                                fcn: None,
                                recursive: false,
                            });
                        }
                        DefKind::Fun { bounds, body } => {
                            let bs = self.bounds(ctx, scope, bounds)?;
                            let prev = LOOKED_UP.with(|l| l.replace(Some(vec![])));
                            let ir = self.expr(ctx, scope, body);
                            let seen = LOOKED_UP.with(|l| l.replace(prev)).unwrap_or_default();
                            LOOKED_UP.with(|l| {
                                if let Some(v) = &mut *l.borrow_mut() {
                                    v.extend(seen.iter().cloned());
                                }
                            });
                            let ir = ir?;
                            let rec = seen.iter().any(|n| *n == d.name);
                            crate::ir::set_param_names(&ir, bound_names(bounds), rec);
                            Self::pop(scope, &bs);
                            refs.push(seen);
                            let placeholder = self.mk(ctx, IrKind::Lit(Value::Bool(false)), d.span);
                            lets.push(LetDef {
                                name: d.name.clone(),
                                arity: 0,
                                params: vec![],
                                body: placeholder,
                                fcn: Some((bs, ir)),
                                recursive: false,
                            });
                        }
                        DefKind::Inst { params, inst } => {
                            self.inst_defs.push(InstDefInfo {
                                ctx,
                                params: params.iter().map(|p| p.name().to_string()).collect(),
                                inst: inst.clone(),
                                created: None,
                                let_scope: Some(base + defs.len()),
                                name: d.name.clone(),
                                def_span: d.span,
                            });
                            let idx = self.inst_defs.len() - 1;
                            let pos = base + lets.len();
                            scope[pos].kind = SK::Inst(idx);
                            refs.push(vec![]);
                            let placeholder = self.mk(ctx, IrKind::Lit(Value::Bool(false)), d.span);
                            lets.push(LetDef {
                                name: d.name.clone(),
                                arity: 0,
                                params: vec![],
                                body: placeholder,
                                fcn: None,
                                recursive: false,
                            });
                        }
                    }
                }
                mark_let_recursive(&mut lets, &refs);
                let b = self.expr(ctx, scope, body)?;
                scope.truncate(base);
                IrKind::Let(Arc::new(lets), b)
            }
            ExprKind::Forall(bs, body) | ExprKind::Exists(bs, body) => {
                let is_all = matches!(e.kind, ExprKind::Forall(..));
                if bs.iter().any(|b| b.set.is_none()) {
                    // Tool OPCODE_ue / OPCODE_uf: only an error when evaluated.
                    let q = if is_all { "\\A" } else { "\\E" };
                    return Ok(self.mk(ctx, IrKind::Fail(format!(
                        "TLC attempted to evaluate an unbounded {}.\nMake sure that the expression is of form {} x \\in S: P(x).\nline {}, col {} to line {}, col {} of module {}",
                        q,
                        q,
                        sp.line,
                        sp.col,
                        sp.end_line,
                        sp.end_col.saturating_sub(1),
                        self.mname(ctx)
                    )), sp));
                }
                let b = self.bounds(ctx, scope, bs)?;
                let body = self.expr(ctx, scope, body)?;
                Self::pop(scope, &b);
                if is_all {
                    IrKind::Forall(b, body)
                } else {
                    IrKind::Exists(b, body)
                }
            }
            ExprKind::TemporalForall(ids, body) | ExprKind::TemporalExists(ids, body) => {
                for n in ids {
                    scope.push(ScopeEnt {
                        name: n.clone(),
                        kind: SK::Val,
                    });
                }
                let b = self.expr(ctx, scope, body)?;
                scope.truncate(scope.len() - ids.len());
                if matches!(e.kind, ExprKind::TemporalForall(..)) {
                    IrKind::TemporalForall(ids.len(), b)
                } else {
                    IrKind::TemporalExists(ids.len(), b)
                }
            }
            ExprKind::Choose(b, body) => {
                if b.set.is_none() {
                    for n in b.names() {
                        scope.push(ScopeEnt {
                            name: n,
                            kind: SK::Val,
                        });
                    }
                    let body = self.expr(ctx, scope, body)?;
                    scope.truncate(scope.len() - b.names().len());
                    IrKind::ChooseUnbounded(body)
                } else {
                    let mut bs = self.bounds(ctx, scope, std::slice::from_ref(b))?;
                    let body = self.expr(ctx, scope, body)?;
                    Self::pop(scope, &bs);
                    IrKind::Choose(bs.pop().unwrap(), body)
                }
            }
            ExprKind::SetEnum(v) => IrKind::SetEnum(self.exprs(ctx, scope, v)?),
            ExprKind::SetFilter(b, p) => {
                let mut bs = self.bounds(ctx, scope, std::slice::from_ref(b))?;
                let p = self.expr(ctx, scope, p)?;
                // SetPredValue.vars, for its toString.
                crate::ir::set_param_names(&p, bound_names(std::slice::from_ref(b)), false);
                Self::pop(scope, &bs);
                IrKind::SetFilter(bs.pop().unwrap(), p)
            }
            ExprKind::SetMap(body, bs) => {
                let b = self.bounds(ctx, scope, bs)?;
                let body = self.expr(ctx, scope, body)?;
                Self::pop(scope, &b);
                IrKind::SetMap(body, b)
            }
            ExprKind::Tuple(v) => IrKind::Tuple(self.exprs(ctx, scope, v)?),
            ExprKind::FunDef(bs, body) => {
                let b = self.bounds(ctx, scope, bs)?;
                let body = self.expr(ctx, scope, body)?;
                crate::ir::set_param_names(&body, bound_names(bs), false);
                Self::pop(scope, &b);
                IrKind::FunDef(b, body)
            }
            ExprKind::FunSet(a, b) => {
                IrKind::FunSet(self.expr(ctx, scope, a)?, self.expr(ctx, scope, b)?)
            }
            ExprKind::FunApp(f, args) => {
                let f = self.expr(ctx, scope, f)?;
                let arg = if args.len() == 1 {
                    self.expr(ctx, scope, &args[0])?
                } else {
                    let v = self.exprs(ctx, scope, args)?;
                    self.mk(ctx, IrKind::Tuple(v), sp)
                };
                IrKind::FunApp(f, arg)
            }
            ExprKind::Record(fs) => {
                let names = fs.iter().map(|(n, _)| intern(n)).collect();
                let shape = crate::value::RecordShape::new(names);
                shape.make_immortal();
                let vals = fs
                    .iter()
                    .map(|(_, v)| self.expr(ctx, scope, v))
                    .collect::<CResult<_>>()?;
                IrKind::Record(shape, vals)
            }
            ExprKind::RecordSet(fs) => {
                let names = fs.iter().map(|(n, _)| intern(n)).collect();
                let vals = fs
                    .iter()
                    .map(|(_, v)| self.expr(ctx, scope, v))
                    .collect::<CResult<_>>()?;
                IrKind::RecordSet(names, vals)
            }
            ExprKind::Field(r, f) => {
                let r = self.expr(ctx, scope, r)?;
                let lit = self.mk(ctx, IrKind::Lit(Value::str(f)), sp);
                IrKind::FunApp(r, lit)
            }
            ExprKind::Except(f, upds) => {
                let f = self.expr(ctx, scope, f)?;
                let mut out = vec![];
                for (path, v) in upds {
                    let mut p = vec![];
                    for el in path {
                        match el {
                            ast::ExceptPathElem::Field(n) => p.push(PathElem::Field(Value::str(n))),
                            ast::ExceptPathElem::Index(ix) => {
                                let ir = if ix.len() == 1 {
                                    self.expr(ctx, scope, &ix[0])?
                                } else {
                                    let v = self.exprs(ctx, scope, ix)?;
                                    self.mk(ctx, IrKind::Tuple(v), sp)
                                };
                                p.push(PathElem::Index(ir));
                            }
                        }
                    }
                    scope.push(ScopeEnt {
                        name: "@".into(),
                        kind: SK::Val,
                    });
                    // `![e]...`: the clause starts two columns before e.
                    let at_span = match path.first() {
                        Some(ast::ExceptPathElem::Index(ix))
                            if !ix.is_empty() && ix[0].span.col > 2 =>
                        {
                            Span {
                                line: ix[0].span.line,
                                col: ix[0].span.col - 2,
                                end_line: v.span.end_line,
                                end_col: v.span.end_col,
                            }
                        }
                        _ => Span::default(),
                    };
                    self.at_spans.push(at_span);
                    let v = self.expr(ctx, scope, v);
                    self.at_spans.pop();
                    let v = v?;
                    scope.pop();
                    out.push((p, v));
                }
                IrKind::Except(f, out)
            }
            ExprKind::At => match Self::lookup_scope(scope, "@") {
                Some((k, _)) => {
                    if let Some(a) = self.at_spans.last().filter(|a| a.line > 0) {
                        return Ok(self.mk(ctx, IrKind::Local(k), *a));
                    }
                    IrKind::Local(k)
                }
                None => return err("@ used outside of EXCEPT", &self.mname(ctx), sp),
            },
            ExprKind::Times(v) => IrKind::Times(self.exprs(ctx, scope, v)?),
            ExprKind::Prime(a) => {
                let subst_name = match &a.kind {
                    ExprKind::OpApp { path, name, args }
                        if path.is_empty()
                            && args.is_empty()
                            && Self::lookup_scope(scope, name).is_none()
                            && matches!(
                                self.ctxs[ctx].ns.get(name.as_str()),
                                Some((Entry::Subst, _))
                            ) =>
                    {
                        Some(name.clone())
                    }
                    _ => None,
                };
                let a = self.expr(ctx, scope, a)?;
                // Look through the name wrapper to keep `x'` a PrimedVar where possible.
                let sref = a.clone();
                let a = match &a.kind {
                    IrKind::SubstRef(_, inner) if subst_name.is_some() => inner.clone(),
                    _ => a,
                };
                let k = match &a.kind {
                    IrKind::Var(i) => IrKind::PrimedVar(*i),
                    _ => IrKind::Prime(a),
                };
                match subst_name {
                    Some(n) => {
                        let inner = self.mk(ctx, k, sp);
                        let sref = matches!(sref.kind, IrKind::SubstRef(..)).then_some(sref);
                        IrKind::SubstPrime(n, inner, sref)
                    }
                    None => k,
                }
            }
            ExprKind::Unchanged(a) => IrKind::Unchanged(self.expr(ctx, scope, a)?),
            ExprKind::Enabled(a) => IrKind::Enabled(self.expr(ctx, scope, a)?),
            ExprKind::BoxAction(a, v) => {
                IrKind::BoxAction(self.expr(ctx, scope, a)?, self.expr(ctx, scope, v)?)
            }
            ExprKind::AngleAction(a, v) => {
                IrKind::AngleAction(self.expr(ctx, scope, a)?, self.expr(ctx, scope, v)?)
            }
            ExprKind::Always(a) => IrKind::Always(self.expr(ctx, scope, a)?),
            ExprKind::Eventually(a) => IrKind::Eventually(self.expr(ctx, scope, a)?),
            ExprKind::LeadsTo(a, b) => {
                IrKind::LeadsTo(self.expr(ctx, scope, a)?, self.expr(ctx, scope, b)?)
            }
            ExprKind::WF(v, a) => IrKind::WF(self.expr(ctx, scope, v)?, self.expr(ctx, scope, a)?),
            ExprKind::SF(v, a) => IrKind::SF(self.expr(ctx, scope, v)?, self.expr(ctx, scope, a)?),
            ExprKind::Cdot(a, b) => {
                IrKind::Cdot(self.expr(ctx, scope, a)?, self.expr(ctx, scope, b)?)
            }
            ExprKind::WhilePlus(..) => {
                return err("TLC cannot handle the -+-> operator.", &self.mname(ctx), sp)
            }
            // See `literal_body`: a LAMBDA whose body is a numeral or a
            // string is that value.
            ExprKind::Lambda(_, body) if literal_body(body).is_some() => {
                IrKind::Lit(literal_body(body).unwrap())
            }
            ExprKind::Lambda(ps, body) => {
                for p in ps {
                    scope.push(ScopeEnt {
                        name: p.clone(),
                        kind: SK::Val,
                    });
                }
                let b = self.expr(ctx, scope, body)?;
                scope.truncate(scope.len() - ps.len());
                IrKind::Lambda(ps.len(), b)
            }
            ExprKind::Label(_, body) => {
                let r = self.expr(ctx, scope, body)?;
                if crate::debug::configured() {
                    // DebugTool stops at the LabelNode, then at its body.
                    debug_info::label(&r, sp, self.ctxs[ctx].mod_idx);
                }
                return Ok(r);
            }
        };
        Ok(self.mk(ctx, k, sp))
    }

    fn builtin_op(
        &mut self,
        ctx: usize,
        scope: &mut Vec<ScopeEnt>,
        name: &str,
        args: &[ast::Expr],
        sp: Span,
    ) -> CResult<IrRef> {
        let two = |c: &mut Self, scope: &mut Vec<ScopeEnt>| -> CResult<(IrRef, IrRef)> {
            Ok((c.expr(ctx, scope, &args[0])?, c.expr(ctx, scope, &args[1])?))
        };
        let k = match (name, args.len()) {
            ("\\in", 2) => {
                let (a, b) = two(self, scope)?;
                IrKind::In(a, b)
            }
            ("\\notin", 2) => {
                let (a, b) = two(self, scope)?;
                IrKind::NotIn(a, b)
            }
            ("=", 2) => {
                let (a, b) = two(self, scope)?;
                IrKind::Eq(a, b)
            }
            ("/=", 2) => {
                let (a, b) = two(self, scope)?;
                IrKind::Neq(a, b)
            }
            ("\\union", 2) => IrKind::Builtin(Bi::Cup, self.exprs(ctx, scope, args)?),
            ("\\intersect", 2) => IrKind::Builtin(Bi::Cap, self.exprs(ctx, scope, args)?),
            ("\\", 2) => IrKind::Builtin(Bi::SetMinus, self.exprs(ctx, scope, args)?),
            ("\\subseteq", 2) => IrKind::Builtin(Bi::Subseteq, self.exprs(ctx, scope, args)?),
            ("SUBSET", 1) => IrKind::Builtin(Bi::Subset, self.exprs(ctx, scope, args)?),
            ("UNION", 1) => IrKind::Builtin(Bi::Union, self.exprs(ctx, scope, args)?),
            ("DOMAIN", 1) => IrKind::Builtin(Bi::Domain, self.exprs(ctx, scope, args)?),
            _ => return self.op_app(ctx, scope, &[], name, args, sp),
        };
        Ok(self.mk(ctx, k, sp))
    }

    /// Arguments for a call into an op of `target_ctx` from `ctx`: the current
    /// instance-parameter prefix is passed through.
    fn prefix_args(&self, ctx: usize, scope: &[ScopeEnt], n: usize, sp: Span) -> Vec<IrRef> {
        let _ = ctx;
        (0..n)
            .map(|i| {
                Ir::new(
                    IrKind::Local(scope.len() - 1 - i),
                    sp,
                    self.ctxs[ctx].mod_idx,
                )
            })
            .collect()
    }

    fn arg(&mut self, ctx: usize, scope: &mut Vec<ScopeEnt>, a: &ast::Expr) -> CResult<IrRef> {
        // Operator arguments (bare operator names) become operator values.
        if let ExprKind::OpApp { path, name, args } = &a.kind {
            if args.is_empty() && path.is_empty() {
                if let Some((k, SK::Op)) = Self::lookup_scope(scope, name) {
                    return Ok(self.mk(ctx, IrKind::LocalOpRef(k), a.span));
                }
                if let Some((k, SK::LetDef(n, lit))) = Self::lookup_scope(scope, name) {
                    if let Some(v) = lit {
                        return Ok(self.mk(ctx, IrKind::Lit(v), a.span));
                    }
                    if n > 0 {
                        return Ok(self.mk(ctx, IrKind::LocalOpRef(k), a.span));
                    }
                }
            }
        }
        self.expr(ctx, scope, a)
    }

    fn op_app(
        &mut self,
        ctx: usize,
        scope: &mut Vec<ScopeEnt>,
        path: &[(String, Vec<ast::Expr>)],
        name: &str,
        args: &[ast::Expr],
        sp: Span,
    ) -> CResult<IrRef> {
        // Resolve instance path.
        let mut cur = ctx;
        let mut inst_args: Vec<IrRef> = vec![];
        let mut via_path = false;
        if !path.is_empty() {
            via_path = true;
            inst_args = self.prefix_args(ctx, scope, self.ctxs[ctx].prefix(), sp);
            let mut ctx_now = ctx;
            for (i_path, (pname, pargs)) in path.iter().enumerate() {
                let mut entry = self.ctxs[ctx_now].ns.get(pname).map(|x| x.0.clone());
                if i_path == 0 {
                    if let Some((_, SK::Inst(idx))) = Self::lookup_scope(scope, pname) {
                        entry = Some(Entry::InstDef(idx));
                    }
                }
                match entry {
                    Some(Entry::InstDef(i)) => {
                        let c = self.instance_ctx(i)?;
                        for a in pargs {
                            inst_args.push(self.expr(ctx, scope, a)?);
                        }
                        ctx_now = c;
                    }
                    _ => {
                        return err(
                            format!(
                                "Unknown operator: `{}!{}'.",
                                path.iter()
                                    .map(|(n, _)| n.as_str())
                                    .collect::<Vec<_>>()
                                    .join("!"),
                                name
                            ),
                            &self.mname(ctx),
                            sp,
                        )
                    }
                }
            }
            cur = ctx_now;
        }
        if !via_path {
            if let Some((k, kind)) = Self::lookup_scope(scope, name) {
                let kd = match kind {
                    SK::Inst(_) => {
                        return err(
                            format!("Instance {} used as an expression", name),
                            &self.mname(ctx),
                            sp,
                        );
                    }
                    SK::Val | SK::Hidden => {
                        if !args.is_empty() {
                            // Function-valued parameter applied with () is an error in TLA+.
                            return err(
                                format!("{} is not an operator", name),
                                &self.mname(ctx),
                                sp,
                            );
                        }
                        IrKind::Local(k)
                    }
                    SK::Op => IrKind::CallLocal(k, self.args_ir(ctx, scope, args)?),
                    SK::LetDef(n, lit) => {
                        if n == 0 {
                            IrKind::Local(k)
                        } else if args.is_empty() {
                            match lit {
                                Some(v) => IrKind::Lit(v),
                                None => IrKind::LocalOpRef(k),
                            }
                        } else {
                            IrKind::CallLocal(k, self.args_ir(ctx, scope, args)?)
                        }
                    }
                };
                let r = self.mk(ctx, kd, sp);
                if self.vars.iter().any(|v| v.as_str() == name) {
                    crate::ir::mark_named_like_var(&r);
                }
                return Ok(r);
            }
        }
        // Configuration substitution in the root namespace (not in the
        // modules of -dumpTrace & co., whose names the root cannot resolve).
        if !via_path
            && self.ctxs[ctx].inst_key == 0
            && !self.injected.contains(&self.ctxs[ctx].module.name)
        {
            if let Some(rhs) = self.ov.subst.get(name).cloned() {
                // Inside the replacing operator itself, the name refers to the
                // original definition with
                // -Dtlc2.tool.impl.SpecProcessor.allowCyclicRedefinitions;
                // without, TLC resolves it to the replacement again and
                // recurses until a StackOverflowError.
                if rhs != name
                    && self.current_op.as_deref() == Some(rhs.as_str())
                    && !allow_cyclic_redefinitions()
                {
                    // The reference is a recursive call of RF, which raises
                    // the StackOverflowError only if it nests too deeply (a
                    // recursion that leaves through a guard terminates, as
                    // in Java).
                    let rf = match self.ctxs[self.root_ctx].ns.get(rhs.as_str()) {
                        Some((Entry::Op(id), _)) => Some(*id),
                        _ => None,
                    };
                    let own = rf.map_or(0, |id| self.ops[id].own_params);
                    let lambda = args.is_empty() && own > 0;
                    let call = match rf {
                        Some(id) if lambda => {
                            // LAMBDA p1..pn : RF(p1..pn)
                            let a = (0..own)
                                .map(|j| self.mk(ctx, IrKind::Local(own - 1 - j), sp))
                                .collect();
                            Some(self.mk(ctx, IrKind::Call(id, a), sp))
                        }
                        Some(id) if args.len() == own && self.ops[id].nargs == own => {
                            let a = self.args_ir(ctx, scope, args)?;
                            Some(self.mk(ctx, IrKind::Call(id, a), sp))
                        }
                        _ => None,
                    };
                    let so = self.mk(ctx, IrKind::StackOverflow(call), sp);
                    if lambda {
                        return Ok(self.mk(ctx, IrKind::Lambda(own, so), sp));
                    }
                    return Ok(so);
                }
                if rhs != name && self.current_op.as_deref() != Some(rhs.as_str()) {
                    self.subst_depth += 1;
                    let r = self.op_app(self.root_ctx, scope, &[], &rhs, args, sp);
                    self.subst_depth -= 1;
                    let r = self.subst_alias_ref(r?);
                    let r = mark_subst(r);
                    // The reference is located in this module (SANY's
                    // OpApplNode), not in the root module of the replacement.
                    let m = self.ctxs[ctx].mod_idx;
                    if r.module != m {
                        let kind = match &r.kind {
                            IrKind::Call(id, a) => Some(IrKind::Call(*id, a.clone())),
                            IrKind::Lit(v) => Some(IrKind::Lit(v.clone())),
                            _ => None,
                        };
                        if let Some(kind) = kind {
                            let n = Ir::new(kind, r.span, m);
                            let n = mark_subst(n);
                            n.primed
                                .store(r.is_primed(), std::sync::atomic::Ordering::Relaxed);
                            n.state
                                .store(r.uses_state(), std::sync::atomic::Ordering::Relaxed);
                            return Ok(n);
                        }
                    }
                    return Ok(r);
                }
            }
            // `[M] name <- rhs` replaces the definition of `name` in module M,
            // i.e. every reference that resolves to M's definition.
            let defined_in = self.defining_module(ctx, name);
            let key = (
                defined_in.unwrap_or_else(|| self.ctxs[ctx].module.name.clone()),
                name.to_string(),
            );
            if let Some(rhs) = self
                .ov
                .mod_subst
                .get(&key)
                .cloned()
                .filter(|r| self.current_op.as_deref() != Some(r.as_str()))
            {
                self.subst_depth += 1;
                let r = self.op_app(self.root_ctx, scope, &[], &rhs, args, sp);
                self.subst_depth -= 1;
                return Ok(self.subst_alias_ref(r?));
            }
        }
        let entry = self.ctxs[cur].ns.get(name).map(|x| x.0.clone());
        let entry = match entry {
            Some(e) => e,
            None if name == "BOOLEAN" && args.is_empty() => Entry::Bi(Bi::Boolean),
            None if name == "STRING" && args.is_empty() => Entry::Bi(Bi::StringSet),
            None => {
                if args.is_empty() && !via_path {
                    if let Some(k) = self.keyword_op_value(ctx, name, sp) {
                        return Ok(self.mk(ctx, k, sp));
                    }
                }
                return err(
                    format!("Unknown operator: `{}'.", name),
                    &self.mname(ctx),
                    sp,
                );
            }
        };
        let kind = match entry {
            Entry::Var(i) => IrKind::Var(i),
            Entry::Const(i) => {
                let cname = &self.consts_name(i);
                let mv = self
                    .ov
                    .mod_values
                    .get(&(self.ctxs[ctx].module.name.clone(), cname.clone()));
                match mv.or_else(|| self.ov.values.get(cname.as_str())) {
                    // An operator constant defined pointwise (OpRcdValue).
                    Some(v @ Value::Op(_)) if !args.is_empty() => {
                        let f = self.mk(ctx, IrKind::Lit(v.clone()), sp);
                        IrKind::ApplyOp(f, self.args_ir(ctx, scope, args)?)
                    }
                    Some(v) => IrKind::Lit(v.clone()),
                    None => {
                        return err(
                            format!("The constant parameter {} is not assigned a value by the configuration file.", cname),
                            &self.mname(ctx),
                            sp,
                        )
                    }
                }
            }
            Entry::Lit(v) => IrKind::Lit(v),
            Entry::Bi(b) => {
                let b = if b == Bi::TLCEval && self.ctxs[ctx].inst.is_some() {
                    Bi::TLCEvalCtx
                } else {
                    b
                };
                if args.is_empty() && b.arity() > 0 {
                    IrKind::BuiltinRef(b)
                } else {
                    IrKind::Builtin(b, self.args_ir(ctx, scope, args)?)
                }
            }
            Entry::Op(id) if self.is_inline_ctx(self.op_src[id].1) => {
                return self.inline_call(ctx, scope, id, args, sp);
            }
            Entry::Op(id) => {
                let own = self.ops[id].own_params;
                let prefix = self.ops[id].nargs - own;
                if args.is_empty() && own > 0 {
                    if prefix > 0 {
                        if via_path {
                            return err(
                                "Passing an instance operator as an argument is not supported yet",
                                &self.mname(ctx),
                                sp,
                            );
                        }
                        // LAMBDA p1..pn : Op(<instance params>, p1..pn)
                        for _ in 0..own {
                            scope.push(ScopeEnt {
                                name: String::new(),
                                kind: SK::Val,
                            });
                        }
                        let mut all = self.prefix_args(ctx, scope, prefix, sp);
                        for j in 0..own {
                            all.push(self.mk(ctx, IrKind::Local(own - 1 - j), sp));
                        }
                        scope.truncate(scope.len() - own);
                        let call = self.mk(ctx, IrKind::Call(id, all), sp);
                        return Ok(self.mk(ctx, IrKind::Lambda(own, call), sp));
                    }
                    // Java's lookup of a user-defined operator returns its
                    // body's tool object, a numeral's or string's value
                    // (SpecProcessor.processConstants): the operator
                    // argument is that value. Not for a configuration
                    // substitution (its tool object is the replacing
                    // OpDefNode).
                    match self.subst_depth {
                        0 => match &self.op_src[id].0.kind {
                            DefKind::Op { body, .. } => match literal_body(body) {
                                Some(v) => IrKind::Lit(v),
                                None => IrKind::OpRef(id),
                            },
                            _ => IrKind::OpRef(id),
                        },
                        _ => IrKind::OpRef(id),
                    }
                } else {
                    if args.len() != own {
                        return err(
                            format!("The operator {} requires {} arguments.", name, own),
                            &self.mname(ctx),
                            Span {
                                col: sp.col + name.chars().count() as u32,
                                ..sp
                            },
                        );
                    }
                    let mut all = if via_path {
                        inst_args.clone()
                    } else {
                        self.prefix_args(ctx, scope, prefix, sp)
                    };
                    // When not via path, the prefix comes from the current ctx; for ops
                    // in the same instance the prefix lengths match.
                    all.extend(self.args_ir(ctx, scope, args)?);
                    if self.ops[id].own_params == 0 && prefix == 0 && all.is_empty() {
                        IrKind::Call(id, vec![])
                    } else {
                        IrKind::Call(id, all)
                    }
                }
            }
            Entry::InstDef(_) => {
                return err(
                    format!("Instance {} used as an expression", name),
                    &self.mname(ctx),
                    sp,
                )
            }
            Entry::Subst => {
                let r = self.subst_ref(cur, scope, name, args, sp)?;
                if args.is_empty() {
                    let r = self.mk(ctx, IrKind::SubstRef(name.to_string(), r), sp);
                    if self.vars.iter().any(|v| v.as_str() == name) {
                        crate::ir::mark_named_like_var(&r);
                    }
                    return Ok(r);
                }
                return Ok(r);
            }
        };
        // A CommunityModules override that may decline (returns null in
        // Java, so that TLC evaluates the TLA+ definition): the call is
        // wrapped, and evaluated if the override does not apply.
        if let IrKind::Call(id, a) = &kind {
            if !a.is_empty() {
                if let Some(b) = self.fallback_overrides.get(id).copied() {
                    let call = self.mk(ctx, kind, sp);
                    return Ok(self.mk(ctx, IrKind::Builtin(b, vec![call]), sp));
                }
            }
        }
        Ok(self.mk(ctx, kind, sp))
    }

    /// Name of the module whose unit defines `name` as seen from `ctx`
    /// (following EXTENDS), if any.
    fn defining_module(&self, ctx: usize, name: &str) -> Option<String> {
        fn go(ms: &ModuleSet, m: &str, name: &str, seen: &mut Vec<String>) -> Option<String> {
            if seen.iter().any(|x| x == m) {
                return None;
            }
            seen.push(m.to_string());
            let md = ms.get(m)?;
            for u in &md.units {
                match u {
                    Unit::Def(d) if d.name == name => return Some(m.to_string()),
                    Unit::Constants(cs) if cs.iter().any(|c| c.name == name) => {
                        return Some(m.to_string())
                    }
                    _ => {}
                }
            }
            for e in &md.extends {
                if let Some(r) = go(ms, e, name, seen) {
                    return Some(r);
                }
            }
            None
        }
        go(self.ms, &self.ctxs[ctx].module.name, name, &mut vec![])
    }

    /// A built-in (keyword) operator used as an operator argument, e.g.
    /// `F(=>)` or `G(SUBSET)`: compiled as `LAMBDA a, b : a => b`.
    fn keyword_op_value(&self, ctx: usize, name: &str, sp: Span) -> Option<IrKind> {
        let l = |k: usize| self.mk(ctx, IrKind::Local(k), sp);
        // Binary operators: params a (Local 1), b (Local 0).
        let bin = |f: &dyn Fn(IrRef, IrRef) -> IrKind| {
            Some(IrKind::Lambda(2, self.mk(ctx, f(l(1), l(0)), sp)))
        };
        let un = |f: &dyn Fn(IrRef) -> IrKind| Some(IrKind::Lambda(1, self.mk(ctx, f(l(0)), sp)));
        match name {
            "=>" => bin(&|a, b| IrKind::Implies(a, b)),
            "<=>" | "\\equiv" => bin(&|a, b| IrKind::Equiv(a, b)),
            "/\\" | "\\land" => bin(&|a, b| IrKind::And(vec![a, b])),
            "\\/" | "\\lor" => bin(&|a, b| IrKind::Or(vec![a, b])),
            "=" => bin(&|a, b| IrKind::Eq(a, b)),
            "/=" | "#" => bin(&|a, b| IrKind::Neq(a, b)),
            "\\in" => bin(&|a, b| IrKind::In(a, b)),
            "\\notin" => bin(&|a, b| IrKind::NotIn(a, b)),
            "\\union" | "\\cup" => bin(&|a, b| IrKind::Builtin(Bi::Cup, vec![a, b])),
            "\\intersect" | "\\cap" => bin(&|a, b| IrKind::Builtin(Bi::Cap, vec![a, b])),
            "\\" => bin(&|a, b| IrKind::Builtin(Bi::SetMinus, vec![a, b])),
            "\\subseteq" => bin(&|a, b| IrKind::Builtin(Bi::Subseteq, vec![a, b])),
            "~" | "\\lnot" | "\\neg" => un(&|a| IrKind::Not(a)),
            "SUBSET" => un(&|a| IrKind::Builtin(Bi::Subset, vec![a])),
            "UNION" => un(&|a| IrKind::Builtin(Bi::Union, vec![a])),
            "DOMAIN" => un(&|a| IrKind::Builtin(Bi::Domain, vec![a])),
            "\\cdot" => bin(&|a, b| IrKind::Cdot(a, b)),
            "~>" => bin(&|a, b| IrKind::LeadsTo(a, b)),
            "<>" => un(&|a| IrKind::Eventually(a)),
            "[]" => un(&|a| IrKind::Always(a)),
            "ENABLED" => un(&|a| IrKind::Enabled(a)),
            "UNCHANGED" => un(&|a| IrKind::Unchanged(a)),
            "'" => un(&|a| IrKind::Prime(a)),
            // TLC cannot evaluate -+->; passing it around is fine.
            "-+->" => bin(&|_, _| {
                IrKind::ChooseUnbounded(self.mk(ctx, IrKind::Lit(Value::Bool(true)), sp))
            }),
            _ => None,
        }
    }

    fn consts_name(&self, i: usize) -> String {
        self.consts[i].clone()
    }

    fn args_ir(
        &mut self,
        ctx: usize,
        scope: &mut Vec<ScopeEnt>,
        args: &[ast::Expr],
    ) -> CResult<Vec<IrRef>> {
        args.iter().map(|a| self.arg(ctx, scope, a)).collect()
    }

    /// Reference to a substituted constant/variable of an instantiated module.
    fn subst_ref(
        &mut self,
        inst_ctx: usize,
        scope: &mut Vec<ScopeEnt>,
        name: &str,
        args: &[ast::Expr],
        sp: Span,
    ) -> CResult<IrRef> {
        let info = self.ctxs[inst_ctx]
            .inst
            .clone()
            .expect("subst outside instance");
        let parent = info.parent;
        let parent_prefix = self.ctxs[parent].prefix();
        // Build the substitution scope: parent prefix (hidden), instance params
        // (visible), everything else hidden.
        let mut sscope: Vec<ScopeEnt> = Vec::with_capacity(scope.len());
        for (i, ent) in scope.iter().enumerate() {
            if let Some(ls) = info.let_scope {
                sscope.push(if i < ls {
                    ent.clone()
                } else {
                    ScopeEnt {
                        name: String::new(),
                        kind: SK::Hidden,
                    }
                });
                continue;
            }
            if i >= parent_prefix && i < parent_prefix + info.own_params.len() {
                sscope.push(ScopeEnt {
                    name: info.own_params[i - parent_prefix].clone(),
                    kind: SK::Val,
                });
            } else {
                sscope.push(ScopeEnt {
                    name: String::new(),
                    kind: SK::Hidden,
                });
            }
        }
        // Compile argument expressions in the *current* scope and splice them in
        // by binding them as LET-free locals is complex; we instead compile the
        // substitution as an operator value applied to the arguments.
        let sub = info.subst.get(name).cloned();
        let ir = match sub {
            Some(e) => {
                if args.is_empty() {
                    self.expr(parent, &mut sscope, &e)?
                } else {
                    // Operator substitution: `F <- G` or `F <- LAMBDA x : ...`.
                    let f = self.arg(parent, &mut sscope, &e)?;
                    let a = self.args_ir(inst_ctx, scope, args)?;
                    return Ok(Ir::new(
                        apply_op_value(f, a),
                        sp,
                        self.ctxs[inst_ctx].mod_idx,
                    ));
                }
            }
            None => {
                // Implicit substitution: same name in the instantiating context
                // (SANY locates the substituted expression at the INSTANCE).
                if args.is_empty() {
                    let fake = Rc::new(ast::ExprNode {
                        kind: ExprKind::OpApp {
                            path: vec![],
                            name: name.to_string(),
                            args: vec![],
                        },
                        span: info.def_span,
                    });
                    self.expr(parent, &mut sscope, &fake)?
                } else {
                    let a: Vec<ast::Expr> = args.to_vec();
                    let _ = a;
                    let fake = Rc::new(ast::ExprNode {
                        kind: ExprKind::OpApp {
                            path: vec![],
                            name: name.to_string(),
                            args: vec![],
                        },
                        span: sp,
                    });
                    let f = self.arg(parent, &mut sscope, &fake)?;
                    let a = self.args_ir(inst_ctx, scope, args)?;
                    return Ok(Ir::new(
                        apply_op_value(f, a),
                        sp,
                        self.ctxs[inst_ctx].mod_idx,
                    ));
                }
            }
        };
        Ok(ir)
    }

    fn instance_ctx(&mut self, i: usize) -> CResult<usize> {
        if let Some(c) = self.inst_defs[i].created {
            return Ok(c);
        }
        let parent = self.inst_defs[i].ctx;
        let inst = self.inst_defs[i].inst.clone();
        let params = self.inst_defs[i].params.clone();
        let total = self.ctxs[parent].prefix();
        let let_scope = self.inst_defs[i].let_scope;
        let label = Some(self.inst_defs[i].name.clone());
        let def_span = self.inst_defs[i].def_span;
        let c = self.make_instance(parent, &inst, params, total, let_scope, label, def_span)?;
        self.inst_defs[i].created = Some(c);
        Ok(c)
    }

    /// A reference to the zero-arity definition `name` of `module`, which
    /// need not be extended by the root module (TLC looks up the operators
    /// of `-postCondition`, `-dumpTrace` and `-loadTrace` in their module).
    pub fn module_op(&mut self, module: &str, name: &str) -> CResult<IrRef> {
        self.ensure_root()?;
        self.current_op = None;
        let c = self.ctx_for(module, None, 0)?;
        let r = match self.ctxs[c].ns.get(name).map(|x| x.0.clone()) {
            // No location of its own (like a configuration name): error
            // call stacks start at the definition's body.
            Some(Entry::Op(id)) => self.mk(c, IrKind::Call(id, vec![]), Span::default()),
            Some(Entry::Lit(v)) => self.mk(c, IrKind::Lit(v), Span::default()),
            _ => {
                return err(
                    format!("Could not find operator: {} in module: {}", name, module),
                    module,
                    Span::default(),
                )
            }
        };
        self.drain()?;
        Ok(r)
    }

    /// Compile a standalone expression in the root module's context.
    /// Resolve the definitions `SpecProcessor.processConstantDefns`
    /// evaluates (`plan`, from SANY's semantic graph) to operators,
    /// compiling those not compiled yet (a definition that does not compile
    /// is skipped: TLC would only fail to evaluate it, which it swallows).
    /// Returns, per plan entry, the operator to evaluate (None for
    /// constants, values and Java overrides).
    fn const_plan_ops(&mut self, plan: &[tla_front::ConstPlanEntry]) -> Vec<Option<OpId>> {
        let mut out = Vec::with_capacity(plan.len());
        if self.ensure_root().is_err() {
            return vec![None; plan.len()];
        }
        let mut by_name: HashMap<(String, String), Option<OpId>> = HashMap::new();
        for p in plan {
            if p.constant {
                out.push(None);
                continue;
            }
            let key = (p.module.clone(), p.name.clone());
            if let Some(r) = by_name.get(&key) {
                out.push(*r);
                continue;
            }
            let r = self.resolve_const_defn(&p.module, &p.name);
            by_name.insert(key, r);
            out.push(r);
        }
        out
    }

    fn resolve_const_defn(&mut self, module: &str, name: &str) -> Option<OpId> {
        let ctx = if module == self.ms.root {
            self.root_ctx
        } else if let Some(&c) = self.ctx_cache.get(&(module.to_string(), 0)) {
            c
        } else if !self.module_has_decls(module) {
            // A module the spec only instantiates (e.g. `LOCAL INSTANCE M`):
            // TLC evaluates its definitions too. (Not one with declarations:
            // its variables would become the spec's.)
            self.ctx_for(module, None, 0).ok()?
        } else {
            return None;
        };
        let e = tla_front::parser::parse_expr(name).ok()?;
        self.current_op = None;
        let mut scope = vec![];
        let r = self.expr(ctx, &mut scope, &e);
        let r = r.and_then(|ir| self.drain().map(|_| ir));
        let ir = match r {
            Ok(ir) => ir,
            Err(_) => {
                self.work.clear();
                return None;
            }
        };
        let mut id = match &ir.kind {
            IrKind::Call(id, args) if args.is_empty() => *id,
            IrKind::RecFcn(id) => return Some(*id),
            _ => return None,
        };
        // A configuration substitution `Foo <- Bar` of the definition:
        // TLC evaluates (and caches) Bar.
        if let Some(t) = self
            .subst_aliases
            .iter()
            .find(|(_, &a)| a == id)
            .map(|(&t, _)| t)
        {
            id = t;
        }
        if self.ops[id].body.is_none() && self.ops[id].fcn.is_none() {
            return None;
        }
        Some(id)
    }

    pub fn root_expr(&mut self, e: &ast::Expr) -> CResult<IrRef> {
        self.ensure_root()?;
        self.current_op = None;
        let mut scope = vec![];
        let r = self.expr(self.root_ctx, &mut scope, e)?;
        self.drain()?;
        Ok(r)
    }
}

/// Apply an operator-valued IR to arguments.
fn apply_op_value(f: IrRef, args: Vec<IrRef>) -> IrKind {
    match &f.kind {
        IrKind::OpRef(id) => IrKind::Call(*id, args),
        // Through a constant substitution TLC uses TLCEval's TLA+ definition
        // (TLCEval(v) == v) rather than the Java override.
        IrKind::BuiltinRef(Bi::TLCEval) => IrKind::Builtin(Bi::TLCNoOp, args),
        IrKind::BuiltinRef(b) => IrKind::Builtin(*b, args),
        IrKind::LocalOpRef(k) => IrKind::CallLocal(*k, args),
        _ => IrKind::ApplyOp(f, args),
    }
}

// ---------------------------------------------------------------- levels

/// Whether evaluating `ir` (and the definitions it uses) has no side effects
/// and no result that varies between evaluations: no `Print`, `TLCGet`,
/// `TLCSet`, `RandomElement`, `JavaTime`, I/O, user (Java) overrides,
/// operator values, ... (an allow-list of builtins). `seen`: definitions
/// already visited (by id).
pub fn subst_pure(spec: &Spec, ir: &IrRef, seen: &mut Vec<bool>) -> bool {
    use crate::builtins::Bi::*;
    fn pure_bi(b: Bi) -> bool {
        matches!(
            b,
            Boolean
                | StringSet
                | Subset
                | Union
                | Domain
                | Cup
                | Cap
                | SetMinus
                | Subseteq
                | Plus
                | Minus
                | Times
                | Lt
                | Gt
                | Le
                | Ge
                | Div
                | Mod
                | Exp
                | DotDot
                | Nat
                | Int
                | Neg
                | Real
                | RealDiv
                | Infinity
                | Seq
                | Len
                | Concat
                | Append
                | Head
                | Tail
                | SubSeq
                | SelectSeq
                | IsFiniteSet
                | Cardinality
                | Assert
                | ColonGt
                | AtAt
                | Permutations
                | SortSeq
                | ToString
                | TLCEval
                | TLCEvalCtx
                | Warshall
                | EmptyBag
                | BagToSet
                | SetToBag
                | BagIn
                | BagCup
                | BagDiff
                | BagUnion
                | SqSubseteq
                | SubBag
                | BagOfAll
                | BagCardinality
                | CopiesIn
                | IsABag
                | KSubset
                | AreConnectedIn
                | IsStronglyConnected
                | ReplaceFirstSubSeq
                | FoldSet
        )
    }
    let op = |id: OpId, seen: &mut Vec<bool>| -> bool {
        if id >= seen.len() || seen[id] {
            return true;
        }
        seen[id] = true;
        let o = &spec.ops[id];
        o.body.as_ref().is_none_or(|b| subst_pure(spec, b, seen))
            && o.fcn.as_ref().is_none_or(|(bs, b)| {
                bs.iter().all(|x| subst_pure(spec, x.set(), seen)) && subst_pure(spec, b, seen)
            })
    };
    match &ir.kind {
        IrKind::Builtin(b, _) | IrKind::BuiltinRef(b) if !pure_bi(*b) => return false,
        IrKind::Lit(v) => {
            return !matches!(v, Value::Op(_) | Value::FcnLambda(_));
        }
        IrKind::Closed(..) => return false,
        IrKind::Call(id, _) | IrKind::OpRef(id) | IrKind::RecFcn(id) => {
            if !op(*id, seen) {
                return false;
            }
        }
        _ => {}
    }
    let mut ok = true;
    for_children(ir, &mut |c| {
        if ok && !subst_pure(spec, c, seen) {
            ok = false;
        }
    });
    ok
}

fn mark_primed_all(spec: &mut Spec) {
    // Fixpoint over operator "may reference primes" flags.
    let n = spec.ops.len();
    let mut flags = vec![false; n];
    loop {
        let mut changed = false;
        for i in 0..n {
            let body_p = spec.ops[i]
                .body
                .as_ref()
                .map(|b| primed(b, &flags))
                .unwrap_or(false);
            let fcn_p = spec.ops[i]
                .fcn
                .as_ref()
                .map(|(bs, b)| bs.iter().any(|x| primed(x.set(), &flags)) || primed(b, &flags))
                .unwrap_or(false);
            let p = body_p || fcn_p;
            if p && !flags[i] {
                flags[i] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for i in 0..n {
        spec.ops[i].primed = flags[i];
        if let Some(b) = &spec.ops[i].body {
            primed(b, &flags);
        }
    }
    for (a, _) in &spec.assumes {
        primed(a, &flags);
    }
    // Constant-level fixpoint: an op is non-constant if it (transitively)
    // references state.
    set_var_name_clash(spec);
    let mut st = vec![false; n];
    loop {
        let mut changed = false;
        for i in 0..n {
            if st[i] {
                continue;
            }
            let b = spec.ops[i]
                .body
                .as_ref()
                .map(|b| uses_state(b, &st))
                .unwrap_or(false)
                || spec.ops[i]
                    .fcn
                    .as_ref()
                    .map(|(bs, b)| {
                        bs.iter().any(|x| uses_state(x.set(), &st)) || uses_state(b, &st)
                    })
                    .unwrap_or(false);
            if b {
                st[i] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for (op, &is_state) in spec.ops.iter_mut().zip(&st) {
        op.constant = !is_state && op.nargs == 0 && op.fcn.is_none();
    }
    // Store per-node state flags.
    for i in 0..n {
        if let Some(b) = &spec.ops[i].body {
            mark_state(b, &st);
        }
        if let Some((bs, b)) = &spec.ops[i].fcn {
            for x in bs {
                mark_state(x.set(), &st);
            }
            mark_state(b, &st);
        }
    }
    for (a, _) in &spec.assumes {
        mark_state(a, &st);
    }
    VAR_NAME_CLASH.with(|c| c.borrow_mut().0.clear());
}

thread_local! {
    /// Per operator: its name is that of a variable of the root module, and
    /// the module index of the root module (see [`set_var_name_clash`]).
    static VAR_NAME_CLASH: std::cell::RefCell<(Vec<bool>, u32)> =
        const { std::cell::RefCell::new((Vec::new(), 0)) };
}

/// `SymbolNodeValueLookupProvider.getLevelBoundAppl` returns 1 for any
/// user-defined operator whose *name* is a variable's (`getVarLoc() >= 0`
/// is looked up by name): a definition of an instantiated module named like
/// a variable of the root module is state-level where the instantiated
/// module's definitions refer to it (e.g. Github362), so they are not
/// evaluated at startup (`processConstantDefns`) nor cached. (References
/// from the root module name the instance's `I!d` and are not affected.)
/// Bound identifiers, parameters, LET definitions and instance constants
/// named like a root variable: `ir::mark_named_like_var`.
#[cold]
fn set_var_name_clash(spec: &Spec) {
    let root = root_module_index(spec);
    let clash: Vec<bool> = (0..spec.ops.len())
        .map(|id| op_named_like_var(spec, root, id))
        .collect();
    VAR_NAME_CLASH.with(|c| *c.borrow_mut() = (clash, root));
}

fn root_module_index(spec: &Spec) -> u32 {
    spec.module_names
        .iter()
        .position(|m| *m == spec.root_module)
        .unwrap_or(0) as u32
}

fn op_named_like_var(spec: &Spec, root: u32, id: OpId) -> bool {
    let op = &spec.ops[id];
    op.module != root && spec.vars.iter().any(|v| v.as_str() == op.name)
}

/// [`set_var_name_clash`] for one application `ir` of operator `id` (for
/// `liveness::level`'s `getLevelBound`).
#[cold]
pub(crate) fn call_named_like_var(spec: &Spec, ir: &IrRef, id: OpId) -> bool {
    let root = root_module_index(spec);
    ir.module != root && op_named_like_var(spec, root, id)
}

fn var_name_clash(ir: &IrRef, id: OpId) -> bool {
    VAR_NAME_CLASH.with(|c| {
        let c = c.borrow();
        ir.module != c.1 && c.0.get(id).copied().unwrap_or(false)
    })
}

fn mark_state(ir: &IrRef, ops: &[bool]) -> bool {
    let mut any = false;
    for_children(ir, &mut |c| any |= mark_state(c, ops));
    let me = any || uses_state(ir, ops);
    ir.state.store(me, std::sync::atomic::Ordering::Relaxed);
    me
}

fn uses_state(ir: &IrRef, ops: &[bool]) -> bool {
    use IrKind::*;
    if crate::ir::named_like_var(ir) {
        return true;
    }
    match &ir.kind {
        Var(_) | PrimedVar(_) | Prime(_) | SubstPrime(..) | Unchanged(_) | Enabled(_)
        | BoxAction(..) | AngleAction(..) | Always(_) | Eventually(_) | LeadsTo(..) | WF(..)
        | SF(..) | TemporalExists(..) | TemporalForall(..) | Cdot(..) => true,
        Call(id, args) => {
            ops.get(*id).copied().unwrap_or(true)
                || args.iter().any(|a| uses_state(a, ops))
                || var_name_clash(ir, *id)
        }
        // A user override: the arguments' levels and its minLevel
        // (SymbolNodeValueLookupProvider.getLevelBound).
        Builtin(b, args) if b.user_level().is_some() => {
            b.user_level().unwrap() >= 1 || args.iter().any(|a| uses_state(a, ops))
        }
        // TLCGet is annotated minLevel = 1 (@Evaluation in TLCGetSet.java): it
        // is never part of a precomputed constant definition.
        Builtin(Bi::TLCGet, _) => true,
        Builtin(Bi::Trace, _) => true,
        // CounterExample and _TLCState are annotated minLevel = 1 as well.
        Builtin(Bi::CounterExample, _) | Builtin(Bi::TLCTraceState, _) => true,
        // PickSuccessor has minLevel = ActionLevel; TLCEvalDefinition cannot be
        // evaluated while Java processes the constant definitions (no spec
        // processor yet).
        Builtin(Bi::PickSuccessor, _) | Builtin(Bi::TLCEvalDefinition, _) => true,
        RecFcn(id) | OpRef(id) => ops.get(*id).copied().unwrap_or(true),
        StackOverflow(Some(c)) => uses_state(c, ops),
        _ => {
            let mut any = false;
            for_children(ir, &mut |c| any |= uses_state(c, ops));
            any
        }
    }
}

/// Visit direct children of an IR node.
pub fn for_children(ir: &IrRef, f: &mut dyn FnMut(&IrRef)) {
    use IrKind::*;
    match &ir.kind {
        Builtin(_, a)
        | And(a)
        | Or(a)
        | SetEnum(a)
        | Tuple(a)
        | Times(a)
        | Record(_, a)
        | RecordSet(_, a)
        | Call(_, a)
        | CallLocal(_, a) => a.iter().for_each(&mut *f),
        ApplyOp(g, a) => {
            f(g);
            a.iter().for_each(&mut *f);
        }
        Not(a)
        | Prime(a)
        | Unchanged(a)
        | Enabled(a)
        | Always(a)
        | Eventually(a)
        | Lambda(_, a)
        | ChooseUnbounded(a)
        | TemporalExists(_, a)
        | TemporalForall(_, a)
        | Closed(a, _)
        | SubstPrime(_, a, _)
        | SubstRef(_, a) => f(a),
        Implies(a, b)
        | Equiv(a, b)
        | Eq(a, b)
        | Neq(a, b)
        | In(a, b)
        | NotIn(a, b)
        | FunSet(a, b)
        | FunApp(a, b)
        | BoxAction(a, b)
        | AngleAction(a, b)
        | LeadsTo(a, b)
        | WF(a, b)
        | SF(a, b)
        | Cdot(a, b) => {
            f(a);
            f(b);
        }
        If(a, b, c) => {
            f(a);
            f(b);
            f(c);
        }
        Case(arms, o) => {
            for (a, b) in arms {
                f(a);
                f(b);
            }
            if let Some(o) = o {
                f(o);
            }
        }
        Let(defs, b) => {
            for d in defs.iter() {
                f(&d.body);
                if let Some((bs, fb)) = &d.fcn {
                    bs.iter().for_each(|x| f(x.set()));
                    f(fb);
                }
            }
            f(b);
        }
        Forall(bs, b) | Exists(bs, b) | FunDef(bs, b) | SetMap(b, bs) => {
            bs.iter().for_each(|x| f(x.set()));
            f(b);
        }
        Choose(bd, b) | SetFilter(bd, b) => {
            f(bd.set());
            f(b);
        }
        Except(g, ups) => {
            f(g);
            for (path, val) in ups {
                for pe in path {
                    if let PathElem::Index(i) = pe {
                        f(i);
                    }
                }
                f(val);
            }
        }
        _ => {}
    }
}

/// Compute and store the primed flag for an IR tree.
pub fn primed(ir: &IrRef, ops: &[bool]) -> bool {
    use IrKind::*;
    let p = match &ir.kind {
        Lit(_) | Var(_) | Local(_) | OpRef(_) | BuiltinRef(_) | LocalOpRef(_) => false,
        PrimedVar(_) | Prime(_) | SubstPrime(..) | Unchanged(_) | Enabled(_) | BoxAction(..)
        | AngleAction(..) => {
            // still visit children to set their flags
            visit_children(ir, ops);
            true
        }
        RecFcn(id) => ops.get(*id).copied().unwrap_or(false),
        Call(id, args) => {
            let mut p = ops.get(*id).copied().unwrap_or(false);
            for a in args {
                p |= primed(a, ops);
            }
            p
        }
        CallLocal(_, args) => {
            for a in args {
                primed(a, ops);
            }
            true
        }
        Builtin(b, _) if b.user_level().is_some_and(|l| l >= 2) => {
            visit_children(ir, ops);
            true
        }
        StackOverflow(Some(c)) => primed(c, ops),
        _ => visit_children(ir, ops),
    };
    ir.primed.store(p, std::sync::atomic::Ordering::Relaxed);
    p
}

fn visit_children(ir: &IrRef, ops: &[bool]) -> bool {
    use IrKind::*;
    let mut p = false;
    let mut v = |x: &IrRef| p |= primed(x, ops);
    match &ir.kind {
        Builtin(_, a)
        | And(a)
        | Or(a)
        | SetEnum(a)
        | Tuple(a)
        | Times(a)
        | Record(_, a)
        | RecordSet(_, a)
        | Call(_, a)
        | CallLocal(_, a) => a.iter().for_each(&mut v),
        ApplyOp(f, a) => {
            v(f);
            a.iter().for_each(&mut v);
        }
        Not(a)
        | Prime(a)
        | Unchanged(a)
        | Enabled(a)
        | Always(a)
        | Eventually(a)
        | Lambda(_, a)
        | ChooseUnbounded(a)
        | TemporalExists(_, a)
        | TemporalForall(_, a)
        | Closed(a, _)
        | SubstPrime(_, a, _)
        | SubstRef(_, a) => v(a),
        Implies(a, b)
        | Equiv(a, b)
        | Eq(a, b)
        | Neq(a, b)
        | In(a, b)
        | NotIn(a, b)
        | FunSet(a, b)
        | FunApp(a, b)
        | BoxAction(a, b)
        | AngleAction(a, b)
        | LeadsTo(a, b)
        | WF(a, b)
        | SF(a, b)
        | Cdot(a, b) => {
            v(a);
            v(b);
        }
        If(a, b, c) => {
            v(a);
            v(b);
            v(c);
        }
        Case(arms, o) => {
            for (a, b) in arms {
                v(a);
                v(b);
            }
            if let Some(o) = o {
                v(o);
            }
        }
        Let(defs, b) => {
            for d in defs.iter() {
                v(&d.body);
                if let Some((bs, fb)) = &d.fcn {
                    bs.iter().for_each(|x| v(x.set()));
                    v(fb);
                }
            }
            v(b);
        }
        Forall(bs, b) | Exists(bs, b) | FunDef(bs, b) | SetMap(b, bs) => {
            bs.iter().for_each(|x| v(x.set()));
            v(b);
        }
        Choose(bd, b) | SetFilter(bd, b) => {
            v(bd.set());
            v(b);
        }
        Except(f, ups) => {
            v(f);
            for (path, val) in ups {
                for pe in path {
                    if let PathElem::Index(i) = pe {
                        v(i);
                    }
                }
                v(val);
            }
        }
        _ => {}
    }
    p
}

pub fn eval_error_from_compile(e: &CompileError) -> EvalError {
    EvalError::new(e.msg.clone())
}

/// Debugger information about IR nodes, recorded while compiling with
/// `-debugger`: the names of the environment slots visible at a node (for
/// the frames' `Context`) and which literals are numerals or strings
/// (leaves `DebugTool` does not stop at).
mod debug_info {
    use super::ScopeEnt;
    use crate::ir::IrRef;
    use std::collections::HashMap;
    use std::hash::BuildHasherDefault;
    use std::sync::{Arc, RwLock};
    use tla_front::ast::Span;

    /// Hashes node addresses (Fibonacci hashing).
    #[derive(Default)]
    pub(super) struct PtrHasher(u64);
    impl std::hash::Hasher for PtrHasher {
        fn finish(&self) -> u64 {
            self.0
        }
        fn write(&mut self, b: &[u8]) {
            for x in b {
                self.0 = (self.0 ^ *x as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            }
        }
        fn write_usize(&mut self, x: usize) {
            self.0 = (x as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
    }

    pub(super) type Map<V> = HashMap<usize, V, BuildHasherDefault<PtrHasher>>;

    pub(super) const LEAF: u8 = 1;
    pub(super) const TRANSPARENT: u8 = 2;
    pub(super) const LABELS: u8 = 4;
    pub(super) const SUBST: u8 = 8;

    #[derive(Default, Clone)]
    pub(super) struct Info {
        pub names: Map<Arc<Vec<String>>>,
        pub flags: Map<u8>,
        pub labels: Map<Vec<(Span, u32)>>,
        last: Option<Arc<Vec<String>>>,
        /// Keep the nodes alive so their addresses stay unique.
        keep: Vec<IrRef>,
    }

    pub(super) static INFO: RwLock<Option<Arc<Info>>> = RwLock::new(None);
    static GEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

    thread_local! {
        static CACHE: std::cell::RefCell<(u64, Option<Arc<Info>>)> = const { std::cell::RefCell::new((u64::MAX, None)) };
    }

    pub(super) fn update(f: impl FnOnce(&mut Info)) {
        let mut g = INFO.write().unwrap_or_else(|e| e.into_inner());
        let info = Arc::make_mut(g.get_or_insert_with(|| Arc::new(Info::default())));
        f(info);
        GEN.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }

    pub(super) fn reset() {
        *INFO.write().unwrap_or_else(|e| e.into_inner()) = None;
        GEN.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }

    /// The information (cached per thread: read without locking).
    pub(super) fn with<R>(f: impl FnOnce(Option<&Info>) -> R) -> R {
        let gen = GEN.load(std::sync::atomic::Ordering::Acquire);
        CACHE.with(|c| {
            let mut c = c.borrow_mut();
            if c.0 != gen {
                *c = (gen, INFO.read().unwrap_or_else(|e| e.into_inner()).clone());
            }
            f(c.1.as_deref())
        })
    }

    fn keep(info: &mut Info, ir: &IrRef) {
        info.keep.push(ir.clone());
    }

    pub(super) fn record(ir: &IrRef, scope: &[ScopeEnt], leaf: bool) {
        update(|info| {
            let key = Arc::as_ptr(ir) as usize;
            let same = info.last.as_ref().is_some_and(|l| {
                l.len() == scope.len() && l.iter().zip(scope).all(|(a, b)| *a == b.name)
            });
            let names = if same {
                info.last.clone().unwrap()
            } else {
                let n = Arc::new(scope.iter().map(|e| e.name.clone()).collect::<Vec<_>>());
                info.last = Some(n.clone());
                n
            };
            info.names.insert(key, names);
            if leaf {
                *info.flags.entry(key).or_default() |= LEAF;
            }
            keep(info, ir);
        })
    }

    /// The labels (`L:: e`) whose body is `ir` (outermost first).
    pub(super) fn label(ir: &IrRef, span: Span, module: u32) {
        update(|info| {
            let key = Arc::as_ptr(ir) as usize;
            info.labels
                .entry(key)
                .or_default()
                .insert(0, (span, module));
            *info.flags.entry(key).or_default() |= LABELS;
            keep(info, ir);
        })
    }

    pub(super) fn subst(ir: &IrRef) {
        update(|info| {
            *info.flags.entry(Arc::as_ptr(ir) as usize).or_default() |= SUBST;
            keep(info, ir);
        })
    }

    pub(super) fn transparent(ir: &IrRef) {
        update(|info| {
            *info.flags.entry(Arc::as_ptr(ir) as usize).or_default() |= TRANSPARENT;
            keep(info, ir);
        })
    }
}

/// The labels whose body is `ir` (span and module, outermost first).
pub fn labels_of(ir: &IrRef) -> Vec<(Span, u32)> {
    debug_info::with(|i| {
        i.and_then(|i| i.labels.get(&(Arc::as_ptr(ir) as usize)))
            .cloned()
            .unwrap_or_default()
    })
}

/// The debugger's flags of `ir` (see `debug_flag_*`).
pub fn debug_flags(ir: &IrRef) -> u8 {
    debug_info::with(|i| {
        i.and_then(|i| i.flags.get(&(Arc::as_ptr(ir) as usize)).copied())
            .unwrap_or(0)
    })
}
pub const DEBUG_LEAF: u8 = debug_info::LEAF;
pub const DEBUG_TRANSPARENT: u8 = debug_info::TRANSPARENT;
pub const DEBUG_LABELS: u8 = debug_info::LABELS;

/// Mark `ir` as a node SANY does not have (a configuration name, the list
/// of initial predicates): the debugger stops at its parts only.
pub fn mark_transparent(ir: &IrRef) {
    if crate::debug::configured() {
        debug_info::transparent(ir);
    }
}

/// A configuration substitution `c <- d` (`ir` refers to `d` in place of
/// `c`): TLC evaluates `d`'s definition at each reference (the frames of its
/// body), even if `d` is a constant definition whose value is cached.
pub const DEBUG_SUBST: u8 = debug_info::SUBST;

fn mark_subst(ir: IrRef) -> IrRef {
    if crate::debug::configured() && matches!(ir.kind, IrKind::Call(_, ref a) if a.is_empty()) {
        debug_info::subst(&ir);
    }
    ir
}

pub fn is_transparent(ir: &IrRef) -> bool {
    debug_flags(ir) & DEBUG_TRANSPARENT != 0
}

/// Forget the debugger information of a previous compilation.
pub fn reset_debug_info() {
    debug_info::reset();
}

/// The names of the environment slots visible at `ir` (outermost first).
pub fn scope_names(ir: &IrRef) -> Option<Arc<Vec<String>>> {
    debug_info::with(|i| i.and_then(|i| i.names.get(&(Arc::as_ptr(ir) as usize)).cloned()))
}

/// SANY's `SyntaxTreeNode.getHumanReadableImage` of a parameter declaration:
/// its tokens concatenated (`F(_,_)`, `_++_`, `-._`, `_^#`).
fn param_image(p: &ast::Param) -> String {
    match p {
        ast::Param::Ident(s) => s.clone(),
        ast::Param::Op(s, n) if s.chars().all(|c| c.is_alphanumeric() || c == '_') => {
            format!("{}({})", s, vec!["_"; *n].join(","))
        }
        ast::Param::Op(s, 2) => format!("_{}_", s),
        ast::Param::Op(s, _) if matches!(s.as_str(), "^+" | "^*" | "^#") => format!("_{}", s),
        ast::Param::Op(s, _) => format!("{}_", s),
    }
}

/// The value of an operator body that is a numeral or a string: Java's
/// `lookup` of a user-defined operator (also one with parameters, a LAMBDA)
/// returns its body's tool object, which `SpecProcessor.processConstants`
/// sets for exactly these nodes. So such an operator passed as an argument is
/// the value itself, not an operator (`SelectSeq(s, LAMBDA x : 1)` reports
/// "should be a operator, but instead it is:\n1").
fn literal_body(e: &ast::Expr) -> Option<Value> {
    match &e.kind {
        ExprKind::Num(n) => n.parse::<i32>().ok().map(Value::Int),
        ExprKind::Str(s) => Some(Value::str(s)),
        _ => None,
    }
}

/// Is the literal `ir` an `OpApplNode` in SANY (TRUE, FALSE, a constant)
/// rather than a numeral or a string?
pub fn lit_is_appl(ir: &IrRef) -> bool {
    if ir.span == Span::default() {
        return false;
    }
    debug_flags(ir) & DEBUG_LEAF == 0
}

/// Is `ir` an `OpApplNode` in SANY's semantic graph (the nodes
/// `getInitStatesAppl`/`getNextStatesAppl` handle)?
pub fn is_appl_node(ir: &IrRef) -> bool {
    use IrKind::*;
    match &ir.kind {
        Lit(_) => lit_is_appl(ir),
        Let(..) | Closed(..) | SubstPrime(..) | OpRef(_) | BuiltinRef(_) | LocalOpRef(_)
        | Lambda(..) => false,
        _ => true,
    }
}

/// Bound names for [`crate::ir::set_param_names`].
fn bound_names(bs: &[ast::Bound]) -> Vec<(bool, Vec<String>)> {
    bs.iter()
        .map(|b| match &b.pat {
            ast::BoundPat::Names(ns) => (false, ns.iter().map(|n| n.to_string()).collect()),
            ast::BoundPat::Tuple(ns) => (true, ns.iter().map(|n| n.to_string()).collect()),
        })
        .collect()
}

thread_local! {
    /// Names resolved in the local scope while compiling a LET function
    /// definition's body (does it refer to itself, i.e. `OPCODE_rfs`?).
    static LOOKED_UP: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

/// Set `LetDef::recursive` of the definitions of a LET that can reach
/// themselves through the local names they refer to (`refs`, which include
/// references from nested LETs; a shadowing name only adds a check).
fn mark_let_recursive(lets: &mut [LetDef], refs: &[Vec<String>]) {
    let n = lets.len();
    let edges: Vec<Vec<usize>> = refs
        .iter()
        .map(|r| {
            (0..n)
                .filter(|&j| r.iter().any(|x| *x == lets[j].name))
                .collect()
        })
        .collect();
    for i in 0..n {
        let mut seen = vec![false; n];
        let mut stack = edges[i].clone();
        while let Some(j) = stack.pop() {
            if j == i {
                lets[i].recursive = true;
                break;
            }
            if !std::mem::replace(&mut seen[j], true) {
                stack.extend(edges[j].iter().copied());
            }
        }
    }
}

/// Set `OpInfo::recursive` of the definitions in a cycle of references
/// (strongly connected components of the reference graph, Tarjan).
fn mark_recursive(spec: &mut Spec) {
    let n = spec.ops.len();
    let mut edges: Vec<Vec<OpId>> = vec![vec![]; n];
    for (i, op) in spec.ops.iter().enumerate() {
        let mut seen = std::collections::HashSet::new();
        let mut out = vec![];
        let mut stack: Vec<IrRef> = vec![];
        if let Some(b) = &op.body {
            stack.push(b.clone());
        }
        if let Some((bs, b)) = &op.fcn {
            stack.push(b.clone());
            stack.extend(bs.iter().map(|x| x.set().clone()));
        }
        while let Some(ir) = stack.pop() {
            if !seen.insert(Arc::as_ptr(&ir) as *const u8 as usize) {
                continue;
            }
            match &ir.kind {
                IrKind::Call(j, _) | IrKind::OpRef(j) | IrKind::RecFcn(j) => out.push(*j),
                _ => {}
            }
            for_children(&ir, &mut |c| stack.push(c.clone()));
        }
        out.sort_unstable();
        out.dedup();
        edges[i] = out;
    }
    // Iterative Tarjan.
    const NONE: usize = usize::MAX;
    let mut index = vec![NONE; n];
    let mut low = vec![0usize; n];
    let mut on = vec![false; n];
    let mut st: Vec<usize> = vec![];
    let mut next = 0usize;
    let mut rec = vec![false; n];
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        let mut work: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        st.push(root);
        on[root] = true;
        while let Some(&mut (v, ref mut k)) = work.last_mut() {
            if *k < edges[v].len() {
                let w = edges[v][*k];
                *k += 1;
                if index[w] == NONE {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    st.push(w);
                    on[w] = true;
                    work.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            work.pop();
            if let Some(&(u, _)) = work.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == index[v] {
                let mut comp = vec![];
                loop {
                    let w = st.pop().unwrap();
                    on[w] = false;
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                let cyclic = comp.len() > 1 || edges[v].contains(&v);
                for w in comp {
                    rec[w] = cyclic;
                }
            }
        }
    }
    for (op, r) in spec.ops.iter_mut().zip(rec) {
        op.recursive = r;
    }
}

/// Does `ir` refer to the function definition `id` (`RecFcn(id)`)?
fn refers_to(ir: &IrRef, id: OpId) -> bool {
    if matches!(&ir.kind, IrKind::RecFcn(i) | IrKind::OpRef(i) if *i == id)
        || matches!(&ir.kind, IrKind::Call(i, _) if *i == id)
    {
        return true;
    }
    let mut any = false;
    for_children(ir, &mut |c| any = any || refers_to(c, id));
    any
}

/// `Boolean.getBoolean("tlc2.tool.impl.SpecProcessor.allowCyclicRedefinitions")`.
fn allow_cyclic_redefinitions() -> bool {
    crate::checkpoint::system_property("tlc2.tool.impl.SpecProcessor.allowCyclicRedefinitions")
        .is_some_and(|v| v.eq_ignore_ascii_case("true"))
}

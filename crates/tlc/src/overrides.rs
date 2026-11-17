//! User-supplied operator overrides: the port of `tlc2.overrides`
//! (`ITLCOverrides`, `@TLAPlusOperator`, `@Evaluation`, `@TLAPlusCallable`)
//! and of the classes named like a TLA+ module (`TLAClass.loadClass`), as
//! loaded by `SpecProcessor.processModuleOverrides`.
//!
//! Java TLC lets users replace the definition of a TLA+ operator with a Java
//! method found on the classpath. The Rust port does not run Java classes;
//! instead, a program embedding the `tlc` crate registers native Rust
//! functions with the same semantics:
//!
//! | Java | Rust |
//! |---|---|
//! | `tlc2.overrides.TLCOverrides` / `-Dtlc2.overrides.TLCOverrides=a:b` (classes implementing `ITLCOverrides`) | [`UserOverrides`] (passed per run in [`crate::driver::Options::user_overrides`]) |
//! | a class returned by `ITLCOverrides.get()` | [`OverrideSet`] |
//! | `@TLAPlusOperator(identifier, module, minLevel, warn)` static method on `Value`s (`MethodValue`) | [`TlaPlusOperator`] |
//! | `@Evaluation(definition, module, minLevel, warn, silent, priority)` method receiving `Tool`, the argument expressions, `Context`, `s0`, `s1`, `control`, `CostModel` (`EvaluatingValue`, `PriorityEvaluatingValue`) | [`Evaluation`] with an [`EvalContext`] |
//! | `@TLAPlusCallable(definition, module, minLevel, warn)` (`CallableValue`) | [`TlaPlusCallable`] |
//! | a class named like a TLA+ module, e.g. `UserModuleOverride.class` next to the spec | [`ModuleOverride`] |
//!
//! Validation, the messages (`TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED`,
//! `_MISMATCH`, `_MODULE_MISMATCH`, `_IDENTIFIER_MISMATCH`, with Java's
//! parameters and message/warning classes), the precedence over TLC's
//! built-in overrides, levels and error wrapping follow Java; see
//! `docs/PORTING.md`, "User overrides".
//!
//! Registering nothing costs nothing: the definitions compile as before, and
//! the evaluator only meets user overrides where a definition was replaced.

use crate::builtins::{Bi, UserRef};
use crate::compile::Spec;
use crate::ec;
use crate::eval::{Env, StateView};
use crate::ir::{IrRef, OpId};
use crate::value::{EvalError, Value};
use std::collections::HashMap;
use std::sync::Arc;
use tla_front::ast::{DefKind, OpDef, Unit};
use tla_front::ModuleSet;

/// `tlc2.tool.EvalControl`: the `control` flags passed to an
/// [`Evaluation`] ([`EvalContext::control`]).
pub mod eval_control {
    pub const CLEAR: i32 = 0;
    pub const KEEP_LAZY: i32 = 1;
    pub const PRIMED: i32 = 1 << 1;
    pub const ENABLED: i32 = 1 << 2;
    pub const INIT: i32 = 1 << 3;
    pub const CONST: i32 = 1 << 4;
}

/// A value-level operator: the evaluated arguments to the result.
pub type OperatorFn = dyn Fn(&[Value]) -> Result<Value, EvalError> + Send + Sync;
/// An evaluation-level operator. `Ok(None)` is Java's `null`: TLC evaluates
/// the TLA+ definition instead (or the next `@Evaluation` of the
/// definition, by priority).
pub type EvaluationFn =
    dyn for<'a, 'b> Fn(&'a mut EvalContext<'b>) -> Result<Option<Value>, EvalError> + Send + Sync;
/// The `java.util.concurrent.Callable` a [`TlaPlusCallable`] returns.
pub type Callable = Box<dyn FnOnce() -> Result<(), EvalError> + Send>;
/// A `@TLAPlusCallable` method: the evaluated arguments to a callable.
pub type CallableFn = dyn Fn(&[Value]) -> Result<Callable, EvalError> + Send + Sync;

/// An error raised by an override that Java's `MethodValue` passes through
/// unchanged (an `EvalException`); any other error ([`runtime_error`],
/// [`EvalError::new`], a panic) is reported as
/// `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` with the override's signature.
/// `@Evaluation` and `@TLAPlusCallable` overrides wrap every error.
pub fn eval_exception(msg: impl Into<String>) -> EvalError {
    let mut e = EvalError::new(msg);
    e.eval_exception = true;
    e
}

/// An error like a Java `RuntimeException` thrown by an override.
pub fn runtime_error(msg: impl Into<String>) -> EvalError {
    EvalError::new(msg)
}

fn params(n: usize) -> String {
    vec!["Value"; n].join(",")
}

/// `@TLAPlusOperator`: replaces the definition `identifier` of `module` by a
/// function of the evaluated arguments (`MethodValue`). The arity must equal
/// the definition's (Java: the method's parameter count), otherwise TLC
/// warns (`TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MISMATCH`) and keeps the
/// definition.
#[derive(Clone)]
pub struct TlaPlusOperator {
    pub identifier: String,
    pub module: String,
    pub arity: usize,
    /// `minLevel` (0 constant, 1 state, 2 action, 3 temporal).
    pub min_level: u8,
    /// `warn`: report mismatches and the loaded override.
    pub warn: bool,
    /// Java's `Method.toString()` (shown in messages); default
    /// `<set>::<identifier>(Value,...)`.
    pub signature: Option<String>,
    f: Arc<OperatorFn>,
}

impl TlaPlusOperator {
    pub fn new(
        identifier: &str,
        module: &str,
        arity: usize,
        f: impl Fn(&[Value]) -> Result<Value, EvalError> + Send + Sync + 'static,
    ) -> Self {
        TlaPlusOperator {
            identifier: identifier.to_string(),
            module: module.to_string(),
            arity,
            min_level: 0,
            warn: true,
            signature: None,
            f: Arc::new(f),
        }
    }
    pub fn min_level(mut self, level: u8) -> Self {
        self.min_level = level;
        self
    }
    pub fn warn(mut self, warn: bool) -> Self {
        self.warn = warn;
        self
    }
    pub fn signature(mut self, sig: &str) -> Self {
        self.signature = Some(sig.to_string());
        self
    }
}

/// `@Evaluation`: replaces the definition `definition` of `module` by a
/// function that receives the unevaluated arguments and the states
/// (`EvaluatingValue`). Several evaluations of one definition are tried by
/// increasing `priority` until one returns a value
/// (`PriorityEvaluatingValue`); if all return `None`, TLC evaluates the TLA+
/// definition.
#[derive(Clone)]
pub struct Evaluation {
    pub definition: String,
    pub module: String,
    pub min_level: u8,
    pub warn: bool,
    /// `silent`: no message when loaded.
    pub silent: bool,
    pub priority: i32,
    /// Java's `Method.toString()`; default `<set>::<definition>(EvalContext)`.
    pub signature: Option<String>,
    f: Arc<EvaluationFn>,
}

impl Evaluation {
    pub fn new(
        definition: &str,
        module: &str,
        f: impl for<'a, 'b> Fn(&'a mut EvalContext<'b>) -> Result<Option<Value>, EvalError>
            + Send
            + Sync
            + 'static,
    ) -> Self {
        Evaluation {
            definition: definition.to_string(),
            module: module.to_string(),
            min_level: 0,
            warn: true,
            silent: false,
            priority: 100,
            signature: None,
            f: Arc::new(f),
        }
    }
    pub fn min_level(mut self, level: u8) -> Self {
        self.min_level = level;
        self
    }
    pub fn warn(mut self, warn: bool) -> Self {
        self.warn = warn;
        self
    }
    pub fn silent(mut self, silent: bool) -> Self {
        self.silent = silent;
        self
    }
    pub fn priority(mut self, priority: i32) -> Self {
        self.priority = priority;
        self
    }
    pub fn signature(mut self, sig: &str) -> Self {
        self.signature = Some(sig.to_string());
        self
    }
}

/// `@TLAPlusCallable`: the definition evaluates to TRUE after the function
/// has turned the evaluated arguments into a callable, which TLC attaches
/// to the successor state `s1` (`TLCState.setCallable`). Only the simulator
/// runs the callable of the successor it selects, and only for a successor
/// that is a complete state (TLC's work state does not carry its callable
/// over to the successor's copy), as for `TLCExt!TLCDefer`.
#[derive(Clone)]
pub struct TlaPlusCallable {
    pub definition: String,
    pub module: String,
    pub min_level: u8,
    pub warn: bool,
    pub signature: Option<String>,
    f: Arc<CallableFn>,
}

impl TlaPlusCallable {
    pub fn new(
        definition: &str,
        module: &str,
        f: impl Fn(&[Value]) -> Result<Callable, EvalError> + Send + Sync + 'static,
    ) -> Self {
        TlaPlusCallable {
            definition: definition.to_string(),
            module: module.to_string(),
            min_level: 0,
            warn: true,
            signature: None,
            f: Arc::new(f),
        }
    }
    pub fn min_level(mut self, level: u8) -> Self {
        self.min_level = level;
        self
    }
    pub fn warn(mut self, warn: bool) -> Self {
        self.warn = warn;
        self
    }
    pub fn signature(mut self, sig: &str) -> Self {
        self.signature = Some(sig.to_string());
        self
    }
}

#[derive(Clone)]
enum Method {
    Operator(TlaPlusOperator),
    Evaluation(Evaluation),
    Callable(TlaPlusCallable),
}

/// A class listed by `ITLCOverrides.get()`: annotated methods, in the
/// order Java's `Class.getDeclaredMethods()` returns them.
#[derive(Clone)]
pub struct OverrideSet {
    /// `Class.getName()` (shown by `@TLAPlusOperator` messages).
    pub name: String,
    /// `Class.getResource(<simple name>.class)` (shown by `@Evaluation` and
    /// `@TLAPlusCallable` messages); default: `name`.
    pub resource: Option<String>,
    methods: Vec<Method>,
}

impl OverrideSet {
    pub fn new(name: &str) -> Self {
        OverrideSet {
            name: name.to_string(),
            resource: None,
            methods: vec![],
        }
    }
    pub fn resource(mut self, r: &str) -> Self {
        self.resource = Some(r.to_string());
        self
    }
    pub fn operator(mut self, o: TlaPlusOperator) -> Self {
        self.methods.push(Method::Operator(o));
        self
    }
    pub fn evaluation(mut self, e: Evaluation) -> Self {
        self.methods.push(Method::Evaluation(e));
        self
    }
    pub fn callable(mut self, c: TlaPlusCallable) -> Self {
        self.methods.push(Method::Callable(c));
        self
    }
    fn resource_str(&self) -> &str {
        self.resource.as_deref().unwrap_or(&self.name)
    }
}

/// A method of a [`ModuleOverride`] (a public static method of the class).
#[derive(Clone)]
pub struct ModuleMethod {
    /// The operator name (Java: `TLARegistry.mapName(method name)`).
    pub name: String,
    pub arity: usize,
    pub signature: Option<String>,
    f: Arc<OperatorFn>,
}

/// A class named like a TLA+ module (`TLAClass.loadClass(moduleName)`):
/// each method overrides the definition of the same name and arity that the
/// root module sees and `module` defines; the others are reported as
/// mismatches.
#[derive(Clone)]
pub struct ModuleOverride {
    pub module: String,
    /// The class file's URL (`getResource`); default: the module name.
    pub resource: Option<String>,
    methods: Vec<ModuleMethod>,
}

impl ModuleOverride {
    pub fn new(module: &str) -> Self {
        ModuleOverride {
            module: module.to_string(),
            resource: None,
            methods: vec![],
        }
    }
    pub fn resource(mut self, r: &str) -> Self {
        self.resource = Some(r.to_string());
        self
    }
    /// Add a method (`signature`: Java's `Method.toString()`, default
    /// `<module>::<name>(Value,...)`).
    pub fn method(
        mut self,
        name: &str,
        arity: usize,
        signature: Option<&str>,
        f: impl Fn(&[Value]) -> Result<Value, EvalError> + Send + Sync + 'static,
    ) -> Self {
        self.methods.push(ModuleMethod {
            name: name.to_string(),
            arity,
            signature: signature.map(str::to_string),
            f: Arc::new(f),
        });
        self
    }
}

/// The user overrides of a TLC run: module classes (processed first, like
/// Java), then the override sets in order (Java: the classes of the
/// `ITLCOverrides` indexes, after TLC's built-in ones).
#[derive(Clone, Default)]
pub struct UserOverrides {
    modules: Vec<ModuleOverride>,
    sets: Vec<OverrideSet>,
}

impl std::fmt::Debug for UserOverrides {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("UserOverrides")
            .field(
                "modules",
                &self.modules.iter().map(|m| &m.module).collect::<Vec<_>>(),
            )
            .field(
                "sets",
                &self.sets.iter().map(|s| &s.name).collect::<Vec<_>>(),
            )
            .finish()
    }
}

impl UserOverrides {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn set(mut self, s: OverrideSet) -> Self {
        self.sets.push(s);
        self
    }
    pub fn module(mut self, m: ModuleOverride) -> Self {
        self.modules.push(m);
        self
    }
    pub fn add_set(&mut self, s: OverrideSet) {
        self.sets.push(s);
    }
    pub fn add_module(&mut self, m: ModuleOverride) {
        self.modules.push(m);
    }
    /// Append all overrides of `other` (after this one's).
    pub fn extend(&mut self, other: UserOverrides) {
        self.modules.extend(other.modules);
        self.sets.extend(other.sets);
    }
    pub fn is_empty(&self) -> bool {
        self.modules.is_empty() && self.sets.is_empty()
    }
}

// ------------------------------------------------------------ resolution

/// A message of `processModuleOverrides`, printed after "Starting...".
#[derive(Clone, Debug)]
pub struct LoadMessage {
    /// `MP.printWarning` (else `MP.printMessage`).
    pub warning: bool,
    pub code: i32,
    pub params: Vec<String>,
}

/// One element of a (priority) chain of evaluations.
#[derive(Clone)]
pub(crate) enum Handle {
    User(Arc<EvaluationFn>),
    /// TLC's built-in `@Evaluation` (e.g. `TLCGet`).
    Builtin(Bi),
}

#[derive(Clone)]
pub(crate) enum Kind {
    Operator {
        f: Arc<OperatorFn>,
        sig: String,
    },
    Evaluation {
        /// Sorted by priority (stable, in Java's insertion order).
        handles: Vec<(i32, Handle)>,
        /// `md` of the (Priority)EvaluatingValue: the method shown when an
        /// error is wrapped.
        sig: String,
        /// A `PriorityEvaluatingValue` (more evaluations are added to it).
        priority: bool,
    },
    Callable {
        f: Arc<CallableFn>,
        sig: String,
    },
}

/// The override of a definition.
#[derive(Clone)]
pub struct Resolved {
    /// The definition's name.
    pub name: String,
    pub arity: usize,
    pub min_level: u8,
    pub(crate) kind: Kind,
}

impl Resolved {
    pub fn is_evaluation(&self) -> bool {
        matches!(self.kind, Kind::Evaluation { .. })
    }
}

/// The result of matching the user overrides against a spec's modules.
#[derive(Default)]
pub struct Resolution {
    /// (module defining the definition, definition name) -> override.
    pub(crate) map: HashMap<(String, String), Arc<Resolved>>,
    pub messages: Vec<LoadMessage>,
    /// `Assert.fail` while loading (`EC.GENERAL`: evaluations of one
    /// definition with different `minLevel`s).
    pub error: Option<(i32, Vec<String>)>,
}

impl Resolution {
    pub(crate) fn get(&self, module: &str, name: &str) -> Option<&Arc<Resolved>> {
        if self.map.is_empty() {
            return None;
        }
        self.map.get(&(module.to_string(), name.to_string()))
    }
    /// Print the messages (after "Starting..."); a warning that is an error
    /// (`-Dtlc2.output.MP.warning2error`) or a load failure ends the run.
    pub fn print(&self) -> Result<(), (i32, Vec<String>)> {
        for m in &self.messages {
            if m.warning {
                if let Err(w) = crate::mp::print_warning(m.code, &m.params) {
                    return Err((w.code, w.params));
                }
            } else {
                crate::mp::print_message(m.code, &m.params);
            }
        }
        match &self.error {
            Some(e) => Err(e.clone()),
            None => Ok(()),
        }
    }
}

/// `ModuleNode.getOpDef(name)`: a definition the module defines or imports
/// by EXTENDS: (defining module, definition).
fn find_def(
    ms: &ModuleSet,
    module: &str,
    name: &str,
    seen: &mut Vec<String>,
) -> Option<(String, std::rc::Rc<OpDef>)> {
    if seen.iter().any(|m| m == module) {
        return None;
    }
    seen.push(module.to_string());
    let md = ms.get(module)?;
    for u in &md.units {
        if let Unit::Def(d) = u {
            if d.name == name && !matches!(d.kind, DefKind::Inst { .. }) {
                return Some((module.to_string(), d.clone()));
            }
        }
    }
    for e in &md.extends {
        if let Some((m, d)) = find_def(ms, e, name, seen) {
            if !d.local {
                return Some((m, d));
            }
        }
    }
    None
}

/// The built-in override TLC has for a definition (as `compile.rs` uses it).
fn builtin_for(module: &str, name: &str) -> Option<Bi> {
    if tla_front::is_standard_module(module) || crate::builtins::has_community_overrides(module) {
        crate::builtins::override_for(module, name)
    } else {
        None
    }
}

fn java_method(sig: &str) -> String {
    format!("<Java Method: {}>", sig)
}

/// `SpecProcessor.processModuleOverrides` for the user's overrides.
pub fn resolve(user: &UserOverrides, ms: &ModuleSet) -> Resolution {
    let mut r = Resolution::default();
    let msg = |r: &mut Resolution, warning: bool, code: i32, params: Vec<String>| {
        r.messages.push(LoadMessage {
            warning,
            code,
            params,
        })
    };
    // 1. Classes named like a module (TLAClass.loadClass(modName)), in the
    // order of SANY's module table (dependencies first).
    let root_visible = |name: &str| find_def(ms, &ms.root, name, &mut vec![]);
    for mname in ms.order.iter().rev() {
        let Some(mo) = user.modules.iter().find(|m| m.module == *mname) else {
            continue;
        };
        let resource = mo.resource.clone().unwrap_or_else(|| mo.module.clone());
        let mut loaded: Vec<(String, Arc<Resolved>)> = vec![];
        for m in &mo.methods {
            let sig = m
                .signature
                .clone()
                .unwrap_or_else(|| format!("{}::{}({})", mo.module, m.name, params(m.arity)));
            // opname2arity: the root module's definitions originally
            // defined in this module.
            let arity = root_visible(&m.name)
                .filter(|(dm, _)| dm == mname)
                .map(|(_, d)| d.arity());
            if arity != Some(m.arity) {
                msg(
                    &mut r,
                    true,
                    ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MISMATCH,
                    vec![m.name.clone(), resource.clone(), java_method(&sig)],
                );
            } else {
                loaded.push((
                    m.name.clone(),
                    Arc::new(Resolved {
                        name: m.name.clone(),
                        arity: m.arity,
                        min_level: 0,
                        kind: Kind::Operator {
                            f: m.f.clone(),
                            sig: sig.clone(),
                        },
                    }),
                ));
                msg(
                    &mut r,
                    false,
                    ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED,
                    vec![m.name.clone(), resource.clone(), java_method(&sig)],
                );
            }
        }
        for (name, res) in loaded {
            r.map.insert((mname.clone(), name), res);
        }
    }
    // 2. The annotated methods of the override sets.
    for set in &user.sets {
        let resource = set.resource_str().to_string();
        for m in &set.methods {
            match m {
                Method::Evaluation(ev) => {
                    let sig = ev
                        .signature
                        .clone()
                        .unwrap_or_else(|| format!("{}::{}(EvalContext)", set.name, ev.definition));
                    let jm = java_method(&sig);
                    let qual = format!("{}!{}", ev.module, ev.definition);
                    if ms.get(&ev.module).is_none() {
                        if ev.warn {
                            msg(
                                &mut r,
                                false,
                                ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MODULE_MISMATCH,
                                vec![qual, resource.clone(), jm],
                            );
                        }
                        continue;
                    }
                    let Some((dm, d)) = find_def(ms, &ev.module, &ev.definition, &mut vec![])
                    else {
                        if ev.warn {
                            msg(
                                &mut r,
                                false,
                                ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_IDENTIFIER_MISMATCH,
                                vec![qual, resource.clone(), jm],
                            );
                        }
                        continue;
                    };
                    let key = (dm.clone(), d.name.clone());
                    let handle = (ev.priority, Handle::User(ev.f.clone()));
                    // The tool object the definition has so far.
                    let existing: Option<(u8, Kind)> = match r.map.get(&key) {
                        Some(e) => Some((e.min_level, e.kind.clone())),
                        None => builtin_for(&dm, &d.name).and_then(|b| {
                            crate::builtins::builtin_evaluation(b).map(|(lvl, prio)| {
                                (
                                    lvl,
                                    Kind::Evaluation {
                                        handles: vec![(prio, Handle::Builtin(b))],
                                        sig: String::new(),
                                        priority: false,
                                    },
                                )
                            })
                        }),
                    };
                    let kind = match existing {
                        Some((
                            lvl,
                            Kind::Evaluation {
                                mut handles,
                                sig: old_sig,
                                priority,
                            },
                        )) => {
                            if lvl != ev.min_level {
                                // PriorityEvaluatingValue: "TODO Specific error code."
                                r.error = Some((ec::GENERAL, vec![]));
                                return r;
                            }
                            if priority {
                                // PriorityEvaluatingValue.add
                                handles.push(handle);
                                handles.sort_by_key(|h| h.0);
                                Kind::Evaluation {
                                    handles,
                                    sig: old_sig,
                                    priority: true,
                                }
                            } else {
                                // new PriorityEvaluatingValue(m, ..., existing)
                                let mut hs = vec![handle];
                                hs.append(&mut handles);
                                hs.sort_by_key(|h| h.0);
                                Kind::Evaluation {
                                    handles: hs,
                                    sig: sig.clone(),
                                    priority: true,
                                }
                            }
                        }
                        _ => Kind::Evaluation {
                            handles: vec![handle],
                            sig: sig.clone(),
                            priority: false,
                        },
                    };
                    r.map.insert(
                        key,
                        Arc::new(Resolved {
                            name: d.name.clone(),
                            arity: d.arity(),
                            min_level: ev.min_level,
                            kind,
                        }),
                    );
                    if !ev.silent {
                        msg(
                            &mut r,
                            false,
                            ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED,
                            vec![qual, resource.clone(), jm],
                        );
                    }
                }
                Method::Callable(c) => {
                    let sig = c
                        .signature
                        .clone()
                        .unwrap_or_else(|| format!("{}::{}(Value...)", set.name, c.definition));
                    let jm = java_method(&sig);
                    let qual = format!("{}!{}", c.module, c.definition);
                    if ms.get(&c.module).is_none() {
                        if c.warn {
                            msg(
                                &mut r,
                                false,
                                ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MODULE_MISMATCH,
                                vec![qual, resource.clone(), jm],
                            );
                        }
                        continue;
                    }
                    let Some((dm, d)) = find_def(ms, &c.module, &c.definition, &mut vec![]) else {
                        if c.warn {
                            msg(
                                &mut r,
                                false,
                                ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_IDENTIFIER_MISMATCH,
                                vec![qual, resource.clone(), jm],
                            );
                        }
                        continue;
                    };
                    r.map.insert(
                        (dm, d.name.clone()),
                        Arc::new(Resolved {
                            name: d.name.clone(),
                            arity: d.arity(),
                            min_level: c.min_level,
                            kind: Kind::Callable {
                                f: c.f.clone(),
                                sig: sig.clone(),
                            },
                        }),
                    );
                    msg(
                        &mut r,
                        false,
                        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED,
                        vec![qual, resource.clone(), jm],
                    );
                }
                Method::Operator(o) => {
                    let sig = o.signature.clone().unwrap_or_else(|| {
                        format!("{}::{}({})", set.name, o.identifier, params(o.arity))
                    });
                    if ms.get(&o.module).is_none() {
                        if o.warn {
                            msg(
                                &mut r,
                                true,
                                ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MODULE_MISMATCH,
                                vec![o.identifier.clone(), o.module.clone(), sig],
                            );
                        }
                        continue;
                    }
                    let Some((dm, d)) = find_def(ms, &o.module, &o.identifier, &mut vec![]) else {
                        if o.warn {
                            msg(
                                &mut r,
                                true,
                                ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_IDENTIFIER_MISMATCH,
                                vec![o.identifier.clone(), o.module.clone(), sig],
                            );
                        }
                        continue;
                    };
                    let jm = java_method(&sig);
                    if d.arity() != o.arity {
                        if o.warn {
                            msg(
                                &mut r,
                                true,
                                ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_MISMATCH,
                                vec![d.name.clone(), set.name.clone(), jm],
                            );
                        }
                        continue;
                    }
                    if o.warn {
                        msg(
                            &mut r,
                            false,
                            ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED,
                            vec![d.name.clone(), set.name.clone(), jm],
                        );
                    }
                    r.map.insert(
                        (dm, d.name.clone()),
                        Arc::new(Resolved {
                            name: d.name.clone(),
                            arity: o.arity,
                            min_level: o.min_level,
                            kind: Kind::Operator {
                                f: o.f.clone(),
                                sig,
                            },
                        }),
                    );
                }
            }
        }
    }
    r
}

// --------------------------------------------------------------- runtime

/// An override as compiled into a spec (`Spec::user_ops`).
pub struct UserOp {
    pub(crate) op: Arc<Resolved>,
    /// The TLA+ definition (`EvaluatingValue.opDef`: `evalPure`, the name
    /// and location of an action).
    pub fallback: Option<OpId>,
}

impl UserOp {
    pub fn new(op: Arc<Resolved>, fallback: Option<OpId>) -> Self {
        UserOp { op, fallback }
    }
    pub fn name(&self) -> &str {
        &self.op.name
    }
    /// The `Bi` that refers to this entry (index `idx` of `Spec::user_ops`).
    pub fn bi(&self, idx: usize) -> Bi {
        let r = UserRef {
            idx: idx as u32,
            arity: self.op.arity as u16,
            level: self.op.min_level,
        };
        match self.op.kind {
            Kind::Operator { .. } => Bi::UserOp(r),
            Kind::Evaluation { .. } => Bi::UserEval(r),
            Kind::Callable { .. } => Bi::UserCallable(r),
        }
    }
}

fn panic_text(p: Box<dyn std::any::Any + Send>) -> String {
    p.downcast_ref::<String>()
        .cloned()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_else(|| "panic in an operator override".to_string())
}

fn guarded<T>(f: impl FnOnce() -> Result<T, EvalError>) -> Result<T, EvalError> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(r) => r,
        Err(p) => Err(runtime_error(panic_text(p))),
    }
}

/// `Assert.fail(EC.TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE, {md, e.getMessage()})`.
fn wrap_all(sig: &str, e: EvalError) -> EvalError {
    crate::modules::wrap_override(
        sig,
        EvalError {
            eval_exception: false,
            ..e
        },
    )
}

pub(crate) fn user_op(spec: &Spec, b: Bi) -> &UserOp {
    let (Bi::UserOp(r) | Bi::UserEval(r) | Bi::UserCallable(r)) = b else {
        unreachable!("not a user override")
    };
    &spec.user_ops[r.idx as usize]
}

/// `MethodValue.eval(Value[], int)`.
pub(crate) fn call_operator(spec: &Spec, b: Bi, args: &[Value]) -> Result<Value, EvalError> {
    let u = user_op(spec, b);
    let Kind::Operator { f, sig } = &u.op.kind else {
        unreachable!()
    };
    guarded(|| f(args)).map_err(|e| crate::modules::wrap_override(sig, e))
}

/// Where an `@Evaluation` applied by the state enumeration may bind
/// variables (`s1.bind`, or `s0.bind` of the partial initial state).
pub(crate) struct GenTarget<'a> {
    pub st: &'a mut Vec<Option<Value>>,
    /// The partial state is `s0` (initial states).
    pub init: bool,
    /// `Tool.enabled`: `s1` is a `TLCStateFun`, whose `bind(UniqueString,
    /// IValue)` throws.
    pub enabled: bool,
}

/// What an `@Evaluation` override receives: Java's `Tool` (to evaluate the
/// argument expressions and the TLA+ definition), the argument expressions
/// with their `Context`, the current state `s0`, the successor state `s1`
/// (possibly partial), `control` and the level.
pub struct EvalContext<'a> {
    spec: &'a Arc<Spec>,
    name: &'a str,
    args: &'a [IrRef],
    env: &'a Env,
    s0: StateView<'a>,
    s1: StateView<'a>,
    primed: bool,
    control: i32,
    fallback: Option<OpId>,
    target: Option<GenTarget<'a>>,
}

impl<'a> EvalContext<'a> {
    fn ctx(&self) -> crate::eval::Ctx<'_> {
        let (s0, s1) = match &self.target {
            Some(t) if t.init => (StateView::Partial(&t.st[..]), StateView::None),
            Some(t) => (self.s0, StateView::Partial(&t.st[..])),
            None => (self.s0, self.s1),
        };
        crate::eval::Ctx {
            spec: self.spec,
            s0,
            s1,
            primed: self.primed,
        }
    }

    /// The name of the overridden definition.
    pub fn definition(&self) -> &str {
        self.name
    }
    /// The number of arguments of the application.
    pub fn arg_count(&self) -> usize {
        self.args.len()
    }
    /// `tool.eval(args[i], c, s0, s1, control, cm)`.
    pub fn eval_arg(&self, i: usize) -> Result<Value, EvalError> {
        let arg = self
            .args
            .get(i)
            .ok_or_else(|| runtime_error(format!("No argument {} of {}", i, self.name)))?;
        crate::eval::eval(&self.ctx(), arg, self.env)
    }
    /// `tool.evalPure(opDef, args, c, s0, s1, control, cm)`: the value of
    /// the TLA+ definition applied to the arguments.
    pub fn eval_definition(&self) -> Result<Value, EvalError> {
        match self.fallback {
            Some(op) => crate::eval::eval_call_pub(&self.ctx(), op, self.args, self.env),
            None => Err(runtime_error(format!(
                "The definition of {} cannot be evaluated here",
                self.name
            ))),
        }
    }
    /// The names of the state variables (in TLC's order).
    pub fn variables(&self) -> Vec<String> {
        self.spec
            .vars
            .iter()
            .map(|v| v.as_str().to_string())
            .collect()
    }
    fn var(&self, name: &str) -> Option<usize> {
        self.spec.var_index(name)
    }
    /// The value of variable `name` in `s0` (None if it has none, e.g. in a
    /// partial initial state).
    pub fn s0_value(&self, name: &str) -> Option<Value> {
        let i = self.var(name)?;
        self.ctx().s0.get(i).cloned()
    }
    /// The value of variable `name` in `s1` (None while unassigned).
    pub fn s1_value(&self, name: &str) -> Option<Value> {
        let i = self.var(name)?;
        self.ctx().s1.get(i).cloned()
    }
    /// `s1.bind(name, value)` while TLC computes successor states (`s0.bind`
    /// for the partial state of the initial states): the variable keeps the
    /// value for the rest of the action (a later `x' = e` compares, like
    /// Java). Under ENABLED (`control() & ENABLED`), `s1` is a `TLCStateFun`
    /// and binding fails like in Java. Where TLC does not compute a state
    /// (invariants, an argument of an expression ...), binding fails.
    pub fn bind(&mut self, name: &str, value: Value) -> Result<(), EvalError> {
        let i = self
            .var(name)
            .ok_or_else(|| runtime_error(format!("{} is not a variable of the spec", name)))?;
        let Some(t) = self.target.as_mut() else {
            return Err(runtime_error(format!(
                "Cannot bind {}: no state is being computed here",
                name
            )));
        };
        if t.enabled {
            // TLCStateFun.bind(UniqueString, IValue)
            return Err(runtime_error("TLCStateFun.bind: This is a TLC bug."));
        }
        if crate::coverage::on() {
            crate::eval::cov_normalize_cost(&value);
        }
        let v = match crate::eval::state_value(value.clone()) {
            Ok(n) => n,
            Err(_) => value,
        };
        t.st[i] = Some(v);
        Ok(())
    }
    /// The `control` flags (`tlc2.tool.EvalControl`, see [`eval_control`]).
    pub fn control(&self) -> i32 {
        self.control
    }
    /// The level of the current state (`TLCGet("level")`).
    pub fn level(&self) -> i64 {
        crate::eval::runtime()
            .level
            .load(std::sync::atomic::Ordering::Relaxed)
    }
}

/// `EvaluatingValue.eval` / `PriorityEvaluatingValue.eval` / `CallableValue.eval`.
pub(crate) fn eval_user(
    ctx: &crate::eval::Ctx,
    ir: &IrRef,
    b: Bi,
    args: &[IrRef],
    env: &Env,
    target: Option<GenTarget<'_>>,
    control: i32,
) -> Result<Value, EvalError> {
    let u = user_op(ctx.spec, b);
    match &u.op.kind {
        Kind::Callable { f, sig } => {
            // The arguments are evaluated before the method is invoked
            // (their errors are not wrapped).
            let vals = args
                .iter()
                .map(|a| crate::eval::eval(ctx, a, env))
                .collect::<Result<Vec<_>, _>>()?;
            let cl = guarded(|| f(&vals)).map_err(|e| wrap_all(sig, e))?;
            crate::eval::defer_callable(ctx, cl);
            Ok(crate::value::TRUE)
        }
        Kind::Evaluation { handles, sig, .. } => {
            let control = control
                | if ctx.primed && target.is_none() {
                    eval_control::PRIMED
                } else {
                    0
                };
            let mut ec = EvalContext {
                spec: ctx.spec,
                name: &u.op.name,
                args,
                env,
                s0: ctx.s0,
                s1: ctx.s1,
                primed: ctx.primed,
                control,
                fallback: u.fallback,
                target,
            };
            let r = (|| -> Result<Value, EvalError> {
                for (_, h) in handles {
                    match h {
                        Handle::User(f) => {
                            if let Some(v) = guarded(|| f(&mut ec))? {
                                return Ok(v);
                            }
                        }
                        Handle::Builtin(b) => {
                            return crate::eval::eval_builtin_pub(&ec.ctx(), ir, *b, args, env);
                        }
                    }
                }
                // Fall back to the TLA+ definition.
                ec.eval_definition()
            })();
            r.map_err(|e| wrap_all(sig, e))
        }
        Kind::Operator { .. } => {
            let vals = args
                .iter()
                .map(|a| crate::eval::eval(ctx, a, env))
                .collect::<Result<Vec<_>, _>>()?;
            call_operator(ctx.spec, b, &vals)
        }
    }
}

/// A user override applied to values (an operator passed as an argument,
/// `OpValue.eval(Value[], int)`): the values become the argument
/// expressions.
pub(crate) fn eval_user_values(
    ctx: &crate::eval::Ctx,
    b: Bi,
    vals: Vec<Value>,
) -> Result<Value, EvalError> {
    if let Bi::UserOp(_) = b {
        return call_operator(ctx.spec, b, &vals);
    }
    let args: Vec<IrRef> = vals
        .into_iter()
        .map(|v| crate::ir::Ir::new(crate::ir::IrKind::Lit(v), Default::default(), 0))
        .collect();
    let ir = crate::ir::Ir::new(
        crate::ir::IrKind::Builtin(b, args.clone()),
        Default::default(),
        0,
    );
    eval_user(ctx, &ir, b, &args, &Env::empty(), None, eval_control::CLEAR)
}

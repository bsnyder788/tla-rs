//! Port of `tlc2.debug.TLCDebuggerExpression` (debug expressions: watch,
//! REPL, breakpoint conditions), of the hover evaluation of
//! `TLCStackFrame.get(EvaluateArguments)`, and the syntax-tree queries the
//! debugger needs (`SemanticNode.pathTo`, the syntax level of a frame).
//!
//! Debug expressions are compiled the way Java does it: a module
//! `__DebuggerModule__<ms>` that EXTENDS the root module defines
//! `__DebuggerExpr__<ms>(params) == expr`, whose parameters are the
//! identifiers in scope at the location (bound from the frame's context by
//! name). The port compiles that module with the spec into a separate
//! `Spec` (sharing the values of the constant definitions of the running
//! spec) and evaluates the operator's body there.

use super::frame::*;
use super::var::{self, DebugVar};
use super::{EvalResult, Rnd, SpecInfo};
use crate::compile::{Compiler, Spec};
use crate::eval::{Ctx, Env, Slot, StateView, Thunk};
use crate::ir::{IrKind, IrRef};
use crate::value::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::{Arc, OnceLock};
use tla_front::ast::{self, Expr, ExprKind, Module, Span, Unit};
use tla_front::ModuleSet;

/// A compiled debug expression (`OpDefNode` of `__DebuggerExpr__...`).
pub struct DebugExpr {
    pub spec: Arc<Spec>,
    pub body: IrRef,
    /// The operator's parameters (bound from the frame's context by name).
    pub params: Vec<String>,
    /// The operator's name (`expr.getName()`).
    pub name: String,
    /// The parameters that stand for LET definitions in scope (Java: stubs
    /// substituted by the definitions).
    pub lets: Vec<String>,
}

impl std::fmt::Debug for DebugExpr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "DebugExpr({})", self.name)
    }
}

thread_local! {
    /// The modules of the spec, parsed again on the thread that compiles
    /// debug expressions (the AST is not `Send`).
    static MODULES: RefCell<Option<(usize, Rc<ModuleSet>)>> = const { RefCell::new(None) };
    static LEVELS: RefCell<HashMap<(String, Span), Option<(usize, Span)>>> = RefCell::new(HashMap::new());
}

fn modules(info: &SpecInfo) -> Option<Rc<ModuleSet>> {
    let key = (Arc::as_ptr(&info.spec) as usize)
        ^ (super::RUN.load(std::sync::atomic::Ordering::Relaxed) as usize).rotate_left(40);
    MODULES.with(|m| {
        let mut m = m.borrow_mut();
        if let Some((k, ms)) = m.as_ref() {
            if *k == key {
                return Some(ms.clone());
            }
        }
        let opts = info.opts.as_ref()?;
        let ms = Rc::new(crate::driver::load_spec(opts).ok()?);
        *m = Some((key, ms.clone()));
        LEVELS.with(|l| l.borrow_mut().clear());
        Some(ms)
    })
}

/// The source text of `span` in `module` with whitespace and comments
/// removed (`SyntaxTreeNode.getHumanReadableImage()` concatenates the
/// tokens' images).
pub fn human_image(module: &str, span: Span) -> Option<String> {
    let info = current_info()?;
    let path = info.paths.get(module)?;
    let src = std::fs::read_to_string(path).ok()?;
    let lines: Vec<&str> = src.split('\n').collect();
    let mut text = String::new();
    for l in span.line..=span.end_line {
        let line: Vec<char> = lines.get(l as usize - 1)?.chars().collect();
        let from = if l == span.line {
            span.col as usize - 1
        } else {
            0
        };
        let to = if l == span.end_line {
            (span.end_col as usize - 1).min(line.len())
        } else {
            line.len()
        };
        text.extend(line.get(from..to)?.iter());
        text.push('\n');
    }
    let c: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    let mut depth = 0;
    while i < c.len() {
        if depth > 0 {
            if c[i] == '*' && c.get(i + 1) == Some(&')') {
                depth -= 1;
                i += 2;
            } else if c[i] == '(' && c.get(i + 1) == Some(&'*') {
                depth += 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        match c[i] {
            '(' if c.get(i + 1) == Some(&'*') => {
                depth += 1;
                i += 2;
            }
            '\\' if c.get(i + 1) == Some(&'*') => {
                while i < c.len() && c[i] != '\n' {
                    i += 1;
                }
            }
            '"' => {
                out.push('"');
                i += 1;
                while i < c.len() && c[i] != '"' {
                    if c[i] == '\\' && i + 1 < c.len() {
                        out.push(c[i]);
                        i += 1;
                    }
                    out.push(c[i]);
                    i += 1;
                }
                out.push('"');
                i += 1;
            }
            ch if ch.is_whitespace() => i += 1,
            ch => {
                out.push(ch);
                i += 1;
            }
        }
    }
    Some(out)
}

/// `OpDefNode.getHumanReadableImage()` of a definition: the images of its
/// left-hand side, `==` and its body, separated by spaces.
pub fn def_image(module: &str, span: Span) -> Option<String> {
    let img = human_image(module, span)?;
    match img.find("==") {
        Some(i) => Some(format!("{} == {}", &img[..i], &img[i + 2..])),
        None => Some(img),
    }
}

/// The location of the definition `name` of `module` (`OpDefNode`).
pub fn def_location(module: &str, name: &str) -> Option<String> {
    let info = current_info()?;
    let ms = modules(&info)?;
    let m = ms.get(module)?.clone();
    m.units.iter().find_map(|u| match u {
        Unit::Def(d) if d.name == name => Some(Node::at(module, d.span).location()),
        _ => None,
    })
}

fn current_info() -> Option<SpecInfo> {
    super::instance().and_then(|d| d.spec_info())
}

// --------------------------------------------------------------- AST walk

/// A node on a path through a module's syntax tree.
#[derive(Clone)]
enum PNode {
    /// A definition: (name, arity, params with arities, top level).
    Def(String, usize, Vec<(String, usize)>, bool, Span),
    Expr(Expr),
}

impl PNode {
    fn span(&self) -> Span {
        match self {
            PNode::Def(_, _, _, _, sp) => *sp,
            PNode::Expr(e) => e.span,
        }
    }
}

fn def_pnode(d: &ast::OpDef, top: bool) -> PNode {
    let params: Vec<(String, usize)> = match &d.kind {
        ast::DefKind::Op { params, .. } | ast::DefKind::Inst { params, .. } => params
            .iter()
            .map(|p| (p.name().to_string(), p.arity()))
            .collect(),
        ast::DefKind::Fun { bounds, .. } => bounds
            .iter()
            .flat_map(|b| b.names())
            .map(|n| (n, 0))
            .collect(),
    };
    PNode::Def(d.name.clone(), d.arity(), params, top, d.span)
}

/// The children of an expression.
fn children(e: &Expr) -> Vec<Expr> {
    let mut v: Vec<Expr> = vec![];
    let bounds = |bs: &[ast::Bound], v: &mut Vec<Expr>| {
        for b in bs {
            if let Some(s) = &b.set {
                v.push(s.clone());
            }
        }
    };
    match &e.kind {
        ExprKind::Num(_)
        | ExprKind::Decimal(..)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::At => {}
        ExprKind::OpApp { path, args, .. } => {
            for (_, a) in path {
                v.extend(a.iter().cloned());
            }
            v.extend(args.iter().cloned());
        }
        ExprKind::Op { args, .. } => v.extend(args.iter().cloned()),
        ExprKind::And(xs)
        | ExprKind::Or(xs)
        | ExprKind::SetEnum(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Times(xs) => v.extend(xs.iter().cloned()),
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
        | ExprKind::TemporalExists(_, a) => v.push(a.clone()),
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
            v.push(a.clone());
            v.push(b.clone());
        }
        ExprKind::If(a, b, c) => {
            v.push(a.clone());
            v.push(b.clone());
            v.push(c.clone());
        }
        ExprKind::Case(arms, o) => {
            for (a, b) in arms {
                v.push(a.clone());
                v.push(b.clone());
            }
            if let Some(o) = o {
                v.push(o.clone());
            }
        }
        ExprKind::Let(defs, body) => {
            for d in defs {
                if let ast::DefKind::Op { body, .. } | ast::DefKind::Fun { body, .. } = &d.kind {
                    v.push(body.clone());
                }
            }
            v.push(body.clone());
        }
        ExprKind::Forall(bs, body) | ExprKind::Exists(bs, body) | ExprKind::FunDef(bs, body) => {
            bounds(bs, &mut v);
            v.push(body.clone());
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            bounds(std::slice::from_ref(b), &mut v);
            v.push(body.clone());
        }
        ExprKind::SetMap(body, bs) => {
            v.push(body.clone());
            bounds(bs, &mut v);
        }
        ExprKind::FunApp(f, args) => {
            v.push(f.clone());
            v.extend(args.iter().cloned());
        }
        ExprKind::Record(fs) | ExprKind::RecordSet(fs) => {
            v.extend(fs.iter().map(|(_, e)| e.clone()))
        }
        ExprKind::Except(f, ups) => {
            v.push(f.clone());
            for (path, e) in ups {
                for p in path {
                    if let ast::ExceptPathElem::Index(ix) = p {
                        v.extend(ix.iter().cloned());
                    }
                }
                v.push(e.clone());
            }
        }
    }
    v
}

/// The (non-top-level) definitions an expression introduces and the defs
/// whose bodies are children (LET).
fn let_defs(e: &Expr) -> Vec<Rc<ast::OpDef>> {
    match &e.kind {
        ExprKind::Let(defs, _) => defs.clone(),
        _ => vec![],
    }
}

/// Does `outer` include `inner` (`Location.includes`)?
fn includes(outer: Span, inner: Span) -> bool {
    // SANY end columns are inclusive; spans here are exclusive.
    let (ol, oc, oel, oec) = (
        outer.line,
        outer.col,
        outer.end_line,
        outer.end_col as i64 - 1,
    );
    let (il, ic, iel, iec) = (
        inner.line,
        inner.col,
        inner.end_line,
        inner.end_col as i64 - 1,
    );
    if ol > il {
        return false;
    }
    if ol == il && oc > ic {
        return false;
    }
    if oel < iel {
        return false;
    }
    if oel == iel && oec < iec {
        return false;
    }
    true
}

/// `SemanticNode.pathTo(location, exact)` over the syntax tree of `m`:
/// innermost node first. Only the module's own definitions are searched.
fn path_to(m: &Module, loc: Span, exact: bool) -> Vec<PNode> {
    fn walk(e: &Expr, loc: Span, exact: bool, path: &mut Vec<PNode>) -> bool {
        path.push(PNode::Expr(e.clone()));
        let kids = children(e);
        // Visit LET definitions as definition nodes.
        let lets = let_defs(e);
        let mut found = false;
        let mut matched_self =
            e.span == loc || (!exact && kids.is_empty() && includes(e.span, loc));
        for k in &kids {
            let def = lets.iter().find(|d| match &d.kind {
                ast::DefKind::Op { body, .. } | ast::DefKind::Fun { body, .. } => {
                    Rc::ptr_eq(body, k)
                }
                _ => false,
            });
            if let Some(d) = def {
                path.push(def_pnode(d, false));
                if walk(k, loc, exact, path) {
                    found = true;
                    break;
                }
                path.pop();
            } else if walk(k, loc, exact, path) {
                found = true;
                break;
            }
        }
        if found {
            return true;
        }
        if matched_self {
            matched_self = true;
        }
        if !matched_self {
            path.pop();
        }
        matched_self
    }
    for u in &m.units {
        if let Unit::Def(d) = u {
            let body = match &d.kind {
                ast::DefKind::Op { body, .. } | ast::DefKind::Fun { body, .. } => body,
                _ => continue,
            };
            let mut path = vec![def_pnode(d, true)];
            if walk(body, loc, exact, &mut path) {
                path.reverse();
                return path;
            }
        }
        if let Unit::Assume(_, e, _) = u {
            let mut path = vec![];
            if walk(e, loc, exact, &mut path) {
                path.reverse();
                return path;
            }
        }
    }
    vec![]
}

/// `getScopedSymbols(semanticRoot, path)`: (name, arity) of the identifiers
/// a debug expression at the end of `path` may refer to besides the
/// module's own definitions.
fn scoped_symbols(path: &[PNode]) -> Vec<(String, usize, bool)> {
    let mut out: Vec<(String, usize, bool)> = vec![];
    let add = |n: &str, a: usize, is_let: bool, out: &mut Vec<(String, usize, bool)>| {
        if !out.iter().any(|(x, y, _)| x == n && *y == a) {
            out.push((n.to_string(), a, is_let));
        }
    };
    for p in path {
        match p {
            PNode::Def(name, arity, params, top, _) => {
                if !top {
                    add(name, *arity, true, &mut out);
                }
                for (n, a) in params {
                    add(n, *a, false, &mut out);
                }
            }
            PNode::Expr(e) => match &e.kind {
                ExprKind::Let(defs, _) => {
                    for d in defs {
                        add(&d.name, d.arity(), true, &mut out);
                    }
                }
                ExprKind::Forall(bs, _)
                | ExprKind::Exists(bs, _)
                | ExprKind::FunDef(bs, _)
                | ExprKind::SetMap(_, bs) => {
                    for b in bs {
                        for n in b.names() {
                            add(&n, 0, false, &mut out);
                        }
                    }
                }
                ExprKind::Choose(b, _) | ExprKind::SetFilter(b, _) => {
                    for n in b.names() {
                        add(&n, 0, false, &mut out);
                    }
                }
                ExprKind::Lambda(ps, _) => {
                    for n in ps {
                        add(n, 0, false, &mut out);
                    }
                }
                _ => {}
            },
        }
    }
    out
}

/// The signature form of a scoped identifier (`i`, `f(_,_)`).
fn signature(name: &str, arity: usize) -> String {
    if arity == 0 {
        name.to_string()
    } else {
        format!("{}({})", name, vec!["_"; arity].join(","))
    }
}

/// `TLCDebuggerExpression.getScopedIdentifiers(root, location)`.
pub fn scoped_identifiers(m: &Module, loc: Span) -> std::collections::BTreeSet<String> {
    let path = path_to(m, loc, false);
    scoped_symbols(&path)
        .into_iter()
        .map(|(n, a, _)| signature(&n, a))
        .collect()
}

/// The span of a breakpoint location `new Location(m, line + 1, col, line, col + 1)`
/// in the port's (exclusive end column) form.
fn bp_span(line: i64, col: i64) -> Span {
    Span {
        line: (line + 1) as u32,
        col: col as u32,
        end_line: line as u32,
        end_col: (col + 2) as u32,
    }
}

// ------------------------------------------------------------- compiling

/// The modules a debug expression instantiates (`INSTANCE M`).
fn instanced_modules(text: &str) -> Vec<String> {
    let words: Vec<&str> = text
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|w| !w.is_empty())
        .collect();
    words
        .windows(2)
        .filter(|w| w[0] == "INSTANCE")
        .map(|w| w[1].to_string())
        .collect()
}

/// `TLCDebuggerExpression.process(processor, root, location, expr)`.
pub fn compile(info: &SpecInfo, text: &str, at: Option<&Node>) -> Result<DebugExpr, String> {
    if text.trim().is_empty() {
        return Err(String::new());
    }
    let spec = &info.spec;
    // A constant with a value from the configuration.
    if let Some(v) = spec.root_values.get(text) {
        return Ok(DebugExpr {
            spec: spec.clone(),
            body: crate::ir::Ir::new(IrKind::Lit(v.clone()), Span::default(), 0),
            params: vec![],
            name: text.to_string(),
            lets: vec![],
        });
    }
    // A constant replaced by a definition (`C <- D`).
    let text = match info
        .opts
        .as_ref()
        .and_then(|o| crate::driver::config_substitution(o, text))
    {
        Some(rhs) => rhs,
        None => text.to_string(),
    };
    let text = text.as_str();
    // An existing definition of the root module.
    if let Some(&id) = spec.root_ops.get(text) {
        let op = &spec.ops[id];
        if let Some(b) = &op.body {
            // A constant definition: its (deep-normalized) value.
            let body = if op.nargs == 0 && op.constant {
                crate::ir::Ir::new(IrKind::Call(id, vec![]), Span::default(), op.module)
            } else {
                b.clone()
            };
            return Ok(DebugExpr {
                spec: spec.clone(),
                body,
                params: op.params.clone(),
                name: op.name.clone(),
                lets: vec![],
            });
        }
    }
    let ms = modules(info).ok_or_else(|| "Cannot load the spec's modules".to_string())?;
    let root = ms.root.clone();
    let root_mod = ms
        .get(&root)
        .cloned()
        .ok_or_else(|| "no root module".to_string())?;
    // ModuleNode.pathTo(location): the location may be in a module the
    // root extends or instantiates.
    let path = match at {
        Some(n) => {
            let m = if *n.module == *root {
                Some(root_mod.clone())
            } else {
                ms.get(&n.module).cloned()
            };
            match m {
                Some(m) if n.span.line > n.span.end_line => path_to(&m, n.span, false),
                Some(m) => path_to(&m, n.span, true),
                None => vec![],
            }
        }
        _ => vec![],
    };
    let ids = scoped_symbols(&path);
    // Parameters: the identifiers in scope (zero-arity LET definitions are
    // passed as values too; LET operators with parameters are not supported).
    // LET definitions (Java: LOCAL stubs substituted by the definitions)
    // are parameters bound to the definitions' values (operators for LET
    // definitions with parameters).
    let params: Vec<String> = ids.iter().map(|(n, a, _)| signature(n, *a)).collect();
    let lets: Vec<String> = ids
        .iter()
        .filter(|(_, _, is_let)| *is_let)
        .map(|(n, _, _)| n.clone())
        .collect();
    let millis = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_millis())
        .unwrap_or(0);
    let bp_mod = format!("__DebuggerModule__{}", millis);
    let bp_op = format!("__DebuggerExpr__{}", millis);
    let ps = if params.is_empty() {
        String::new()
    } else {
        format!("({})", params.join(", "))
    };
    let src = format!(
        "---- MODULE {} ----\nEXTENDS {}\n\n{}{} == {}\n====",
        bp_mod, root, bp_op, ps, text
    );
    let parsed = tla_front::parse_source(&src, &format!("{}.tla", bp_mod)).map_err(|_| {
        format!(
            "Syntax error while parsing breakpoint expression \"{}\"",
            text
        )
    })?;
    let mut ms2 = ModuleSet {
        root: ms.root.clone(),
        modules: ms.modules.clone(),
        order: ms.order.clone(),
        search_path: ms.search_path.clone(),
        root_file: ms.root_file.clone(),
        parsed: ms.parsed.clone(),
        injected: ms.injected.clone(),
    };
    // SemanticException: the breakpoint's (or frame's) location and the
    // message (`Errors.addMessage(GENERAL, location, ...)`).
    let sem_err = || {
        format!(
            "{}\n\nSemantic error while parsing breakpoint expression \"{}\"",
            at.map(|n| n.location())
                .unwrap_or_else(|| "Unknown location".to_string()),
            text
        )
    };
    // TLCDebuggerExpression.resolveDependencies: the modules the expression
    // needs that the spec does not load (EXTENDS or INSTANCE).
    let needs_more = parsed.extends.iter().any(|e| ms2.get(e).is_none())
        || instanced_modules(text).iter().any(|m| ms2.get(m).is_none());
    if needs_more {
        let loaded =
            tla_front::load_from(parsed.clone(), ms.search_path.clone()).map_err(|_| sem_err())?;
        for name in loaded.order.iter().rev() {
            if *name == loaded.root || ms2.get(name).is_some() {
                continue;
            }
            if let Some(m) = loaded.get(name) {
                ms2.modules.insert(name.clone(), m.clone());
                ms2.order.insert(0, name.clone());
            }
            if let Some(m) = loaded.parsed.get(name) {
                ms2.parsed.insert(name.clone(), m.clone());
            }
        }
    }
    ms2.modules.insert(bp_mod.clone(), Rc::new(parsed));
    ms2.order.push(bp_mod.clone());
    let opts = info.opts.as_ref().ok_or_else(|| "no options".to_string())?;
    let ov = crate::driver::debug_overrides(opts, &ms2)?;
    let mut comp = Compiler::new(&ms2, ov);
    let call = comp.module_op(&bp_mod, &bp_op).map_err(|_| sem_err())?;
    let new_spec = comp.finish().map_err(|_| sem_err())?;
    let id = match &call.kind {
        IrKind::Call(id, _) => *id,
        _ => return Err(format!("Unable to find debugger expression op {}", bp_op)),
    };
    let op_params = new_spec.ops[id].params.clone();
    let body = new_spec.ops[id]
        .body
        .clone()
        .ok_or_else(|| "no body".to_string())?;
    if body.is_primed() && level_exceeds_action(&body) {
        return Err(format!(
            "Debug expressions must be action-level or below; actual level: {}",
            "temporal"
        ));
    }
    // Share the values of constant definitions with the running spec
    // (SpecProcessor evaluated them once).
    let mut known: HashMap<(String, String, Span), Value> = HashMap::new();
    for o in &spec.ops {
        if let Some(v) = o.cached.get() {
            let m = spec
                .module_names
                .get(o.module as usize)
                .cloned()
                .unwrap_or_default();
            known.insert((o.name.clone(), m, o.span), v.clone());
        }
    }
    for o in &new_spec.ops {
        if o.constant {
            let m = new_spec
                .module_names
                .get(o.module as usize)
                .cloned()
                .unwrap_or_default();
            if let Some(v) = known.get(&(o.name.clone(), m, o.span)) {
                let _ = o.cached.set(v.clone());
            }
        }
    }
    Ok(DebugExpr {
        spec: Arc::new(new_spec),
        body,
        params: op_params,
        name: bp_op,
        lets,
    })
}

/// Temporal operators in a debug expression.
fn level_exceeds_action(ir: &IrRef) -> bool {
    let mut found = false;
    crate::compile::for_children(ir, &mut |c| {
        if matches!(
            c.kind,
            IrKind::Always(_)
                | IrKind::Eventually(_)
                | IrKind::LeadsTo(..)
                | IrKind::WF(..)
                | IrKind::SF(..)
        ) {
            found = true;
        }
    });
    matches!(
        ir.kind,
        IrKind::Always(_)
            | IrKind::Eventually(_)
            | IrKind::LeadsTo(..)
            | IrKind::WF(..)
            | IrKind::SF(..)
    ) || found
}

fn fail_slot(m: String) -> Slot {
    Slot::Thunk(Thunk {
        ir: crate::ir::Ir::new(IrKind::Fail(m), Span::default(), 0),
        env: Env::empty(),
        cache: OnceLock::new(),
        cm: crate::coverage::NONE,
    })
}

impl DebugExpr {
    /// Bind the parameters from the frame's context by name
    /// (`c.lookup(sn -> sn.getName().equals(p.getName()))`).
    fn env(&self, f: &Frame) -> Env {
        if self.params.is_empty() {
            return Env::empty();
        }
        let mut slots = vec![];
        for p in &self.params {
            let e = f.ctx.iter().find(|e| e.name == *p);
            slots.push(match e.map(|e| &e.val) {
                Some(CtxVal::Val(v)) => Slot::Val(v.clone()),
                Some(v @ CtxVal::Let(..)) => {
                    match current_info().and_then(|i| unlazy(&i.spec, f, v).ok()) {
                        Some(v) => Slot::Val(v),
                        None => Slot::Val(Value::str("")),
                    }
                }
                Some(CtxVal::Lazy(ir, env)) => Slot::Thunk(Thunk {
                    ir: ir.clone(),
                    env: env.clone(),
                    cache: OnceLock::new(),
                    cm: crate::coverage::NONE,
                }),
                _ if self.lets.contains(p) => {
                    match current_info().and_then(|i| let_def_value(&i.spec, f, p)) {
                        Some(Ok(v)) => Slot::Val(v),
                        Some(Err(m)) => fail_slot(m),
                        None => fail_slot(format!(
                            "The debugger could not find a value for {} in the current context.",
                            p
                        )),
                    }
                }
                _ => Slot::Thunk(Thunk {
                    ir: crate::ir::Ir::new(
                        IrKind::Fail(format!(
                            "The debugger could not find a value for {} in the current context.",
                            p
                        )),
                        Span::default(),
                        0,
                    ),
                    env: Env::empty(),
                    cache: OnceLock::new(),
                    cm: crate::coverage::NONE,
                }),
            });
        }
        Env::empty().push_slots(slots)
    }

    fn run(&self, s0: StateView, s1: StateView, env: &Env) -> Result<Value, String> {
        let ctx = Ctx::new(&self.spec, s0, s1);
        crate::eval::eval(&ctx, &self.body, env).map_err(|e| crate::checker::error_text(&e))
    }

    /// `TLCSourceBreakpoint.matchesExpression`: evaluate in (s, t).
    pub fn eval(
        &self,
        _spec: &Arc<Spec>,
        f: &Frame,
        s: Option<&Arc<Snap>>,
        t: Option<&Arc<Snap>>,
    ) -> Result<Value, String> {
        let env = self.env(f);
        let sv: Vec<Option<Value>> = s.map(|s| (*s.vals).clone()).unwrap_or_default();
        let tv: Vec<Option<Value>> = t.map(|t| (*t.vals).clone()).unwrap_or_default();
        let s0 = if s.is_some() {
            StateView::Partial(&sv)
        } else {
            StateView::None
        };
        let s1 = if t.is_some() && !tv.is_empty() {
            StateView::Partial(&tv)
        } else {
            StateView::None
        };
        // TLCGet("level") is the level of the state the expression is evaluated in.
        let old = s.map(|s| {
            crate::eval::runtime()
                .level
                .swap(s.level, std::sync::atomic::Ordering::Relaxed)
        });
        let r = self.run(s0, s1, &env);
        if let Some(o) = old {
            crate::eval::runtime()
                .level
                .store(o, std::sync::atomic::Ordering::Relaxed);
        }
        r
    }

    /// `TLCStackFrame.evaluate(expression)` for the REPL/watch: the states of
    /// the frame kind.
    pub fn eval_repl(&self, _spec: &Arc<Spec>, f: &Frame) -> Result<Value, String> {
        let env = self.env(f);
        let s = f.s();
        let t = f.t();
        let sv: Vec<Option<Value>> = s.as_ref().map(|s| (*s.vals).clone()).unwrap_or_default();
        let tv: Vec<Option<Value>> = t.as_ref().map(|t| (*t.vals).clone()).unwrap_or_default();
        let succ: Vec<Option<Value>> = f
            .successor
            .as_ref()
            .map(|t| (*t.vals).clone())
            .unwrap_or_default();
        let cur = crate::eval::runtime()
            .level
            .load(std::sync::atomic::Ordering::Relaxed);
        let level = match f.kind {
            // The initial states have level 1.
            FrameKind::InitStates => 1,
            _ => s.as_ref().or(t.as_ref()).map(|x| x.level).unwrap_or(cur),
        };
        let old = crate::eval::runtime()
            .level
            .swap(level, std::sync::atomic::Ordering::Relaxed);
        // TLCStateStackFrame.getEvaluateContext: CounterExample is bound
        // (if TLCExt is loaded) to the simulator's trace up to the frame's
        // state (model checking: no counterexample).
        let ce = if f.kind.is_state() && self.spec.module_names.iter().any(|m| m == "TLCExt") {
            let simulate = current_info().is_some_and(|i| i.simulate);
            Some(if simulate {
                s.as_ref()
                    .or(t.as_ref())
                    .and_then(|x| crate::simulate::debug_counter_example(&self.spec, x.level))
                    .unwrap_or_else(|| crate::ce::build(&[], None, true))
            } else {
                crate::ce::build(&[], None, true)
            })
        } else {
            None
        };
        let run = || match f.kind {
            FrameKind::Plain | FrameKind::InitStates => {
                self.run(StateView::None, StateView::None, &env)
            }
            // eval(expr, ctxt, getS(), getS(), Clear)
            FrameKind::State | FrameKind::NextStates => {
                self.run(StateView::Partial(&sv), StateView::Partial(&sv), &env)
            }
            FrameKind::Action => self.run(StateView::Partial(&sv), StateView::Partial(&tv), &env),
            FrameKind::Synthetic => {
                self.run(StateView::Partial(&tv), StateView::Partial(&succ), &env)
            }
        };
        let r = match ce {
            Some(ce) => crate::ce::with_counter_example(ce, run),
            None => run(),
        };
        crate::eval::runtime()
            .level
            .store(old, std::sync::atomic::Ordering::Relaxed);
        r
    }
}

// ----------------------------------------------------------- syntax level

/// `node.getTreeNode().getLevel()` and `getOperatorDefinition`: the depth of
/// the frame's expression in its module's syntax tree and the enclosing
/// definition.
pub fn syntax_level(n: &Node) -> Option<(usize, Span)> {
    if n.module.is_empty() {
        return None;
    }
    let key = (n.module.to_string(), n.span);
    if let Some(r) = LEVELS.with(|l| l.borrow().get(&key).cloned()) {
        return r;
    }
    let info = current_info()?;
    let ms = modules(&info)?;
    let m = ms.get(&n.module)?.clone();
    let path = path_to(&m, n.span, true);
    let r = if path.is_empty() {
        None
    } else {
        let def = path
            .iter()
            .rev()
            .find(|p| matches!(p, PNode::Def(_, _, _, true, _)))
            .map(|p| p.span())
            .unwrap_or_default();
        Some((path.len(), def))
    };
    LEVELS.with(|l| l.borrow_mut().insert(key, r));
    r
}

/// `setBreakpoints`' verification: some node of the module begins and ends
/// on `line` (descending only into nodes that include the breakpoint's
/// location).
pub fn verify_line(info: Option<&SpecInfo>, module: &str, line: i64) -> bool {
    let info = match info {
        Some(i) => i,
        None => return true,
    };
    let ms = match modules(info) {
        Some(m) => m,
        None => return true,
    };
    let m = match ms.get(module) {
        Some(m) => m.clone(),
        None => return true,
    };
    let loc = bp_span(line, 1);
    fn visit(e: &Expr, line: u32, loc: Span) -> bool {
        if e.span.line == line && e.span.end_line == line {
            return true;
        }
        if !includes(e.span, loc) {
            return false;
        }
        children(e).iter().any(|c| visit(c, line, loc))
    }
    let line = line as u32;
    for u in &m.units {
        match u {
            Unit::Def(d) => {
                if d.span.line == line && d.span.end_line == line {
                    return true;
                }
                if let ast::DefKind::Op { body, .. } | ast::DefKind::Fun { body, .. } = &d.kind {
                    if includes(d.span, loc) && visit(body, line, loc) {
                        return true;
                    }
                }
            }
            Unit::Assume(_, e, _) => {
                if visit(e, line, loc) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

// ------------------------------------------------------------------ hover

/// `TLCStackFrame.get(EvaluateArguments)`: the value of the symbol at the
/// location encoded in `tlaplus:///path/Mod.tla?symbol#bl bc el ec`.
pub fn hover(
    spec: &Arc<Spec>,
    info: Option<&SpecInfo>,
    f: &Frame,
    uri: &str,
    rnd: &mut Rnd,
) -> EvalResult {
    let mut er = EvalResult::default();
    let rest = match uri.strip_prefix("tlaplus://") {
        Some(r) => r,
        None => return er,
    };
    let (path_part, frag) = match rest.split_once('#') {
        Some((a, b)) => (a, b),
        None => return er,
    };
    let path_part = path_part.split('?').next().unwrap_or("");
    let file = path_part.rsplit('/').next().unwrap_or("");
    let module = file.strip_suffix(".tla").unwrap_or(file).to_string();
    let frag = percent_decode(frag);
    let c: Vec<i64> = frag.split(' ').filter_map(|x| x.parse().ok()).collect();
    if c.len() != 4 {
        return er;
    }
    let loc = Span {
        line: c[0] as u32,
        col: c[1] as u32,
        end_line: c[2] as u32,
        end_col: (c[3] + 1) as u32,
    };
    let info = match info {
        Some(i) => i,
        None => return er,
    };
    let ms = match modules(info) {
        Some(m) => m,
        None => return er,
    };
    let m = match ms.get(&module) {
        Some(m) => m.clone(),
        None => {
            if std::env::var("TLC_DBG_TRACE").is_ok() {
                eprintln!(
                    "hover: no module {} in {:?}",
                    module,
                    ms.modules.keys().collect::<Vec<_>>()
                );
            }
            return er;
        }
    };
    let path = path_to(&m, loc, true);
    if std::env::var("TLC_DBG_TRACE").is_ok() {
        eprintln!("hover {} {:?} path {}", module, loc, path.len());
    }
    let mut path = path;
    if path.is_empty() {
        // A FormalParamNode (a parameter in a definition's head or a bound
        // variable's declaration): tool.lookup(sn, ctxt).
        if let Some(r) = formal_param(&ms, &m, &module, loc, f, rnd) {
            return r;
        }
        // Else the innermost expression (e.g. the record selection whose
        // field is hovered over).
        let mut enc = enclosing_path(&m, loc);
        while matches!(enc.last(), Some(PNode::Def(..))) {
            enc.pop();
        }
        if enc.is_empty() {
            er.result = Some(Node::at(&module, loc).location());
            return er;
        }
        enc.reverse();
        path = enc;
    }
    let first = match &path[0] {
        PNode::Expr(e) => e.clone(),
        PNode::Def(..) => return er,
    };
    let prime_scope = path
        .iter()
        .any(|p| matches!(p, PNode::Expr(e) if matches!(e.kind, ExprKind::Prime(_))));
    let var_name = |e: &Expr| -> Option<String> {
        match &e.kind {
            ExprKind::OpApp { path, name, args } if path.is_empty() && args.is_empty() => {
                if spec.vars.iter().any(|v| v.as_str() == name)
                    && !f.ctx.iter().any(|c| c.name == *name)
                {
                    Some(name.clone())
                } else {
                    None
                }
            }
            ExprKind::Prime(inner) => match &inner.kind {
                ExprKind::OpApp { path, name, args } if path.is_empty() && args.is_empty() => {
                    if spec.vars.iter().any(|v| v.as_str() == name) {
                        Some(name.clone())
                    } else {
                        None
                    }
                }
                _ => None,
            },
            _ => None,
        }
    };
    let set = |v: DebugVar, er: &mut EvalResult| {
        er.result = v.value.clone();
        er.type_ = v.type_.clone();
        er.variables_reference = v.variables_reference;
    };
    if f.kind.is_state() {
        if prime_scope {
            if f.kind == FrameKind::Action {
                if let Some(name) = var_name(&first) {
                    let i = spec.vars.iter().position(|v| v.as_str() == name).unwrap();
                    let t = f.t();
                    match t.as_ref().and_then(|t| t.vals.get(i).cloned().flatten()) {
                        Some(v) => set(
                            DebugVar::new(format!("{}'", name)).with_value(&v, rnd),
                            &mut er,
                        ),
                        None => set(
                            DebugVar::plain(format!("{}'", name), var::NOT_EVALUATED),
                            &mut er,
                        ),
                    }
                    return er;
                }
            } else {
                // No successor state in this scope.
                er.result = Some(Node::at(&module, first.span).location());
                return er;
            }
        } else if let Some(name) = var_name(&first) {
            let i = spec.vars.iter().position(|v| v.as_str() == name).unwrap();
            let s = f.s();
            match s.as_ref().and_then(|s| s.vals.get(i).cloned().flatten()) {
                Some(v) => set(DebugVar::new(name).with_value(&v, rnd), &mut er),
                None => set(DebugVar::plain(name, var::NOT_EVALUATED), &mut er),
            }
            return er;
        }
    }
    // A symbol or an expression: evaluate it in the frame.
    let text = source_text(&ms, &module, first.span);
    let text = match text {
        Some(t) => t,
        None => return er,
    };
    match compile(info, &text, Some(&Node::at(&module, first.span))) {
        Ok(e) => match e.eval_repl(spec, f) {
            Ok(v) => {
                let mut dv =
                    DebugVar::new(Node::at(&module, first.span).location()).with_value(&v, rnd);
                dv.type_ = Some(var::type_string(&v));
                set(dv, &mut er);
            }
            Err(m) => {
                if std::env::var("TLC_DBG_TRACE").is_ok() {
                    eprintln!("hover eval error: {}", m);
                }
                // Not in the scope of this frame: the node itself.
                er.result = Some(Node::at(&module, first.span).location());
                er.type_ = Some("OpApplNode".into());
            }
        },
        Err(m) => {
            if std::env::var("TLC_DBG_TRACE").is_ok() {
                eprintln!("hover compile error: {}", m);
            }
            er.result = Some(text)
        }
    }
    er
}

/// The nodes whose locations include `loc` (outermost first).
fn enclosing_path(m: &Module, loc: Span) -> Vec<PNode> {
    fn walk(e: &Expr, loc: Span, path: &mut Vec<PNode>) {
        if !includes(e.span, loc) {
            return;
        }
        path.push(PNode::Expr(e.clone()));
        let lets = let_defs(e);
        for k in children(e) {
            if includes(k.span, loc) {
                if let Some(d) = lets.iter().find(|d| match &d.kind {
                    ast::DefKind::Op { body, .. } | ast::DefKind::Fun { body, .. } => {
                        Rc::ptr_eq(body, &k)
                    }
                    _ => false,
                }) {
                    path.push(def_pnode(d, false));
                }
                walk(&k, loc, path);
                return;
            }
        }
    }
    let mut path = vec![];
    for u in &m.units {
        if let Unit::Def(d) = u {
            if includes(d.span, loc) {
                path.push(def_pnode(d, true));
                match &d.kind {
                    ast::DefKind::Op { body, .. } | ast::DefKind::Fun { body, .. } => {
                        walk(body, loc, &mut path)
                    }
                    // The substitutions of an INSTANCE.
                    ast::DefKind::Inst { inst, .. } => {
                        for (_, e) in &inst.subst {
                            walk(e, loc, &mut path);
                        }
                    }
                }
            }
        }
    }
    path
}

/// Hovering over the declaration of a parameter or bound variable: its
/// value in the frame's context, or the `FormalParamNode` (its location).
fn formal_param(
    ms: &ModuleSet,
    m: &Module,
    module: &str,
    loc: Span,
    f: &Frame,
    rnd: &mut Rnd,
) -> Option<EvalResult> {
    let name = source_text(ms, module, loc)?;
    if name.is_empty() || !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
        return None;
    }
    let path = enclosing_path(m, loc);
    if !scoped_symbols(&path)
        .iter()
        .any(|(n, a, is_let)| *n == name && *a == 0 && !is_let)
    {
        return None;
    }
    let mut er = EvalResult::default();
    let spec = current_info()?.spec;
    match f.ctx.iter().find(|e| e.name == name) {
        Some(e) => match unlazy(&spec, f, &e.val) {
            Ok(v) => {
                let dv = DebugVar::new(name).with_value(&v, rnd);
                er.result = dv.value.clone();
                er.type_ = Some(var::type_string(&v));
                er.variables_reference = dv.variables_reference;
            }
            Err(_) => {
                er.result = Some(Node::at(module, loc).location());
                er.type_ = Some("FormalParamNode".into());
            }
        },
        None => {
            er.result = Some(Node::at(module, loc).location());
            er.type_ = Some("FormalParamNode".into());
        }
    }
    Some(er)
}

fn percent_decode(s: &str) -> String {
    let b = s.as_bytes();
    let mut out = vec![];
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'%' && i + 2 < b.len() {
            if let Ok(x) = u8::from_str_radix(&s[i + 1..i + 3], 16) {
                out.push(x);
                i += 3;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// The source text of `span` in module `m`.
fn source_text(ms: &ModuleSet, m: &str, span: Span) -> Option<String> {
    let dir_files: Vec<std::path::PathBuf> = ms
        .search_path
        .iter()
        .map(|d| d.join(format!("{}.tla", m)))
        .collect();
    let src = dir_files
        .iter()
        .find_map(|p| std::fs::read_to_string(p).ok())?;
    let lines: Vec<&str> = src.split('\n').collect();
    let mut out = String::new();
    for l in span.line..=span.end_line {
        let line: Vec<char> = lines.get(l as usize - 1)?.chars().collect();
        let from = if l == span.line {
            span.col as usize - 1
        } else {
            0
        };
        let to = if l == span.end_line {
            (span.end_col as usize - 1).min(line.len())
        } else {
            line.len()
        };
        if from <= to {
            out.extend(&line[from..to]);
        }
        if l != span.end_line {
            out.push('\n');
        }
    }
    Some(out)
}

/// `getScopedIdentifiers` on a module given as source text (tests).
pub fn scoped_identifiers_of_source(
    src: &str,
    line: u32,
    col: u32,
    end_line: u32,
    end_col: u32,
) -> Result<std::collections::BTreeSet<String>, String> {
    let m = tla_front::parse_source(src, "Test.tla").map_err(|e| e.msg)?;
    Ok(scoped_identifiers(
        &m,
        Span {
            line,
            col,
            end_line,
            end_col: end_col + 1,
        },
    ))
}

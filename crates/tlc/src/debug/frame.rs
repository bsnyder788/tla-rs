//! Port of TLC's debugger stack frames: `TLCStackFrame`,
//! `TLCStateStackFrame`, `TLCActionStackFrame`, `TLCInitStatesStackFrame`,
//! `TLCNextStatesStackFrame` and `TLCSyntheticStateStackFrame`.

use crate::varc::VArc;
use super::var::{self, DebugVar};
use super::Rnd;
use crate::compile::Spec;
use crate::eval::{Env, Slot};
use crate::ir::IrRef;
use crate::json::Json;
use crate::value::*;
use std::collections::HashMap;
use std::sync::Arc;
use tla_front::ast::Span;

pub const SCOPE_CONTEXT: &str = "Context";
pub const SCOPE_CONSTANTS: &str = "Constants";
pub const SCOPE_STACK: &str = "Stack";
pub const SCOPE_STATE: &str = "State";
pub const SCOPE_ACTION: &str = "Action";
pub const SCOPE_TRACE: &str = "Trace";
pub const SCOPE_INITIALS: &str = "Initials";
pub const SCOPE_SUCCESSORS: &str = "Successors";

/// The Java class of a stack frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameKind {
    /// `TLCStackFrame` (constant level).
    Plain,
    /// `TLCStateStackFrame`.
    State,
    /// `TLCActionStackFrame`.
    Action,
    /// `TLCInitStatesStackFrame`.
    InitStates,
    /// `TLCNextStatesStackFrame`.
    NextStates,
    /// `TLCSyntheticStateStackFrame`.
    Synthetic,
}

impl FrameKind {
    /// `instanceof TLCStateStackFrame`.
    pub fn is_state(self) -> bool {
        matches!(
            self,
            FrameKind::State | FrameKind::Action | FrameKind::NextStates | FrameKind::Synthetic
        )
    }
}

/// The location of a frame's `SemanticNode`.
#[derive(Clone, Debug)]
pub struct Node {
    /// Identity of the node (the IR node's address; 0 if none).
    pub key: usize,
    pub ir: Option<IrRef>,
    pub module: Arc<str>,
    pub span: Span,
}

impl Node {
    pub fn of(spec: &Spec, ir: &IrRef) -> Node {
        Node {
            key: Arc::as_ptr(ir) as usize,
            ir: Some(ir.clone()),
            module: Arc::from(
                spec.module_names
                    .get(ir.module as usize)
                    .map(|s| s.as_str())
                    .unwrap_or(""),
            ),
            span: ir.span,
        }
    }

    pub fn at(module: &str, span: Span) -> Node {
        Node {
            key: 0,
            ir: None,
            module: Arc::from(module),
            span,
        }
    }

    /// `Location.toString()`.
    pub fn location(&self) -> String {
        format!(
            "line {}, col {} to line {}, col {} of module {}",
            self.span.line,
            self.span.col,
            self.span.end_line,
            self.span.end_col.saturating_sub(1),
            self.module
        )
    }
}

/// The action of a state (`TLCStateMutExt.getAction()`).
#[derive(Clone, Debug)]
pub struct ActInfo {
    /// `Action.getLocation()` (`<Name line .. of module M>`), the
    /// `TLCStateInfo.info` of a state reached by this action.
    pub label: String,
    /// The location of the action's predicate (`Action.pred`).
    pub node: Node,
    /// The action's environment and its Java `Context` (`Action.con`).
    pub env: Option<Env>,
    pub ctx: Vec<CtxEntry>,
}

/// A (deep) copy of a `TLCStateMutExt`.
#[derive(Clone, Debug)]
pub struct Snap {
    pub vals: Arc<Vec<Option<Value>>>,
    pub level: i64,
    pub action: Option<Arc<ActInfo>>,
    pub pred: Option<Arc<Snap>>,
}

impl Snap {
    pub fn all_assigned(&self) -> bool {
        self.vals.iter().all(|v| v.is_some())
    }
    pub fn none_assigned(&self) -> bool {
        self.vals.iter().all(|v| v.is_none())
    }
    pub fn is_initial(&self) -> bool {
        self.level == 1
    }
    /// The full state (all variables assigned).
    pub fn full(&self) -> Option<Vec<Value>> {
        self.vals.iter().cloned().collect()
    }
    /// `TLCState.getUnassigned()`: names, sorted.
    pub fn unassigned(&self, spec: &Spec) -> Vec<String> {
        let mut v: Vec<String> = self
            .vals
            .iter()
            .enumerate()
            .filter(|(_, v)| v.is_none())
            .map(|(i, _)| spec.vars[i].to_string())
            .collect();
        v.sort_by(|a, b| var::java_cmp(a, b));
        v
    }
    /// `TLCStateMutExt.toString()`: `/\ x = 1\n/\ y = 2\n`.
    pub fn to_tlc_string(&self, spec: &Spec) -> String {
        let mut out = String::new();
        for (i, v) in self.vals.iter().enumerate() {
            out.push_str("/\\ ");
            out.push_str(spec.vars[i].as_str());
            out.push_str(" = ");
            match v {
                Some(v) => out.push_str(&crate::pretty::ppr(v)),
                None => out.push_str("null"),
            }
            out.push('\n');
        }
        out
    }
}

/// `new RecordValue(state, NOT_EVAL)` (`fill` = `None`: `new RecordValue(state)`,
/// unassigned variables left out).
pub fn state_record(spec: &Spec, s: &Snap, fill: Option<&Value>) -> Value {
    let mut names = vec![];
    let mut vals = vec![];
    for (i, v) in s.vals.iter().enumerate() {
        match (v, fill) {
            (Some(v), _) => {
                names.push(spec.vars[i]);
                vals.push(v.clone());
            }
            (None, Some(f)) => {
                names.push(spec.vars[i]);
                vals.push(f.clone());
            }
            (None, None) => {}
        }
    }
    Value::Record(VArc::new(Record::new(names, vals)))
}

/// `new RecordValue(s, t, fill)` of an action frame: `x` and `x'` fields.
pub fn action_record(spec: &Spec, s: &Snap, t: &Snap, fill: &Value) -> Value {
    let mut names = vec![];
    let mut vals = vec![];
    for (i, v) in s.vals.iter().enumerate() {
        names.push(spec.vars[i]);
        vals.push(v.clone().unwrap_or_else(|| fill.clone()));
    }
    for (i, v) in t.vals.iter().enumerate() {
        names.push(intern(&format!("{}'", spec.vars[i])));
        vals.push(v.clone().unwrap_or_else(|| fill.clone()));
    }
    Value::Record(VArc::new(Record::new(names, vals)))
}

/// A value of the Java `Context` (`tlc2.util.Context`) of a frame.
#[derive(Clone, Debug)]
pub enum CtxVal {
    Val(Value),
    /// A `LazyValue`: an expression in its environment.
    Lazy(IrRef, Env),
    /// A `SemanticNode` (operator argument): its location.
    Node(String),
    /// A zero-arity LET definition not evaluated yet (`LazyValue`): the
    /// definitions, its index and the environment of its body.
    Let(Arc<Vec<crate::ir::LetDef>>, usize, Env),
}

#[derive(Clone, Debug)]
pub struct CtxEntry {
    pub name: String,
    pub val: CtxVal,
}

/// The exception of an exception frame.
#[derive(Clone, Debug)]
pub struct Exc {
    pub msg: String,
    /// `InvariantViolatedException` (vs. an evaluation error).
    pub invariant: bool,
}

/// A trace state for the `Trace` scope and the synthetic frames.
#[derive(Clone, Debug)]
pub struct TraceState {
    /// The state (a partial one in simulation: `getUncompressedTrace`).
    pub vals: Vec<Option<Value>>,
    pub level: i64,
    /// `TLCStateInfo.info`.
    pub info: String,
    /// The location of the action that produced the state.
    pub node: Node,
    /// The action's context (`Action.con`).
    pub ctx: Vec<CtxEntry>,
}

/// A stack frame.
#[derive(Clone, Debug)]
pub struct Frame {
    /// Identity of the frame object.
    pub uid: u64,
    pub id: i32,
    pub ctxt_id: i32,
    /// `TLCStateStackFrame.stateId` / `TLCInitStatesStackFrame.stateId`.
    pub state_id: i32,
    pub kind: FrameKind,
    /// The frame's name (`None`: the node's location).
    pub name: Option<String>,
    /// `StackFramePresentationHint` (`subtle`, `normal`).
    pub hint: Option<&'static str>,
    pub node: Node,
    /// Whether the frame has a parent (the frame below it on the stack).
    pub has_parent: bool,
    /// The Java `Context` (newest binding first), computed when needed
    /// (`ctx_ready`).
    pub ctx: Vec<CtxEntry>,
    pub ctx_ready: bool,
    /// The names of the environment slots at the frame's node.
    pub names: Option<Arc<Vec<String>>>,
    /// The action being evaluated (action frames: the base context).
    pub act: Option<Arc<ActInfo>>,
    /// The environment the frame's expression is evaluated in.
    pub env: Env,
    /// `TLCStateStackFrame.state` (for action frames the successor; its
    /// `pred` is the predecessor).
    pub state: Option<Arc<Snap>>,
    /// The value the frame's node evaluated to (`setValue`).
    pub value: Option<Value>,
    pub exception: Option<Exc>,
    /// Init-/next-states frames: the states generated so far
    /// (`functor.getStates()`).
    pub states: Vec<Arc<Snap>>,
    /// Synthetic frame: the successor of `state`.
    pub successor: Option<Arc<Snap>>,
    pub nested: HashMap<i32, DebugVar>,
    pub nested_consts: HashMap<i32, Vec<DebugVar>>,
    /// Variable reference -> state (`idToStateMap`).
    pub id_to_state: HashMap<i32, Arc<Snap>>,
    /// The context the evaluation this frame belongs to started with (e.g.
    /// `TLCExt!Trace` of `Tool.evalAlias`), if not `Context.Empty`.
    pub root_ctx: Option<Arc<Vec<CtxEntry>>>,
    /// The body of an operator argument applied to `n` arguments: Java's
    /// context is the caller's (the frame below) plus the parameters.
    pub dyn_args: Option<usize>,
    /// The bindings a `SubstInNode` frame adds to the context of the frames
    /// evaluated in it (the instance's substitutions).
    pub child_ctx: Option<Arc<Vec<CtxEntry>>>,
}

impl Frame {
    /// `TLCStackFrame(parent, node, ctxt, tool, e)`.
    pub fn new(
        rnd: &mut Rnd,
        uid: u64,
        kind: FrameKind,
        node: Node,
        has_parent: bool,
        ctx: Vec<CtxEntry>,
        env: Env,
        exception: Option<Exc>,
    ) -> Frame {
        let (name, hint) = match &exception {
            Some(e) if e.invariant => (
                Some(format!("(Invariant) {}", node.location())),
                Some("subtle"),
            ),
            Some(_) => (
                Some(format!("(Exception) {}", node.location())),
                Some("subtle"),
            ),
            None => (None, None),
        };
        let id = (((node.key >> 4) & 0xFFFFF) as i32) ^ rnd.next_ref();
        let ctxt_id = rnd.next_ref();
        let state_id = if kind == FrameKind::Plain {
            0
        } else {
            rnd.next_ref()
        };
        Frame {
            uid,
            id,
            ctxt_id,
            state_id,
            kind,
            name,
            hint,
            node,
            has_parent,
            ctx_ready: !ctx.is_empty() || !has_parent,
            ctx,
            names: None,
            act: None,
            env,
            state: None,
            value: None,
            exception,
            states: vec![],
            successor: None,
            nested: HashMap::new(),
            nested_consts: HashMap::new(),
            id_to_state: HashMap::new(),
            root_ctx: None,
            dyn_args: None,
            child_ctx: None,
        }
    }

    /// `TLCStackFrame(int id)` (unit tests only).
    pub fn test_frame(id: i32, uid: u64) -> Frame {
        Frame {
            uid,
            id,
            ctxt_id: -1,
            state_id: 0,
            kind: FrameKind::Plain,
            name: Some(String::new()),
            hint: None,
            node: Node::at("", Span::default()),
            has_parent: false,
            ctx: vec![],
            ctx_ready: true,
            names: None,
            act: None,
            env: Env::empty(),
            state: None,
            value: None,
            exception: None,
            states: vec![],
            successor: None,
            nested: HashMap::new(),
            nested_consts: HashMap::new(),
            id_to_state: HashMap::new(),
            root_ctx: None,
            dyn_args: None,
            child_ctx: None,
        }
    }

    /// `getName()`.
    pub fn name(&self) -> String {
        match &self.name {
            Some(n) => n.clone(),
            None => self.node.location(),
        }
    }

    pub fn constants_id(&self) -> i32 {
        self.ctxt_id.wrapping_add(1)
    }
    pub fn stack_id(&self) -> i32 {
        self.ctxt_id.wrapping_add(3)
    }
    pub fn line(&self) -> i64 {
        self.node.span.line as i64
    }
    pub fn column(&self) -> i64 {
        self.node.span.col as i64
    }
    pub fn end_line(&self) -> i64 {
        self.node.span.end_line as i64
    }
    pub fn end_column(&self) -> i64 {
        self.node.span.end_col as i64
    }

    /// `getS()`: the state a frame's expression is evaluated in.
    pub fn s(&self) -> Option<Arc<Snap>> {
        match self.kind {
            FrameKind::Action => self.state.as_ref().and_then(|t| t.pred.clone()),
            FrameKind::State | FrameKind::NextStates | FrameKind::Synthetic => self.state.clone(),
            _ => None,
        }
    }
    /// `getT()`.
    pub fn t(&self) -> Option<Arc<Snap>> {
        match self.kind {
            FrameKind::Plain | FrameKind::InitStates => None,
            _ => self.state.clone(),
        }
    }

    /// Gson serialization of the frame (`ctxtId` of `TLCStackFrame` first,
    /// then lsp4j's `StackFrame` fields).
    pub fn to_json(&self, source_path: &str) -> Json {
        let mut o: Vec<(String, Json)> = vec![
            ("ctxtId".into(), Json::int(self.ctxt_id as i64)),
            ("id".into(), Json::int(self.id as i64)),
            ("name".into(), Json::str(self.name())),
        ];
        if !self.node.module.is_empty() || !source_path.is_empty() {
            o.push((
                "source".into(),
                Json::Obj(vec![
                    ("name".into(), Json::str(&*self.node.module)),
                    ("path".into(), Json::str(source_path.to_string())),
                ]),
            ));
        }
        o.push(("line".into(), Json::int(self.line())));
        o.push(("column".into(), Json::int(self.column())));
        o.push(("endLine".into(), Json::int(self.end_line())));
        o.push(("endColumn".into(), Json::int(self.end_column())));
        if let Some(h) = self.hint {
            o.push(("presentationHint".into(), Json::str(h)));
        }
        Json::Obj(o)
    }
}

/// A DAP `Scope`.
#[derive(Clone, Debug)]
pub struct Scope {
    pub name: String,
    pub hint: Option<&'static str>,
    pub variables_reference: i32,
}

impl Scope {
    pub fn to_json(&self) -> Json {
        let mut o = vec![("name".to_string(), Json::str(self.name.clone()))];
        if let Some(h) = self.hint {
            o.push(("presentationHint".into(), Json::str(h)));
        }
        o.push((
            "variablesReference".into(),
            Json::int(self.variables_reference as i64),
        ));
        o.push(("expensive".into(), Json::Bool(false)));
        Json::Obj(o)
    }
}

/// The values of a frame's states (`getS()`, `getT()`).
fn frame_state_vals(f: &Frame) -> (Vec<Option<Value>>, Vec<Option<Value>>) {
    let sv = f.s().map(|s| (*s.vals).clone()).unwrap_or_default();
    let tv = f.t().map(|t| (*t.vals).clone()).unwrap_or_default();
    (sv, tv)
}

/// The states a frame's lazy values are evaluated in.
fn frame_views<'a>(
    f: &Frame,
    sv: &'a [Option<Value>],
    tv: &'a [Option<Value>],
) -> (crate::eval::StateView<'a>, crate::eval::StateView<'a>) {
    use crate::eval::StateView;
    match f.kind {
        FrameKind::Action => (StateView::Partial(sv), StateView::Partial(tv)),
        FrameKind::State | FrameKind::NextStates | FrameKind::Synthetic => {
            (StateView::Partial(sv), StateView::None)
        }
        _ => (StateView::None, StateView::None),
    }
}

/// Force a context value (`LazyValue` -> value; `unlazy`), with the frame's
/// states.
pub fn unlazy(spec: &Arc<Spec>, f: &Frame, v: &CtxVal) -> Result<Value, String> {
    let (sv, tv) = frame_state_vals(f);
    let (s0, s1) = frame_views(f, &sv, &tv);
    let ctx = crate::eval::Ctx::new(spec, s0, s1);
    match v {
        CtxVal::Val(v) => Ok(v.clone()),
        CtxVal::Node(s) => Err(s.clone()),
        CtxVal::Let(defs, j, env) => crate::eval::let_value_nocache(&ctx, defs, *j, env)
            .map_err(|e| crate::checker::error_text(&e)),
        CtxVal::Lazy(ir, env) => {
            crate::eval::eval(&ctx, ir, env).map_err(|e| crate::checker::error_text(&e))
        }
    }
}

/// The value of the LET definition `name` in scope at frame `f` (Java
/// substitutes the debug expression's stub with the definition and
/// evaluates its body): a value, or an operator for a definition with
/// parameters. Searches the frame's environment and, for a frame at a LET
/// node, the LET's definitions.
pub fn let_def_value(spec: &Arc<Spec>, f: &Frame, name: &str) -> Option<Result<Value, String>> {
    let (sv, tv) = frame_state_vals(f);
    let (s0, s1) = frame_views(f, &sv, &tv);
    let ctx = crate::eval::Ctx::new(spec, s0, s1);
    let find = |env: &Env| -> Option<Result<Value, String>> {
        for (k, s) in env.iter_slots().enumerate() {
            if let Slot::Let(defs, j, _) = s.resolved() {
                if defs[*j].name == name {
                    let def_env = env.drop_n(k - (defs.len() - 1 - *j));
                    return Some(if defs[*j].arity > 0 {
                        Ok(crate::eval::let_closure(&ctx, defs, *j, &def_env))
                    } else {
                        crate::eval::let_value_nocache(&ctx, defs, *j, &def_env)
                            .map_err(|e| crate::checker::error_text(&e))
                    });
                }
            }
        }
        None
    };
    if let Some(r) = find(&f.env) {
        return Some(r);
    }
    match f.node.ir.as_ref().map(|ir| &ir.kind) {
        Some(crate::ir::IrKind::Let(defs, _)) => find(&crate::eval::push_let_nocache(&f.env, defs)),
        _ => None,
    }
}

/// If `node` is the body of a zero-arity LET definition of `env`: the names
/// of that definition and of the later definitions of its LET.
pub fn let_body_cut(env: &Env, node: Option<&IrRef>) -> Vec<String> {
    let node = match node {
        Some(n) => n,
        None => return vec![],
    };
    for s in env.iter_slots() {
        if let Slot::Let(defs, j, _) = s.resolved() {
            let b = &defs[*j].body;
            if defs[*j].fcn.is_none()
                && (Arc::ptr_eq(node, b) || (node.span == b.span && node.module == b.module))
            {
                return defs[*j..]
                    .iter()
                    .filter(|d| d.arity == 0)
                    .map(|d| d.name.clone())
                    .collect();
            }
        }
    }
    vec![]
}

/// Context entries for the environment slots `slots` (innermost first)
/// with their names and indices in `env` (Java's `Context` of a frame whose
/// node has the identity `node_key`):
/// * LET operators with parameters are not in the context (`LetInNode`
///   only binds zero-arity definitions);
/// * a zero-arity LET definition is a `LazyValue` (evaluated when shown);
/// * while the body of the j-th definition of a LET is evaluated, the
///   context of its `LazyValue` lacks the j-th and later definitions.
pub fn ctx_of_slots(
    env: &Env,
    slots: &[(&Slot, String, usize)],
    node: Option<&IrRef>,
) -> Vec<CtxEntry> {
    // The LET group whose j-th definition's body is the frame's node.
    let mut cut: Option<(*const Vec<crate::ir::LetDef>, usize)> = None;
    for (s, _, _) in slots {
        if let Slot::Let(defs, j, _) = s.resolved() {
            // (The body may be a copy of the definition's node.)
            let b = &defs[*j].body;
            if defs[*j].fcn.is_none()
                && node.is_some_and(|n| {
                    Arc::ptr_eq(n, b) || (n.span == b.span && n.module == b.module)
                })
            {
                cut = Some((Arc::as_ptr(defs), *j));
            }
        }
    }
    let mut out = vec![];
    for (s, n, k) in slots {
        let val = match s.resolved() {
            Slot::Val(v) => CtxVal::Val(v.clone()),
            Slot::Thunk(t) => match t.cache.get() {
                Some(v) if !crate::eval::is_nocache_value(v) => CtxVal::Val(v.clone()),
                _ => CtxVal::Lazy(t.ir.clone(), t.env.clone()),
            },
            Slot::Let(defs, j, cache) => {
                if defs[*j].arity > 0 {
                    continue;
                }
                if let Some((p, cj)) = cut {
                    if Arc::as_ptr(defs) == p && *j >= cj {
                        continue;
                    }
                }
                match cache.get() {
                    Some(v) if !crate::eval::is_nocache_value(v) => CtxVal::Val(v.clone()),
                    _ => {
                        let def_env = env.drop_n(*k - (defs.len() - 1 - *j));
                        CtxVal::Let(defs.clone(), *j, def_env)
                    }
                }
            }
            Slot::Fwd(..) => CtxVal::Node(String::new()),
        };
        out.push(CtxEntry {
            name: n.clone(),
            val,
        });
    }
    out
}

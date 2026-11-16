//! Port of TLC's debugger stack frames: `TLCStackFrame`,
//! `TLCStateStackFrame`, `TLCActionStackFrame`, `TLCInitStatesStackFrame`,
//! `TLCNextStatesStackFrame` and `TLCSyntheticStateStackFrame`.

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
    Value::Record(Arc::new(Record::new(names, vals)))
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
    Value::Record(Arc::new(Record::new(names, vals)))
}

/// A value of the Java `Context` (`tlc2.util.Context`) of a frame.
#[derive(Clone, Debug)]
pub enum CtxVal {
    Val(Value),
    /// A `LazyValue`: an expression in its environment.
    Lazy(IrRef, Env),
    /// A `SemanticNode` (operator argument): its location.
    Node(String),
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

/// Force a context value (`LazyValue` -> value; `unlazy`), with the frame's
/// states.
pub fn unlazy(spec: &Arc<Spec>, f: &Frame, v: &CtxVal) -> Result<Value, String> {
    match v {
        CtxVal::Val(v) => Ok(v.clone()),
        CtxVal::Node(s) => Err(s.clone()),
        CtxVal::Lazy(ir, env) => {
            let s = f.s();
            let t = f.t();
            let sv: Vec<Option<Value>> = s.as_ref().map(|s| (*s.vals).clone()).unwrap_or_default();
            let tv: Vec<Option<Value>> = t.as_ref().map(|t| (*t.vals).clone()).unwrap_or_default();
            let (s0, s1) = match f.kind {
                FrameKind::Action => (
                    crate::eval::StateView::Partial(&sv),
                    crate::eval::StateView::Partial(&tv),
                ),
                FrameKind::State | FrameKind::NextStates | FrameKind::Synthetic => (
                    crate::eval::StateView::Partial(&sv),
                    crate::eval::StateView::None,
                ),
                _ => (crate::eval::StateView::None, crate::eval::StateView::None),
            };
            let ctx = crate::eval::Ctx::new(spec, s0, s1);
            crate::eval::eval(&ctx, ir, env).map_err(|e| crate::checker::error_text(&e))
        }
    }
}

/// Context entries for the environment slots `slots` (innermost first)
/// with their names.
pub fn ctx_of_slots(slots: &[(&Slot, String)]) -> Vec<CtxEntry> {
    slots
        .iter()
        .map(|(s, n)| CtxEntry {
            name: n.clone(),
            val: match s.resolved() {
                Slot::Val(v) => CtxVal::Val(v.clone()),
                Slot::Thunk(t) => match t.cache.get() {
                    Some(v) if !crate::eval::is_nocache_value(v) => CtxVal::Val(v.clone()),
                    _ => CtxVal::Lazy(t.ir.clone(), t.env.clone()),
                },
                Slot::Let(defs, j, cache) => {
                    if defs[*j].arity > 0 || defs[*j].fcn.is_some() {
                        CtxVal::Node(String::new())
                    } else {
                        match cache.get() {
                            Some(v) => CtxVal::Val(v.clone()),
                            None => CtxVal::Node(String::new()),
                        }
                    }
                }
                Slot::Fwd(..) => CtxVal::Node(String::new()),
            },
        })
        .collect()
}

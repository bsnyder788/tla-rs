//! `TLCExt!CounterExample` and `TLCExt!ToTrace`: port of
//! `tlc2.value.impl.CounterExample` and of the way TLC binds it while it
//! checks the POSTCONDITIONs after a violation
//! (`Tool.checkPostConditionWithCounterExample`).
//!
//! A counterexample is the record `[action |-> A, state |-> S]` (plus
//! `console |-> FALSE` for a violation that TLC did not report on the console,
//! i.e. a later error of another worker): `S` is the set of `<<i, s>>` pairs of
//! the trace's states (numbered from 1, `s` the state as a record or its
//! ALIAS), `A` the set of `<<<<i, s>>, a, <<j, t>>>>` edges with `a` the
//! action record (`RecordValue(Action)`: name, location, and for actions
//! with parameters their context and names). A liveness counterexample adds
//! the edge that closes the lasso. Both sets are empty if TLC found no
//! violation.

use crate::checker::{features, Action, Shown};
use crate::compile::Spec;
use crate::ec;
use crate::value::*;
use crate::varc::VArc;
use std::cell::RefCell;

/// One state of a counterexample trace (`TLCStateInfo`).
pub struct Step {
    /// `TLCStateInfo.getStateNumber()`.
    pub num: usize,
    /// `TLCStateInfo.toRecordValue()`: the state (or its ALIAS) as a record.
    pub state: Value,
    /// `RecordValue(TLCStateInfo.getAction())`: the action that generated
    /// this state (unused for the first state).
    pub action: Value,
}

thread_local! {
    /// The counterexample bound while the POSTCONDITIONs are checked.
    static CURRENT: RefCell<Option<Value>> = const { RefCell::new(None) };
    /// `new CounterExample()` (no violation), shared so that `ToTrace` can
    /// recognize it.
    static EMPTY: Value = build(&[], None, true);
}

fn k(s: &str) -> IStr {
    intern(s)
}

/// What Java interns for a counterexample TLC does not build here (there are
/// no postconditions to bind it for): `CounterExample.<clinit>` and the
/// lookup of the `CounterExample` definition
/// (`Tool.checkPostConditionWithCounterExample`).
pub fn intern_unbuilt() {
    tla_front::intern::intern_all(tla_front::intern_java::COUNTER_EXAMPLE);
    intern("CounterExample");
}

/// `new CounterExample(trace, action, loopOrdinal, isConsole)`. `back` is the
/// action that closes the lasso and the (1-based) number of the state it
/// leads back to.
pub fn build(trace: &[Step], back: Option<(&Value, usize)>, console: bool) -> Value {
    // CounterExample.<clinit>
    tla_front::intern::intern_all(tla_front::intern_java::COUNTER_EXAMPLE);
    let mut states: Vec<Value> = Vec::with_capacity(trace.len());
    let mut actions: Vec<Value> = Vec::with_capacity(trace.len());
    for (i, st) in trace.iter().enumerate() {
        let r = Value::tuple(vec![Value::Int(st.num as i32), st.state.clone()]);
        if i > 0 {
            actions.push(Value::tuple(vec![
                states.last().unwrap().clone(),
                st.action.clone(),
                r.clone(),
            ]));
        }
        states.push(r);
    }
    if let Some((a, ordinal)) = back {
        if ordinal > 0 {
            if let (Some(last), Some(to)) = (states.last(), states.get(ordinal - 1)) {
                actions.push(Value::tuple(vec![last.clone(), a.clone(), to.clone()]));
            }
        }
    }
    let mut fields = vec![
        (k("action"), Value::set_enum(actions, false)),
        (k("state"), Value::set_enum(states, false)),
    ];
    if !console {
        fields.push((k("console"), FALSE));
    }
    Value::record(fields)
}

/// The value of `TLCExt!CounterExample`: the bound counterexample, or the
/// empty one.
pub fn current() -> Value {
    CURRENT
        .with(|c| c.borrow().clone())
        .unwrap_or_else(|| EMPTY.with(|e| e.clone()))
}

/// Evaluate `f` (the POSTCONDITION check) with `ce` bound to
/// `TLCExt!CounterExample`.
pub fn with_counter_example<R>(ce: Value, f: impl FnOnce() -> R) -> R {
    // Tool.checkPostConditionWithCounterExample: Spec.getCounterExampleDef
    // looks the definition up by name.
    intern("CounterExample");
    let saved = CURRENT.with(|c| c.borrow_mut().replace(ce));
    let r = f();
    CURRENT.with(|c| *c.borrow_mut() = saved);
    r
}

fn is_counter_example(v: &Value) -> bool {
    let Value::Record(r) = v else { return false };
    let same = |c: &Value| matches!(c, Value::Record(x) if VArc::ptr_eq(x, r));
    CURRENT.with(|c| c.borrow().as_ref().is_some_and(same)) || EMPTY.with(same)
}

/// `TLCExt!ToTrace(CE)` (`CounterExample.toTrace`).
pub fn to_trace(v: &Value) -> VResult<Value> {
    if !is_counter_example(v) {
        return Err(EvalError::code(
            ec::TLC_MODULE_ONE_ARGUMENT_ERROR,
            vec!["ToTrace".into(), "CounterExample".into(), ppr(v)],
        ));
    }
    let Value::Record(r) = v else { unreachable!() };
    let states = r
        .names
        .iter()
        .position(|n| n.as_str() == "state")
        .map(|i| r.values[i].clone())
        .unwrap_or_else(Value::empty_set);
    let elems: Vec<Value> = match &states {
        Value::Lazy(l) => match &**l {
            LazySet::Unnorm(e) => e.clone(),
            _ => (*states.to_set_vec()?).clone(),
        },
        _ => (*states.to_set_vec()?).clone(),
    };
    let mut out: Vec<Option<Value>> = vec![None; elems.len()];
    for e in &elems {
        if let Value::Tuple(t) = e {
            if let (Some(Value::Int(n)), Some(s)) = (t.first(), t.get(1)) {
                if let Some(slot) = out.get_mut((*n as usize).wrapping_sub(1)) {
                    *slot = Some(s.clone());
                }
            }
        }
    }
    Ok(Value::tuple(
        out.into_iter()
            .map(|s| s.unwrap_or_else(Value::empty_set))
            .collect(),
    ))
}

// ------------------------------------------------------------------ records

/// `RecordValue(Location)` of a span of module `module`.
pub fn location_record(spec: &Spec, sp: tla_front::ast::Span, module: u32) -> Value {
    let i = |n: u32| Value::Int(n as i32);
    Value::record(vec![
        (k("beginLine"), i(sp.line)),
        (k("beginColumn"), i(sp.col)),
        (k("endLine"), i(sp.end_line)),
        (k("endColumn"), i(sp.end_col.saturating_sub(1))),
        (
            k("module"),
            Value::str(
                spec.module_names
                    .get(module as usize)
                    .map(|s| s.as_str())
                    .unwrap_or("?"),
            ),
        ),
    ])
}

/// `RecordValue(Action.UNKNOWN)`.
pub fn unknown_action() -> Value {
    Value::record(vec![
        (k("name"), Value::str("UnnamedAction")),
        (
            k("location"),
            Value::record(vec![
                (k("beginLine"), Value::Int(0)),
                (k("beginColumn"), Value::Int(0)),
                (k("endLine"), Value::Int(0)),
                (k("endColumn"), Value::Int(0)),
                (k("module"), Value::str("--TLA+ BUILTINS--")),
            ]),
        ),
    ])
}

/// `RecordValue(Action)`: `[name, location]`, plus `context` (parameter name
/// -> value) and `parameters` (the names) for an action with parameters.
pub fn action_record(spec: &Spec, a: &Action) -> Value {
    let (sp, md) = a.loc.unwrap_or((a.ir.span, a.ir.module));
    let mut fields = vec![
        (
            k("name"),
            Value::str(a.name.as_deref().unwrap_or("UnnamedAction")),
        ),
        (k("location"), location_record(spec, sp, md)),
    ];
    if let Some(op) = a.op {
        let names = &spec.ops[op].params;
        if !names.is_empty() && a.params.len() >= names.len() {
            let vals = &a.params[a.params.len() - names.len()..];
            fields.push((
                k("context"),
                Value::record(
                    names
                        .iter()
                        .zip(vals.iter())
                        .map(|(n, v)| (k(n), v.clone()))
                        .collect(),
                ),
            ));
            fields.push((
                k("parameters"),
                Value::tuple(names.iter().map(|n| Value::str(n)).collect()),
            ));
        }
    }
    Value::record(fields)
}

/// The action record of a trace state given its label (`Action.toString()`
/// as printed in the trace): the action of `actions` with that label, the
/// initial predicate (`TLCStateMutExt`, i.e. `-debugger`) or `UNKNOWN`.
pub fn label_action(spec: &Spec, actions: &[Action], label: &str) -> Value {
    for a in actions {
        if a.location(spec) == label {
            return action_record(spec, a);
        }
    }
    let f = features();
    if f.debugger && f.init_label.as_deref() == Some(label) {
        if let Some(r) = &f.init_action {
            return r();
        }
    }
    unknown_action()
}

/// `TLCStateInfo.toRecordValue()` of a printed state: its ALIAS record or the
/// state's variables.
pub fn shown_record(spec: &Spec, s: &Shown) -> Value {
    match &s.alias {
        Some(fields) => Value::record(fields.iter().map(|(n, v)| (k(n), v.clone())).collect()),
        None => state_record(spec, &s.state),
    }
}

/// `RecordValue(TLCState)`.
pub fn state_record(spec: &Spec, s: &[Value]) -> Value {
    Value::record(
        spec.vars
            .iter()
            .zip(s.iter())
            .map(|(n, v)| (*n, v.clone()))
            .collect(),
    )
}

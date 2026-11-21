//! Port of `tlc2.debug.DebugTLCVariable` and of the `toTLCVariable` /
//! `getTLCVariables` methods of TLC's value classes: the DAP `Variable`
//! representation of TLA+ values, expanded lazily in the variables view.

use crate::debug::Rnd;
use crate::json::Json;
use crate::value::*;

/// A DAP `Variable` (`org.eclipse.lsp4j.debug.Variable`), or TLC's subclass
/// `DebugTLCVariable` if it carries a TLC value.
#[derive(Clone, Debug, Default)]
pub struct DebugVar {
    /// `DebugTLCVariable.vscodeVariableMenuContext`
    /// (`__vscodeVariableMenuContext`).
    pub menu_context: Option<String>,
    pub name: String,
    pub value: Option<String>,
    pub type_: Option<String>,
    pub variables_reference: i32,
    /// `DebugTLCVariable.tlcValue` (`None` for a plain `Variable`).
    pub tlc_value: Option<Value>,
    /// Is this a `DebugTLCVariable` (as opposed to a plain `Variable`)?
    pub debug: bool,
}

/// The placeholder `TLCStateStackFrame.NOT_EVAL` ("?") for variables not
/// assigned yet (`DebuggerValue`). A model value named `?` cannot come from
/// a spec or configuration.
pub fn not_eval() -> Value {
    Value::model(NOT_EVALUATED)
}

pub const NOT_EVALUATED: &str = "?";

pub fn is_not_eval(v: &Value) -> bool {
    matches!(v, Value::Model(m) if m.name.as_str() == NOT_EVALUATED)
}

/// `getClass().getSimpleName()` of the Java value class.
pub fn class_name(v: &Value) -> &'static str {
    match v {
        Value::Bool(_) => "BoolValue",
        Value::Int(_) => "IntValue",
        Value::Str(_) => "StringValue",
        Value::Model(_) => "ModelValue",
        Value::Set(_) => "SetEnumValue",
        Value::Interval(..) => "IntervalValue",
        Value::Tuple(_) => "TupleValue",
        Value::Record(_) => "RecordValue",
        Value::Fcn(_) => "FcnRcdValue",
        Value::FcnLambda(_) => "FcnLambdaValue",
        Value::Op(_) => "OpLambdaValue",
        Value::Lazy(l) => match &**l {
            LazySet::SetOfFcns(..) => "SetOfFcnsValue",
            LazySet::SetOfRcds(..) => "SetOfRcdsValue",
            LazySet::SetOfTuples(..) => "SetOfTuplesValue",
            LazySet::Subset(..) => "SubsetValue",
            LazySet::KSubset(..) => "KSubsetValue",
            LazySet::Union(..) => "UnionValue",
            LazySet::Cup(..) => "SetCupValue",
            LazySet::Cap(..) => "SetCapValue",
            LazySet::Diff(..) => "SetDiffValue",
            LazySet::Pred(..) => "SetPredValue",
            LazySet::Unnorm(..) => "SetEnumValue",
            LazySet::Nat
            | LazySet::Int
            | LazySet::Real
            | LazySet::StringSet
            | LazySet::Any
            | LazySet::Seq(..) => "UserValue",
        },
    }
}

/// `Value.getKindString()` (`ValueImage[getKind()]`).
fn kind_image(v: &Value) -> &'static str {
    match v {
        Value::Lazy(l) => match &**l {
            LazySet::Nat
            | LazySet::Int
            | LazySet::Real
            | LazySet::StringSet
            | LazySet::Any
            | LazySet::Seq(..) => "a special set constant",
            LazySet::Unnorm(..) => "a set of the form {e1, ... ,eN}",
            LazySet::KSubset(..) => "a set of the form SUBSET S",
            _ => crate::eval::kind_string(v),
        },
        _ => crate::eval::kind_string(v),
    }
}

/// `Value.getTypeString()`.
pub fn type_string(v: &Value) -> String {
    if is_not_eval(v) {
        // DebuggerValue.getTypeString
        return "Evaluation pending... (value has not been determined yet)".into();
    }
    format!("{}: {}", class_name(v), kind_image(v))
}

/// `Value.toString()`.
pub fn value_string(v: &Value) -> String {
    if is_not_eval(v) {
        return NOT_EVALUATED.into();
    }
    v.to_string()
}

/// `instanceof Enumerable || FcnRcdValue || RecordValue || TupleValue`.
fn is_structured(v: &Value) -> bool {
    match v {
        Value::Set(_)
        | Value::Interval(..)
        | Value::Tuple(_)
        | Value::Record(_)
        | Value::Fcn(_) => true,
        Value::Lazy(l) => !matches!(
            &**l,
            LazySet::Nat
                | LazySet::Int
                | LazySet::Real
                | LazySet::StringSet
                | LazySet::Any
                | LazySet::Seq(..)
        ),
        _ => false,
    }
}

/// `Value.isFinite()` of a structured value (records, tuples and functions
/// are finite).
fn is_finite(v: &Value) -> bool {
    match v {
        Value::Tuple(_) | Value::Record(_) | Value::Fcn(_) => true,
        _ => v.is_finite_set().unwrap_or(false),
    }
}

impl DebugVar {
    /// `new DebugTLCVariable(name)`.
    pub fn new(name: impl Into<String>) -> DebugVar {
        DebugVar {
            name: name.into(),
            debug: true,
            ..Default::default()
        }
    }

    /// A plain `Variable`.
    pub fn plain(name: impl Into<String>, value: impl Into<String>) -> DebugVar {
        DebugVar {
            name: name.into(),
            value: Some(value.into()),
            ..Default::default()
        }
    }

    /// `value.toTLCVariable(this, rnd)`.
    pub fn with_value(mut self, v: &Value, rnd: &mut Rnd) -> DebugVar {
        if let Value::Interval(..) = v {
            // IntervalValue.toTLCVariable: toSetEnum().toTLCVariable(..)
            if let Ok(elems) = v.to_set_vec() {
                return self.with_value(&Value::Set(elems), rnd);
            }
        }
        self.tlc_value = Some(v.clone());
        self.type_ = Some(type_string(v));
        self.value = Some(match v {
            // StringValue.toTLCVariable: unquoted (PrintVersion: escaped)
            Value::Str(_) => {
                let q = value_string(v);
                q.strip_prefix('"')
                    .and_then(|x| x.strip_suffix('"'))
                    .unwrap_or(&q)
                    .to_string()
            }
            _ => value_string(v),
        });
        if is_structured(v) && is_finite(v) {
            self.variables_reference = rnd.next_ref();
        }
        self
    }

    /// `DebugTLCVariable.newInstance(name, v, rnd)`.
    fn new_instance(name: String, v: &Value, rnd: &mut Rnd) -> DebugVar {
        let mut var = DebugVar::new(name);
        var.tlc_value = Some(v.clone());
        if is_structured(v) {
            var.variables_reference = rnd.next_ref();
        }
        var.with_value(v, rnd)
    }

    /// `DebugTLCVariable.getNested(rnd)` (`tlcValue.getTLCVariables(this, rnd)`).
    pub fn nested(&self, rnd: &mut Rnd) -> Vec<DebugVar> {
        let v = match &self.tlc_value {
            Some(v) => v,
            None => return vec![],
        };
        match v {
            Value::Set(elems) => elems
                .iter()
                .map(|e| {
                    // SetEnumValue.getTLCVariables
                    let mut n = Self::new_instance(value_string(e), e, rnd);
                    n.name = value_string(e);
                    n.value = Some(value_string(e));
                    n
                })
                .collect(),
            Value::Fcn(f) => {
                let doms: Vec<Value> = match &f.domain {
                    FcnDomain::Interval(lo, hi) => (*lo..=*hi).map(Value::Int).collect(),
                    FcnDomain::Values(vs) => (**vs).clone(),
                };
                doms.iter()
                    .zip(f.values.iter())
                    .map(|(d, val)| {
                        let mut n = Self::new_instance(value_string(d), val, rnd);
                        n.value = Some(value_string(val));
                        n.type_ = Some(type_string(val));
                        n
                    })
                    .collect()
            }
            Value::Record(r) => r
                .names
                .iter()
                .zip(r.values.iter())
                .map(|(k, val)| {
                    let mut n = Self::new_instance(k.as_str().to_string(), val, rnd);
                    n.value = Some(value_string(val));
                    n.type_ = Some(type_string(val));
                    n
                })
                .collect(),
            Value::Tuple(elems) => {
                let width = if elems.is_empty() {
                    // (int) (Math.log10(0) + 1) = Integer.MIN_VALUE
                    1
                } else {
                    (elems.len() as f64).log10() as usize + 1
                };
                elems
                    .iter()
                    .enumerate()
                    .map(|(i, val)| {
                        let name = format!("{:0width$}", i + 1, width = width);
                        let mut n = Self::new_instance(name, val, rnd);
                        n.value = Some(value_string(val));
                        n.type_ = Some(type_string(val));
                        n
                    })
                    .collect()
            }
            v if is_structured(v) && is_finite(v) => match v.to_set_vec() {
                // Value.getTLCVariables: the elements of a finite Enumerable.
                Ok(elems) => elems
                    .iter()
                    .map(|e| Self::new_instance(value_string(e), e, rnd))
                    .collect(),
                Err(_) => vec![],
            },
            _ => vec![],
        }
    }

    /// `DebugTLCVariable.compareTo`: name, then type, then value.
    pub fn compare(&self, o: &DebugVar) -> std::cmp::Ordering {
        java_cmp(&self.name, &o.name)
            .then_with(|| {
                java_cmp(
                    self.type_.as_deref().unwrap_or(""),
                    o.type_.as_deref().unwrap_or(""),
                )
            })
            .then_with(|| {
                java_cmp(
                    self.value.as_deref().unwrap_or(""),
                    o.value.as_deref().unwrap_or(""),
                )
            })
    }

    /// Gson serialization (lsp4j `Variable` with TLC's subclass field first).
    pub fn to_json(&self) -> Json {
        let mut o: Vec<(String, Json)> = vec![];
        if let Some(c) = &self.menu_context {
            o.push(("__vscodeVariableMenuContext".into(), Json::str(c.clone())));
        }
        o.push(("name".into(), Json::str(self.name.clone())));
        if let Some(v) = &self.value {
            o.push(("value".into(), Json::str(v.clone())));
        }
        if let Some(t) = &self.type_ {
            o.push(("type".into(), Json::str(t.clone())));
        }
        o.push((
            "variablesReference".into(),
            Json::int(self.variables_reference as i64),
        ));
        Json::Obj(o)
    }
}

/// `String.compareTo` (UTF-16 code units).
pub fn java_cmp(a: &str, b: &str) -> std::cmp::Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

/// `toSortedDistinctArray`: a `TreeSet` ordered by `compareTo` for
/// `DebugTLCVariable`s and by name otherwise.
pub fn sorted_distinct(vars: Vec<DebugVar>) -> Vec<DebugVar> {
    let mut out: Vec<DebugVar> = vec![];
    for v in vars {
        let pos = out.binary_search_by(|o| {
            if o.debug && v.debug {
                o.compare(&v)
            } else {
                java_cmp(&o.name, &v.name)
            }
        });
        if let Err(i) = pos {
            out.insert(i, v);
        }
    }
    out
}

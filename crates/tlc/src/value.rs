//! TLC values (port of `tlc2.value.impl.*`).
//!
//! Semantics mirrored from Java TLC:
//! * ordering (`compareTo`) used to normalize sets, records and function domains,
//! * equality with TLC's cross-representation rules (tuples are functions on 1..n,
//!   records are functions on strings, intervals are sets),
//! * FP64 fingerprints identical to the Java implementation,
//! * `toString` formatting.

use crate::fp64::{java_len, Fp64};
use crate::varc::VArc;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::sync::Arc;
pub use tla_front::intern::{intern, IStr};

// ValueConstants.java
pub const BOOLVALUE: u8 = 0;
pub const INTVALUE: u8 = 1;
pub const REALVALUE: u8 = 2;
pub const STRINGVALUE: u8 = 3;
pub const RECORDVALUE: u8 = 4;
pub const SETENUMVALUE: u8 = 5;
pub const SETPREDVALUE: u8 = 6;
pub const TUPLEVALUE: u8 = 7;
pub const FCNLAMBDAVALUE: u8 = 8;
pub const FCNRCDVALUE: u8 = 9;
pub const OPLAMBDAVALUE: u8 = 10;
pub const MODELVALUE: u8 = 21;

/// An evaluation error; `msg` is the exact text TLC would report.
///
/// Boxed so `VResult<T>` stays small on the hot path (`size_of::<EvalError>() == 8`).
#[derive(Debug, Clone)]
pub struct EvalError(Box<EvalErrorInner>);

#[derive(Debug, Clone)]
pub struct EvalErrorInner {
    pub msg: String,
    /// Optional EC code (default: EC.GENERAL).
    pub code: Option<i32>,
    pub params: Vec<String>,
    /// True iff Java would throw a `tlc2.tool.EvalException` here (as opposed to a
    /// `TLCRuntimeException` raised by `util.Assert.fail`). Java's `MethodValue`
    /// (module overrides) passes EvalExceptions through unchanged but wraps every
    /// other exception into `EC.TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE`.
    pub eval_exception: bool,
    /// Debugger marks (`crate::debug::EVAL_KNOWN`: the debugger has seen the
    /// error, `StatefulRuntimeException.setKnown`; `EVAL_RESET`: a
    /// `ResetEvalException`).
    pub dbg: u8,
    /// The class of a Java exception that is neither a `TLCRuntimeException`
    /// nor an `EvalException` (`ECGeneralMsg` reports its class name), e.g.
    /// [`WRONG_INVOCATION`].
    pub java_class: Option<&'static str>,
}

impl std::ops::Deref for EvalError {
    type Target = EvalErrorInner;
    #[inline]
    fn deref(&self) -> &EvalErrorInner {
        &self.0
    }
}

impl std::ops::DerefMut for EvalError {
    #[inline]
    fn deref_mut(&mut self) -> &mut EvalErrorInner {
        &mut self.0
    }
}

impl EvalError {
    /// `Assert.fail(msg)`.
    #[cold]
    pub fn new(msg: impl Into<String>) -> Self {
        EvalError(Box::new(EvalErrorInner {
            msg: msg.into(),
            code: None,
            params: vec![],
            eval_exception: false,
            dbg: 0,
            java_class: None,
        }))
    }
    /// `new EvalException(code, params)`.
    #[cold]
    pub fn code(code: i32, params: Vec<String>) -> Self {
        // Java's EvalException/TLCRuntimeException constructors call
        // MP.getMessage(code, params), which records the message.
        crate::mp::record(code, &params);
        EvalError(Box::new(EvalErrorInner {
            msg: String::new(),
            code: Some(code),
            params,
            eval_exception: true,
            dbg: 0,
            java_class: None,
        }))
    }
    /// `Assert.fail(code, params)` (a `TLCRuntimeException` carrying an EC code).
    #[cold]
    pub fn assert_code(code: i32, params: Vec<String>) -> Self {
        crate::mp::record(code, &params);
        EvalError(Box::new(EvalErrorInner {
            msg: String::new(),
            code: Some(code),
            params,
            eval_exception: false,
            dbg: 0,
            java_class: None,
        }))
    }
    /// A `java.lang.StackOverflowError` (neither a `TLCRuntimeException`
    /// nor an `EvalException`; reported as EC.SYSTEM_STACK_OVERFLOW).
    #[cold]
    pub fn stack_overflow() -> Self {
        EvalError(Box::new(EvalErrorInner {
            msg: String::new(),
            code: Some(crate::ec::SYSTEM_STACK_OVERFLOW),
            params: vec![],
            eval_exception: true,
            dbg: 0,
            java_class: Some("java.lang.StackOverflowError"),
        }))
    }
    pub fn is_stack_overflow(&self) -> bool {
        self.code == Some(crate::ec::SYSTEM_STACK_OVERFLOW)
            && self.java_class == Some("java.lang.StackOverflowError")
    }
    /// The class Java's `ECGeneralMsg` reports for this error.
    pub fn exception_class(&self) -> &'static str {
        match self.java_class {
            Some(c) => c,
            None if self.eval_exception => "tlc2.tool.EvalException",
            None => "java.lang.RuntimeException",
        }
    }
    /// Whether Java throws a `StatefulRuntimeException` (`EvalException` or
    /// `TLCRuntimeException`) rather than some other exception.
    pub fn is_stateful(&self) -> bool {
        self.java_class.is_none()
    }
    pub fn into_msg(self) -> String {
        self.0.msg
    }
}

/// `util.WrongInvocationException`, thrown by `ValueVec.ensureCapacity`.
pub const WRONG_INVOCATION: &str = "util.WrongInvocationException";

/// The initial capacity of `new ValueVec()`.
pub const VV_DEFAULT: usize = 10;

/// The number of elements a Java `ValueVec` created with initial capacity
/// `cap` can hold: `ensureCapacity` doubles it up to `TLCGlobals.setBound`
/// and throws once a full vector is at least that long.
#[inline]
pub fn vv_limit(cap: usize) -> usize {
    cap.max(set_bound() as usize)
}

/// `ValueVec.ensureCapacity`'s `WrongInvocationException`.
#[cold]
pub fn too_many_elements() -> EvalError {
    let mut e = EvalError::new(format!(
        "Attempted to construct a set with too many elements (>{}).",
        set_bound()
    ));
    e.java_class = Some(WRONG_INVOCATION);
    e
}

/// `StateVec.grow`'s `Assert.fail(EC.TLC_TOO_MNY_POSSIBLE_STATES)`: a
/// `StateVec` created with length `cap` holds at most [`vv_limit`]`(cap)`
/// states (it grows like a `ValueVec`).
#[cold]
pub fn too_many_states() -> EvalError {
    EvalError::assert_code(crate::ec::TLC_TOO_MNY_POSSIBLE_STATES, vec![])
}

/// `StateVec.addElement` on a vector that can hold `lim` states.
#[inline]
pub fn sv_check(len: usize, lim: usize) -> VResult<()> {
    if len >= lim {
        return Err(too_many_states());
    }
    Ok(())
}

/// `ValueVec.addElement` on a vector that can hold `lim` elements
/// ([`vv_limit`]).
#[inline]
pub fn vv_push(v: &mut Vec<Value>, x: Value, lim: usize) -> VResult<()> {
    if v.len() >= lim {
        return Err(too_many_elements());
    }
    v.push(x);
    Ok(())
}

pub type VResult<T> = Result<T, EvalError>;

#[derive(Debug)]
pub struct ModelValue {
    pub name: IStr,
    /// Typed model values `A_x` have type 'A'; untyped have 0.
    pub typ: u8,
}

/// A model value: unique per name (`ModelValue.mvTable`) and never freed,
/// so copying one needs no reference counting (which would be contended
/// when several workers handle states holding the same model values).
#[derive(Debug, Clone, Copy)]
pub struct Mv(&'static ModelValue);

impl std::ops::Deref for Mv {
    type Target = ModelValue;
    #[inline]
    fn deref(&self) -> &ModelValue {
        self.0
    }
}

/// `TLC_FEATURE_UNSUPPORTED`'s message when `new ModelValue(name)` would
/// exceed the number of model values TLC supports (`ModelValue.index` is
/// a short; Java checks `count > Short.MAX_VALUE`).
#[cold]
pub fn too_many_model_values(name: &str) -> String {
    format!(
        "TLC supports at most {} model values, but model value {} exceeds this limit.",
        i16::MAX as i32 + 1,
        name
    )
}

impl Mv {
    /// `ModelValue.add(name)` (`TLCModelValue`): like [`Mv::new`], but a
    /// new model value beyond the 32768th fails (`Assert.fail` with
    /// `TLC_FEATURE_UNSUPPORTED`).
    pub fn try_new(name: &str) -> Result<Mv, EvalError> {
        if crate::vos::model_value_count() > i16::MAX as usize && !Mv::exists(name) {
            return Err(EvalError::assert_code(
                crate::ec::TLC_FEATURE_UNSUPPORTED,
                vec![too_many_model_values(name)],
            ));
        }
        Ok(Mv::new(name))
    }

    /// Whether a model value named `name` exists.
    #[cold]
    fn exists(name: &str) -> bool {
        crate::vos::model_value_named(name)
    }

    /// The model value named `name` (`ModelValue.make`).
    pub fn new(name: &str) -> Mv {
        static TABLE: std::sync::Mutex<Option<HashMap<u32, &'static ModelValue>>> =
            std::sync::Mutex::new(None);
        // The port's internal sentinels (named "\0...") take no token of
        // Java's sequence.
        let name = if name.starts_with('\u{0}') {
            tla_front::intern::intern_private(name)
        } else {
            intern(name)
        };
        let mut t = TABLE.lock().unwrap_or_else(|e| e.into_inner());
        let m = t
            .get_or_insert_with(HashMap::new)
            .entry(name.tok())
            .or_insert_with(|| {
                let b = name.as_str().as_bytes();
                let typ = if b.len() > 2 && b[1] == b'_' { b[0] } else { 0 };
                let m: &'static ModelValue = Box::leak(Box::new(ModelValue { name, typ }));
                // ModelValue.index: model values are numbered in creation
                // order (the port's internal sentinels start with NUL).
                if !name.as_str().starts_with('\u{0}') {
                    crate::vos::register_model_value(Value::Model(Mv(m)));
                }
                m
            });
        Mv(m)
    }
}

static RECORD_VALUE_INIT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `RecordValue.<clinit>`: Java interns the strings of the class's static
/// fields when TLC creates its first record (or builds `TLCGet("config")`).
#[inline]
pub fn record_value_clinit() {
    if !RECORD_VALUE_INIT.load(std::sync::atomic::Ordering::Relaxed) {
        record_value_clinit_slow();
    }
}

#[cold]
#[inline(never)]
fn record_value_clinit_slow() {
    tla_front::intern::intern_all(tla_front::intern_java::RECORD_VALUE);
    RECORD_VALUE_INIT.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Shared field names and intern-order permutation for [`Record`] values.
/// Precomputed once per record literal (`IrKind::Record`) and shared across
/// `EXCEPT` updates without reallocating or re-sorting field names.
#[derive(Debug, Clone)]
pub struct RecordShape {
    pub names: VArc<Vec<IStr>>,
    pub order: Option<VArc<Vec<u32>>>,
}

impl RecordShape {
    pub fn new(names: Vec<IStr>) -> Self {
        let order = if names.windows(2).all(|w| w[0] < w[1]) {
            None
        } else {
            let mut idx: Vec<u32> = (0..names.len() as u32).collect();
            idx.sort_by(|&a, &b| names[a as usize].cmp(&names[b as usize]));
            Some(VArc::new(idx))
        };
        RecordShape {
            names: VArc::new(names),
            order,
        }
    }
    pub fn make_immortal(&self) {
        VArc::make_immortal(&self.names);
        if let Some(o) = &self.order {
            VArc::make_immortal(o);
        }
    }
}

#[derive(Debug)]
pub struct Record {
    /// Field names in construction order (Java `RecordValue` keeps the order
    /// in which the spec writes them and only sorts by intern order when it
    /// normalizes, e.g. to compare or fingerprint). Printing uses this order.
    pub names: VArc<Vec<IStr>>,
    pub values: Vec<Value>,
    /// Permutation into intern order (`None` if `names` is already sorted);
    /// computed once so normalizing views don't allocate.
    pub order: Option<VArc<Vec<u32>>>,
    /// A Java `FcnRcdValue` with string domain (built by `:>`/`@@`), which
    /// the port represents as a record: it behaves like a record except where
    /// Java tells the two classes apart (Json, error messages).
    pub fcn: bool,
}

impl Record {
    pub fn new(names: Vec<IStr>, values: Vec<Value>) -> Record {
        let shape = RecordShape::new(names);
        Record {
            names: shape.names,
            values,
            order: shape.order,
            fcn: false,
        }
    }
    #[inline]
    pub fn with_shape(shape: &RecordShape, values: Vec<Value>) -> Record {
        Record {
            names: shape.names.clone(),
            values,
            order: shape.order.clone(),
            fcn: false,
        }
    }
    /// Index of the i-th field in intern order.
    #[inline]
    pub fn at(&self, i: usize) -> usize {
        match &self.order {
            None => i,
            Some(o) => o[i] as usize,
        }
    }
    /// (name, value) pairs in intern order, without allocating.
    pub fn iter_sorted(&self) -> impl Iterator<Item = (&IStr, &Value)> {
        (0..self.names.len()).map(move |i| {
            let j = self.at(i);
            (&self.names[j], &self.values[j])
        })
    }
    pub fn is_normalized(&self) -> bool {
        self.order.is_none()
    }
    /// Normalized view (fields sorted by intern order).
    pub fn sorted(&self) -> std::borrow::Cow<'_, Record> {
        if self.is_normalized() {
            return std::borrow::Cow::Borrowed(self);
        }
        let n = self.names.len();
        let mut names = Vec::with_capacity(n);
        let mut values = Vec::with_capacity(n);
        for (k, v) in self.iter_sorted() {
            names.push(*k);
            values.push(v.clone());
        }
        std::borrow::Cow::Owned(Record {
            names: VArc::new(names),
            values,
            order: None,
            fcn: self.fcn,
        })
    }
}

impl Clone for Record {
    fn clone(&self) -> Self {
        Record {
            names: self.names.clone(),
            values: self.values.clone(),
            order: self.order.clone(),
            fcn: self.fcn,
        }
    }
}

#[derive(Debug, Clone)]
pub enum FcnDomain {
    /// Integer interval lo..hi (non-empty).
    Interval(i32, i32),
    /// Normalized (sorted, unique) domain elements. Shared: `[f EXCEPT ...]` and the states
    /// derived from a function keep its domain (as a set's elements are shared), so copying a
    /// function never touches the elements' reference counts.
    Values(VArc<Vec<Value>>),
}

#[derive(Debug, Clone)]
pub struct Fcn {
    pub domain: FcnDomain,
    pub values: Vec<Value>,
}

/// A set's elements, borrowed when possible (see [`Value::set_elems`]).
pub enum SetElems<'a> {
    Ref(&'a [Value]),
    Shared(VArc<Vec<Value>>),
    Owned(Vec<Value>),
}

impl std::ops::Deref for SetElems<'_> {
    type Target = [Value];
    #[inline]
    fn deref(&self) -> &[Value] {
        match self {
            SetElems::Ref(v) => v,
            SetElems::Shared(v) => v,
            SetElems::Owned(v) => v,
        }
    }
}

/// Lazily represented (possibly infinite) sets.
#[derive(Debug)]
pub enum LazySet {
    Nat,
    Int,
    Real,
    StringSet,
    /// [D -> R]
    SetOfFcns(Value, Value),
    /// [a : A, b : B]
    SetOfRcds(Vec<IStr>, Vec<Value>),
    /// A \X B \X ...
    SetOfTuples(Vec<Value>),
    Subset(Value),
    /// `FiniteSetsExt!kSubset(k, S)` (`KSubsetValue`).
    KSubset(i32, Value),
    Union(Value),
    Cup(Value, Value),
    Cap(Value, Value),
    Diff(Value, Value),
    /// Seq(S)
    Seq(Value),
    /// {x \in S : P(x)} with a membership predicate closure.
    Pred(Value, Arc<dyn PredFn>),
    /// TLC!Any (`tlc2.module.AnySet`): contains every value.
    Any,
    /// An enumerated set (`SetEnumValue`) whose elements could not be
    /// normalized (incomparable elements), in construction order.
    Unnorm(Vec<Value>),
}

pub trait PredFn: Send + Sync + std::fmt::Debug {
    /// The predicate of an element being enumerated.
    fn test(&self, v: &Value) -> VResult<bool>;
    /// The predicate of a candidate element (`SetPredValue.member`, whose
    /// error messages differ from the enumeration's).
    fn test_member(&self, v: &Value) -> VResult<bool> {
        self.test(v)
    }
    /// The predicate's location (`SetPredValue.pred.toString()`).
    fn describe(&self) -> String;
    /// `SetPredValue.toString` with `TLCGlobals.expand = false` (-terse):
    /// `{x \in S : <expression line .., col .. of module M> }` given the
    /// printed domain `S` (`None` if the bound names / predicate location are
    /// unknown; the printer then uses `x` and [`PredFn::describe`]).
    fn terse_string(&self, _domain: &Value) -> Option<String> {
        None
    }
}

/// A function value defined by a lambda over a (possibly infinite) domain:
/// `[x \in S |-> e]` or a recursive function definition.
pub trait FcnFn: Send + Sync + std::fmt::Debug {
    fn domain(&self) -> &Value;
    fn apply(&self, arg: &Value) -> VResult<Value>;
    /// Downcasting hook (used for EXCEPT on lazy functions).
    fn as_any(&self) -> &dyn std::any::Any;
    /// `FcnLambdaValue.toString` with `TLCGlobals.expand = false` (-terse):
    /// `[x \in S |-> <expression line .., col .. of module M>]`. `None`
    /// (Java: `params == null`) prints the explicit function as with expand.
    fn terse_string(&self) -> Option<String> {
        None
    }
    /// Does TLC keep this function a `FcnLambdaValue` (a recursive function
    /// or a domain that is not `Reducible`) rather than convert it to a
    /// `FcnRcdValue` when it is constructed?
    fn keeps_lambda(&self) -> bool {
        false
    }
    /// The domain and values (`FcnLambdaValue.toFcnRcd`), evaluated (no
    /// caching, see [`FcnFn::cache`]).
    fn fcn_parts(&self) -> VResult<(Vec<Value>, Vec<Value>)> {
        lambda_parts(self)
    }
    /// The conversion cache of this function (`FcnLambdaValue.fcnRcd`), if
    /// it has one and caching is enabled.
    fn cache(&self) -> Option<&FcnCache> {
        None
    }
}

/// The memoized conversion of a lazily represented function: TLC converts a
/// `FcnLambdaValue` once (`toFcnRcd` stores the `FcnRcdValue` in `fcnRcd`)
/// and uses the result from then on. A failed conversion is not cached.
#[derive(Debug, Default)]
pub struct FcnCache {
    /// [`Value::to_explicit_fcn`].
    explicit: std::sync::OnceLock<Value>,
}

/// [`Value::to_explicit_fcn`] of a lazily represented function
/// (`FcnLambdaValue.toFcnRcd`).
#[inline(never)]
fn lambda_to_explicit(fl: &dyn FcnFn) -> VResult<Value> {
    let cache = fl.cache();
    if let Some(v) = cache.and_then(|c| c.explicit.get()) {
        return Ok(v.clone());
    }
    let interval = match fl.domain() {
        Value::Interval(lo, hi) if lo <= hi => Some(*lo),
        _ => None,
    };
    let (d, v) = fl.fcn_parts()?;
    // FcnLambdaValue.toFcnRcd: over an IntervalValue, the FcnRcdValue keeps
    // the interval.
    let r = match interval {
        Some(lo) if d.len() == v.len() && !v.is_empty() => make_interval_fcn(lo, v),
        _ => make_fcn(d, v)?,
    };
    Ok(match cache {
        Some(c) => c.explicit.get_or_init(|| r).clone(),
        None => r,
    })
}

/// [`Value::to_fcn_parts`] of a lazily represented function: the parts of
/// its (cached) conversion if it has a cache, else evaluated in the order
/// of the domain's enumeration.
#[inline(never)]
fn lambda_to_parts(f: &dyn FcnFn) -> VResult<(Vec<Value>, Vec<Value>)> {
    if f.cache().is_some() {
        return Ok(lambda_to_explicit(f)?.to_fcn_parts()?.unwrap_or_default());
    }
    f.fcn_parts()
}

/// A function's parts sorted by domain element: computed, or borrowed from
/// the (normalized) cached conversion of a lazily represented function.
enum SortedParts {
    Owned(Vec<Value>, Vec<Value>),
    Fcn(VArc<Fcn>),
}

impl SortedParts {
    fn parts(&self) -> (&[Value], &[Value]) {
        match self {
            SortedParts::Owned(d, v) => (d, v),
            SortedParts::Fcn(f) => match &f.domain {
                FcnDomain::Values(d) => (d, &f.values),
                FcnDomain::Interval(..) => unreachable!("SortedParts::Fcn has a Values domain"),
            },
        }
    }
}

/// `a`'s function parts sorted by domain element (`sort_fcn`); a lazily
/// represented function with a conversion cache is converted (once) first,
/// and the normalized domain of its `FcnRcdValue` is used as it is.
#[inline(never)]
fn sorted_fcn_parts(a: &Value) -> VResult<SortedParts> {
    if let Value::FcnLambda(f) = a {
        if f.cache().is_some() {
            let e = lambda_to_explicit(&***f)?;
            if let Value::Fcn(fr) = &e {
                if matches!(fr.domain, FcnDomain::Values(_)) {
                    return Ok(SortedParts::Fcn(fr.clone()));
                }
            }
            let (d, v) = sort_fcn_parts(&e)?;
            return Ok(SortedParts::Owned(d, v));
        }
    }
    let (d, v) = sort_fcn_parts(a)?;
    Ok(SortedParts::Owned(d, v))
}

/// Operator values (LAMBDA, operators passed as arguments).
pub trait OpFn: Send + Sync + std::fmt::Debug {
    fn arity(&self) -> usize;
    fn call(&self, args: &[Value]) -> VResult<Value>;
    fn name(&self) -> String;
    /// `toString()`: by default the name.
    fn display(&self) -> String {
        self.name()
    }
    /// Apply to unevaluated arguments (`OpLambdaValue.eval` binds
    /// `LazyValue`s); `None` if the operator takes values.
    fn call_lazy(
        &self,
        _ctx: &crate::eval::Ctx,
        _args: &[crate::ir::IrRef],
        _env: &crate::eval::Env,
    ) -> Option<VResult<Value>> {
        None
    }
    /// A user-defined operator (`Some(true)`: a LAMBDA) and the location of
    /// its definition (module index, span).
    fn source(&self) -> Option<(bool, u32, tla_front::ast::Span)> {
        None
    }
}

#[derive(Debug)]
pub struct LazyCell {
    pub kind: LazySet,
    elems: std::sync::OnceLock<VArc<Vec<Value>>>,
    /// Cached fingerprint contribution `(poly, F(0, self), byte_len)` shared
    /// across all workers (avoids per-worker re-hashing and `FP_CACHE` weak refs).
    fp: std::sync::OnceLock<(u64, u64, u64)>,
    java: std::sync::atomic::AtomicBool,
}

/// Reference-counted [`LazySet`] with its enumeration cache stored inline
/// (eliminating the global sharded mutex table and sweep pauses).
#[derive(Clone, Debug)]
pub struct LazyVal(VArc<LazyCell>);

impl LazyVal {
    #[inline]
    pub fn new(kind: LazySet) -> Self {
        LazyVal(VArc::new(LazyCell {
            kind,
            elems: std::sync::OnceLock::new(),
            fp: std::sync::OnceLock::new(),
            java: std::sync::atomic::AtomicBool::new(false),
        }))
    }
    #[inline]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        VArc::ptr_eq(&a.0, &b.0)
    }
    #[inline]
    pub fn as_ptr(this: &Self) -> *const LazyCell {
        VArc::as_ptr(&this.0)
    }
    #[inline]
    pub fn strong_count(this: &Self) -> usize {
        VArc::strong_count(&this.0)
    }
    #[inline]
    pub fn downgrade(this: &Self) -> crate::varc::VWeak<LazyCell> {
        VArc::downgrade(&this.0)
    }
    #[inline]
    pub fn make_immortal(this: &Self) {
        VArc::make_immortal(&this.0);
    }
    #[inline]
    pub fn is_immortal(this: &Self) -> bool {
        VArc::is_immortal_value(&this.0)
    }
}

impl std::ops::Deref for LazyVal {
    type Target = LazySet;
    #[inline]
    fn deref(&self) -> &LazySet {
        &self.0.kind
    }
}

#[derive(Clone, Debug)]
pub enum Value {
    Bool(bool),
    Int(i32),
    Str(IStr),
    Model(Mv),
    /// Normalized finite enumerated set.
    Set(VArc<Vec<Value>>),
    /// lo..hi; empty if hi < lo.
    Interval(i32, i32),
    Tuple(VArc<Vec<Value>>),
    Record(VArc<Record>),
    Fcn(VArc<Fcn>),
    Lazy(LazyVal),
    FcnLambda(Arc<Box<dyn FcnFn>>),
    Op(Arc<Box<dyn OpFn>>),
}

const _: () = assert!(std::mem::size_of::<EvalError>() == 8);
const _: () = assert!(std::mem::size_of::<Value>() == 16);
const _: () = assert!(std::mem::size_of::<VResult<()>>() == 8);
const _: () = assert!(std::mem::size_of::<VResult<Value>>() == 16);

impl Value {
    #[inline]
    pub fn lazy(s: LazySet) -> Value {
        Value::Lazy(LazyVal::new(s))
    }
    #[inline]
    pub fn fcn_lambda<F: FcnFn + 'static>(f: F) -> Value {
        Value::FcnLambda(Arc::new(Box::new(f)))
    }
    #[inline]
    pub fn op<O: OpFn + 'static>(o: O) -> Value {
        Value::Op(Arc::new(Box::new(o)))
    }
}

pub const TRUE: Value = Value::Bool(true);
pub const FALSE: Value = Value::Bool(false);

thread_local! {
    static PRINT_NORMALIZED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// While alive, records print with their fields in intern order. Java's
/// `RecordValue.fingerPrint` normalizes (sorts) a record in place, so the
/// values of a state TLC has fingerprinted print normalized, while e.g. a
/// fresh record passed to `Print` keeps the order the spec wrote.
pub struct NormalizedPrint(bool);

impl NormalizedPrint {
    pub fn enter() -> NormalizedPrint {
        NormalizedPrint(PRINT_NORMALIZED.with(|c| c.replace(true)))
    }
}

impl Drop for NormalizedPrint {
    fn drop(&mut self) {
        PRINT_NORMALIZED.with(|c| c.set(self.0));
    }
}

/// True while records print with their fields in intern order (see
/// [`NormalizedPrint`]).
pub fn print_normalized() -> bool {
    PRINT_NORMALIZED.with(|c| c.get())
}

/// `Values.ppr(value.toString())` (80-column pretty printing).
pub fn ppr(v: &Value) -> String {
    crate::pretty::ppr(v)
}

impl Value {
    pub fn str(s: &str) -> Value {
        Value::Str(intern(s))
    }

    pub fn model(name: &str) -> Value {
        Value::Model(Mv::new(name))
    }

    pub fn empty_set() -> Value {
        Value::Set(VArc::new(Vec::new()))
    }

    /// Build a set from arbitrary elements (sorts and dedups by TLC order).
    ///
    /// Like Java's `SetEnumValue`, a set whose elements TLC cannot compare is
    /// kept unnormalized (and only fails when it has to be normalized, e.g. to
    /// be enumerated, compared or fingerprinted); membership in it is decided
    /// by a linear `equals` scan.
    pub fn set_from(mut v: Vec<Value>) -> VResult<Value> {
        let n = v.len();
        if n <= 1 {
            return Ok(Value::Set(VArc::new(v)));
        }
        // Fast check: already strictly sorted (zero extra allocations, zero clones).
        let mut sorted = true;
        let mut has_dup = false;
        for i in 1..n {
            match v[i - 1].cmp_tlc(&v[i]) {
                Ok(Ordering::Less) => {}
                Ok(Ordering::Equal) => {
                    has_dup = true;
                }
                Ok(Ordering::Greater) => {
                    sorted = false;
                    break;
                }
                Err(_) => return Ok(Value::lazy(LazySet::Unnorm(v))),
            }
        }
        if sorted {
            if has_dup {
                let mut w = 1;
                for r in 1..n {
                    if v[w - 1].cmp_tlc(&v[r])? != Ordering::Equal {
                        if w != r {
                            v.swap(w, r);
                        }
                        w += 1;
                    }
                }
                v.truncate(w);
            }
            return Ok(Value::Set(VArc::new(v)));
        }
        // Sort an index permutation first so `v` stays untouched in construction
        // order if any elements are mutually incomparable.
        let mut stack_ord = [0usize; 16];
        let mut heap_ord: Vec<usize>;
        let ord: &mut [usize] = if n <= 16 {
            for i in 0..n {
                stack_ord[i] = i;
            }
            &mut stack_ord[..n]
        } else {
            heap_ord = (0..n).collect();
            &mut heap_ord[..]
        };
        let mut ok = true;
        ord.sort_by(|&a, &b| match v[a].cmp_tlc(&v[b]) {
            Ok(o) => o,
            Err(_) => {
                ok = false;
                Ordering::Equal
            }
        });
        if !ok {
            return Ok(Value::lazy(LazySet::Unnorm(v)));
        }
        // Apply permutation `ord` in-place so `v[i]` receives original `v[ord[i]]`
        // (zero extra Vec allocations, zero Value clones).
        for i in 0..n {
            if ord[i] == i || ord[i] == usize::MAX {
                continue;
            }
            let mut cur = i;
            let mut next = ord[cur];
            while next != i {
                v.swap(cur, next);
                ord[cur] = usize::MAX;
                cur = next;
                next = ord[cur];
            }
            ord[cur] = usize::MAX;
        }
        // Dedup adjacent equals in-place.
        let mut w = 1;
        for r in 1..n {
            if v[w - 1].cmp_tlc(&v[r])? != Ordering::Equal {
                if w != r {
                    v.swap(w, r);
                }
                w += 1;
            }
        }
        v.truncate(w);
        Ok(Value::Set(VArc::new(v)))
    }

    /// `new SetEnumValue(elems, isNorm)`. A normalized set is a
    /// [`Value::Set`] (sorted, membership by binary search with `compareTo`);
    /// an unnormalized one keeps its construction order as
    /// `LazySet::Unnorm` (membership by a linear `equals` scan, enumeration
    /// in construction order) until it is normalized, e.g. by
    /// [`Value::deep_normalize`]. `is_norm` asserts that `elems` is sorted.
    pub fn set_enum(elems: Vec<Value>, is_norm: bool) -> Value {
        if is_norm {
            Value::Set(VArc::new(elems))
        } else {
            Value::lazy(LazySet::Unnorm(elems))
        }
    }

    /// Build a set from elements already sorted and unique.
    pub fn set_sorted(v: Vec<Value>) -> Value {
        Value::Set(VArc::new(v))
    }

    pub fn tuple(v: Vec<Value>) -> Value {
        Value::Tuple(VArc::new(v))
    }

    /// Record in the given field order (duplicate names keep the first).
    pub fn record(fields: Vec<(IStr, Value)>) -> Value {
        let mut seen: Vec<IStr> = Vec::with_capacity(fields.len());
        let mut values = Vec::with_capacity(fields.len());
        for (n, v) in fields {
            if !seen.contains(&n) {
                seen.push(n);
                values.push(v);
            }
        }
        let names = seen;
        Value::Record(VArc::new(Record::new(names, values)))
    }

    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Bool(_) => "boolean",
            Value::Int(_) => "integer",
            Value::Str(_) => "string",
            Value::Model(_) => "model value",
            Value::Set(_) | Value::Interval(..) | Value::Lazy(_) => "set",
            Value::Tuple(_) => "tuple",
            Value::Record(_) => "record",
            Value::Fcn(_) | Value::FcnLambda(_) => "function",
            Value::Op(_) => "operator",
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        if let Value::Bool(b) = self {
            Some(*b)
        } else {
            None
        }
    }

    pub fn as_int(&self) -> Option<i32> {
        if let Value::Int(i) = self {
            Some(*i)
        } else {
            None
        }
    }

    pub fn is_set(&self) -> bool {
        matches!(self, Value::Set(_) | Value::Interval(..) | Value::Lazy(_))
    }

    pub fn is_fcn_like(&self) -> bool {
        matches!(
            self,
            Value::Tuple(_) | Value::Record(_) | Value::Fcn(_) | Value::FcnLambda(_)
        )
    }

    // ------------------------------------------------------------ sets

    /// Enumerate a finite set in TLC normalized order.
    pub fn to_set_vec(&self) -> VResult<VArc<Vec<Value>>> {
        match self {
            Value::Set(v) => Ok(v.clone()),
            Value::Interval(lo, hi) => {
                let mut v = Vec::with_capacity(interval_size(*lo, *hi)?);
                let mut i = *lo as i64;
                while i <= *hi as i64 {
                    v.push(Value::Int(i as i32));
                    i += 1;
                }
                Ok(VArc::new(v))
            }
            Value::Lazy(l) => {
                if let Some(v) = lazy_cache_get(l, false) {
                    return Ok(v);
                }
                let v = VArc::new(enumerate_lazy(l, self)?);
                lazy_cache_put(l, &v, false);
                Ok(v)
            }
            Value::Model(_)
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Tuple(_)
            | Value::Record(_)
            | Value::Fcn(_)
            | Value::FcnLambda(_)
            | Value::Op(_) => Err(EvalError::new(format!(
                "Attempted to enumerate a non-set value:\n{}",
                ppr(self)
            ))),
        }
    }

    /// Cardinality of a finite set (Java `size()`).
    #[inline]
    pub fn set_size(&self) -> VResult<usize> {
        match self {
            Value::Set(v) => Ok(v.len()),
            Value::Lazy(_) => match self.set_size_inner() {
                Ok(n) => Ok(n),
                Err(e) => self.set_size_failed(e),
            },
            _ => self.set_size_inner(),
        }
    }

    /// `size()` of a lazy set failed: a `FingerprintException` when the set
    /// has a source (like every Java method of these values).
    #[cold]
    #[inline(never)]
    fn set_size_failed(&self, e: EvalError) -> VResult<usize> {
        crate::eval::fpsrc::wrap(self, Err(e))
    }

    fn set_size_inner(&self) -> VResult<usize> {
        match self {
            Value::Set(v) => Ok(v.len()),
            Value::Interval(lo, hi) => interval_size(*lo, *hi),
            Value::Lazy(l) => match &**l {
                LazySet::SetOfFcns(d, r) => {
                    if d.is_empty_set()? {
                        return Ok(1);
                    }
                    if r.is_empty_set()? {
                        return Ok(0);
                    }
                    let rs = r.set_size()?;
                    if rs == 1 {
                        return Ok(1);
                    }
                    let ds = d.set_size()?;
                    pow_checked(rs, ds, self)
                }
                LazySet::KSubset(k, s) => crate::ksubset::size(*k, s),
                LazySet::Subset(s) => {
                    let n = s.set_size()?;
                    if n >= 31 {
                        return Err(EvalError::assert_code(
                            crate::ec::TLC_MODULE_OVERFLOW,
                            vec![format!("the number of elements in:\n{}", ppr(self))],
                        ));
                    }
                    Ok(1usize << n)
                }
                LazySet::SetOfTuples(ss) => {
                    if self.is_empty_set()? {
                        return Ok(0);
                    }
                    let mut n: i64 = 1;
                    for s in ss {
                        n *= s.set_size()? as i64;
                        if n > i32::MAX as i64 {
                            return Err(EvalError::new(format!(
                                "Overflow when computing the number of elements in {}",
                                ppr(self)
                            )));
                        }
                    }
                    Ok(n as usize)
                }
                LazySet::SetOfRcds(_, ss) => {
                    if self.is_empty_set()? {
                        return Ok(0);
                    }
                    let mut n: i64 = 1;
                    for s in ss {
                        n *= s.set_size()? as i64;
                        if n > i32::MAX as i64 {
                            return Err(EvalError::assert_code(
                                crate::ec::TLC_MODULE_OVERFLOW,
                                vec![format!("the number of elements in:\n{}", ppr(self))],
                            ));
                        }
                    }
                    Ok(n as usize)
                }
                LazySet::Nat
                | LazySet::Int
                | LazySet::Real
                | LazySet::StringSet
                | LazySet::Any
                | LazySet::Seq(_) => Err(EvalError::new(format!(
                    "Attempted to compute the number of elements in the overridden value {}.",
                    ppr(self)
                ))),
                _ => Ok(self.to_set_vec()?.len()),
            },
            Value::Bool(_) => Err(EvalError::new(format!(
                "Attempted to compute the number of elements in the boolean {}.",
                ppr(self)
            ))),
            Value::Int(_) => Err(EvalError::new(format!(
                "Attempted to compute the number of elements in the integer {}.",
                ppr(self)
            ))),
            Value::Str(_) => Err(EvalError::new(format!(
                "Attempted to compute the number of elements in the string {}.",
                ppr(self)
            ))),
            Value::Model(_) => Err(EvalError::new(format!(
                "Attempted to compute the number of elements in the model value {}.",
                ppr(self)
            ))),
            Value::Op(_) => Err(EvalError::new(format!(
                "Attempted to compute the number of elements in the operator {}.",
                ppr(self)
            ))),
            Value::Tuple(t) => Ok(t.len()),
            Value::Record(r) => Ok(r.names.len()),
            Value::Fcn(f) => Ok(f.values.len()),
            Value::FcnLambda(_) => Ok(self.to_fcn_parts()?.map(|p| p.0.len()).unwrap_or(0)),
        }
    }

    /// Java `isEmpty()` for sets.
    pub fn is_empty_set(&self) -> VResult<bool> {
        match self {
            Value::Set(v) => Ok(v.is_empty()),
            Value::Interval(lo, hi) => Ok(hi < lo),
            Value::Lazy(l) => match &**l {
                LazySet::Any => Err(EvalError::new(format!(
                    "Shouldn't call isEmpty() on value {}",
                    ppr(self)
                ))),
                LazySet::Nat
                | LazySet::Int
                | LazySet::Real
                | LazySet::StringSet
                | LazySet::Seq(_) => Ok(false),
                LazySet::SetOfFcns(d, r) => Ok(!d.is_empty_set()? && r.is_empty_set()?),
                LazySet::SetOfRcds(_, ss) | LazySet::SetOfTuples(ss) => {
                    for s in ss {
                        if s.is_empty_set()? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                LazySet::Subset(_) => Ok(false),
                LazySet::KSubset(k, s) => crate::ksubset::has_no_elements(*k, s),
                LazySet::Unnorm(v) => Ok(v.is_empty()),
                // `elements().nextElement() == null`
                LazySet::Cup(a, b) => {
                    if !a.is_enumerable() || !b.is_enumerable() {
                        return Ok(elements_lazy(l, self)?.is_empty());
                    }
                    Ok(a.is_empty_set()? && b.is_empty_set()?)
                }
                LazySet::Union(s) => {
                    if !s.is_enumerable() {
                        return Ok(elements_lazy(l, self)?.is_empty());
                    }
                    for x in s.elements()? {
                        if !x.is_enumerable() {
                            return Ok(elements_lazy(l, self)?.is_empty());
                        }
                        if !x.is_empty_set()? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                _ => Ok(elements_lazy(l, self)?.is_empty()),
            },
            _ => Err(EvalError::new(format!(
                "Shouldn't call isEmpty() on value {}",
                ppr(self)
            ))),
        }
    }

    /// Java `isFinite()`.
    pub fn is_finite_set(&self) -> VResult<bool> {
        match self {
            Value::Set(_) | Value::Interval(..) => Ok(true),
            Value::Lazy(l) => Ok(match &**l {
                LazySet::Nat | LazySet::Int | LazySet::Real | LazySet::StringSet | LazySet::Any => {
                    false
                }
                LazySet::Seq(r) => r.is_finite_set()? && r.is_empty_set()?,
                LazySet::SetOfFcns(d, r) => {
                    let fd = d.is_finite_set()?;
                    if fd && d.is_empty_set()? {
                        return Ok(true);
                    }
                    let fr = r.is_finite_set()?;
                    if fr && r.is_empty_set()? {
                        return Ok(true);
                    }
                    if fd && fr {
                        return Ok(true);
                    }
                    fr && r.set_size()? == 1
                }
                LazySet::SetOfRcds(_, ss) | LazySet::SetOfTuples(ss) => {
                    let mut all = true;
                    for s in ss {
                        if s.is_finite_set()? {
                            if s.is_empty_set()? {
                                return Ok(true);
                            }
                        } else {
                            all = false;
                        }
                    }
                    all
                }
                LazySet::Subset(s) => s.is_finite_set()?,
                LazySet::KSubset(k, s) => crate::ksubset::is_finite(*k, s)?,
                LazySet::Union(s) => {
                    if !s.is_enumerable() {
                        return Err(EvalError::new(format!(
                            "Attempted to check if the nonenumerable set:\n{}\nis a finite set.",
                            ppr(self)
                        )));
                    }
                    for x in s.elements()? {
                        if !x.is_finite_set()? {
                            return Ok(false);
                        }
                    }
                    true
                }
                LazySet::Cup(a, b) => a.is_finite_set()? && b.is_finite_set()?,
                LazySet::Cap(a, b) => {
                    if !a.is_finite_set()? && !b.is_finite_set()? {
                        return Err(EvalError::new(format!(
                            "Attempted to check if the set {}is finite.",
                            ppr(self)
                        )));
                    }
                    true
                }
                LazySet::Diff(a, b) => {
                    if a.is_finite_set()? {
                        true
                    } else if !b.is_finite_set()? {
                        return Err(EvalError::new(format!(
                            "Attempted to check if the set {}is finite.",
                            ppr(self)
                        )));
                    } else {
                        false
                    }
                }
                LazySet::Pred(s, _) => {
                    if !s.is_finite_set()? {
                        return Err(EvalError::new(format!(
                            "Attempted to check if expression of form {{x \\in S : p(x)}} is a finite set, but cannot check if S:\n{}\nis finite.",
                            ppr(s)
                        )));
                    }
                    true
                }
                LazySet::Unnorm(_) => true,
            }),
            Value::Fcn(_) | Value::Tuple(_) | Value::Record(_) | Value::FcnLambda(_) => Ok(true),
            Value::Bool(_) => Err(EvalError::new(format!(
                "Attempted to check if the boolean {} is a finite set.",
                ppr(self)
            ))),
            Value::Int(_) => Err(EvalError::new(format!(
                "Attempted to check if the integer {} is a finite set.",
                ppr(self)
            ))),
            Value::Str(_) => Err(EvalError::new(format!(
                "Attempted to check if the string {} is a finite set.",
                ppr(self)
            ))),
            Value::Model(_) => Err(EvalError::new(format!(
                "Attempted to check if the model value {} is a finite set.",
                ppr(self)
            ))),
            Value::Op(_) => Err(EvalError::new(format!(
                "Attempted to check if the operator {} is a finite set.",
                ppr(self)
            ))),
        }
    }

    /// `elem \in self`. Like every Java `member`, a failure is wrapped in a
    /// `FingerprintException` when this value has a source.
    pub fn member(&self, elem: &Value) -> VResult<bool> {
        crate::eval::fpsrc::wrap(self, self.member_inner(elem))
    }

    fn member_inner(&self, elem: &Value) -> VResult<bool> {
        match self {
            // SetEnumValue.member of a normalized set: ValueVec.search(elem,
            // true), a binary search calling `elem.compareTo(elems[mid])`
            // (unnormalized sets are `LazySet::Unnorm`: linear `equals`).
            Value::Set(v) => {
                if let Some(b) = member_simple(v, elem) {
                    return Ok(b);
                }
                let (mut low, mut high) = (0usize, v.len());
                while low < high {
                    let mid = low + ((high - low) >> 1);
                    match elem.cmp_tlc(&v[mid])? {
                        Ordering::Equal => return Ok(true),
                        Ordering::Less => high = mid,
                        Ordering::Greater => low = mid + 1,
                    }
                }
                Ok(false)
            }
            // IntervalValue.member
            Value::Interval(lo, hi) => match elem {
                Value::Int(i) => Ok(i >= lo && i <= hi),
                Value::Model(m) if m.typ == 0 => Ok(false),
                _ if lo > hi => Ok(false),
                _ => Err(EvalError::new(format!(
                    "Attempted to check if the value:\n{}\nis in the integer interval {}",
                    ppr(elem),
                    ppr(self)
                ))),
            },
            Value::Lazy(l) => member_lazy(l, elem, self),
            Value::Bool(_) => Err(EvalError::new(format!(
                "Attempted to check if the value:\n{}\nis an element of the boolean {}",
                ppr(elem),
                ppr(self)
            ))),
            Value::Int(_) => Err(EvalError::new(format!(
                "Attempted to check if the value:\n{}\nis an element of the integer {}",
                ppr(elem),
                ppr(self)
            ))),
            Value::Str(_) => Err(EvalError::new(format!(
                "Attempted to check if the value:\n{}\nis an element of the string {}",
                ppr(elem),
                ppr(self)
            ))),
            Value::Model(_) => Err(EvalError::new(format!(
                "Attempted to check if the value:\n{}\nis an element of the model value {}",
                ppr(elem),
                ppr(self)
            ))),
            Value::Tuple(_) => Err(EvalError::new(
                "Attempted to check set membership in a tuple value.",
            )),
            Value::Record(_) => Err(EvalError::new(format!(
                "Attempted to check if element:\n{}\nis in the record:\n{}",
                ppr(elem),
                ppr(self)
            ))),
            Value::Fcn(_) | Value::FcnLambda(_) => Err(EvalError::new(format!(
                "Attempted to check if the value:\n{}\nis an element of the function {}",
                ppr(elem),
                ppr(self)
            ))),
            Value::Op(_) => Err(EvalError::new(format!(
                "Attempted to check if the value:\n{}\nis an element of operator {}",
                ppr(elem),
                ppr(self)
            ))),
        }
    }

    /// True iff Java's value class implements `Enumerable` (i.e. TLC can
    /// enumerate it, possibly lazily). `Nat`, `Int`, `STRING`, `Seq(S)` are
    /// `UserValue`s and not enumerable.
    pub fn is_enumerable(&self) -> bool {
        match self {
            Value::Set(_) | Value::Interval(..) => true,
            Value::Lazy(l) => !matches!(
                &**l,
                LazySet::Nat
                    | LazySet::Int
                    | LazySet::Real
                    | LazySet::StringSet
                    | LazySet::Any
                    | LazySet::Seq(_)
            ),
            _ => false,
        }
    }

    /// [`Value::to_set_vec`] for reading: an enumerated set's elements are
    /// borrowed, not shared. Cloning the `VArc` would update its count, a
    /// write to a cache line that (for state values) usually belongs to the
    /// core of the worker that built the state.
    pub fn set_elems(&self) -> VResult<SetElems<'_>> {
        match self {
            Value::Set(v) => Ok(SetElems::Ref(v)),
            // At most one element: already normalized (`{}`, `{x}` literals).
            Value::Lazy(l) => match &**l {
                LazySet::Unnorm(v) if v.len() <= 1 => Ok(SetElems::Ref(v)),
                _ => Ok(SetElems::Shared(self.to_set_vec()?)),
            },
            _ => Ok(SetElems::Shared(self.to_set_vec()?)),
        }
    }

    /// [`Value::elements`] for reading (see [`Value::set_elems`]).
    pub fn elements_ref(&self) -> VResult<SetElems<'_>> {
        match self {
            Value::Lazy(l) => match &**l {
                // Never converted (see `convert_and_cache`); `elements_lazy`
                // normalizes, which leaves at most one element as it is.
                LazySet::Unnorm(v) if v.len() <= 1 => Ok(SetElems::Ref(v)),
                _ => match lazy_cache_get(l, true) {
                    Some(v) => Ok(SetElems::Shared(v)),
                    None => Ok(SetElems::Owned(elements_lazy(l, self)?)),
                },
            },
            _ => self.set_elems(),
        }
    }

    /// Elements in the order of Java's `Enumerable#elements()` (the *unnormalized*
    /// enumeration order; may contain duplicates, e.g. for `S \cup T`). TLC uses
    /// this order for `x \in S` / `x' \in S` in the initial predicate and the
    /// next-state relation and for `{x \in S : P}`, whereas bounded quantifiers
    /// and CHOOSE use the normalized order of [`Value::to_set_vec`].
    pub fn elements(&self) -> VResult<Vec<Value>> {
        match self {
            // A set TLC has converted (`convertAndCache`, e.g. one kept in a
            // fingerprinted state) enumerates its normalized cache.
            Value::Lazy(l) => match lazy_cache_get(l, true) {
                Some(v) => Ok((*v).clone()),
                None => match elements_lazy(l, self) {
                    Ok(v) => Ok(v),
                    Err(e) => self.elements_failed(e),
                },
            },
            _ => Ok((*self.to_set_vec()?).clone()),
        }
    }

    /// `elements()` of a lazy set failed: like every Java method of these
    /// values, a `FingerprintException` when the set has a source.
    #[cold]
    #[inline(never)]
    fn elements_failed(&self, e: EvalError) -> VResult<Vec<Value>> {
        crate::eval::fpsrc::wrap(self, Err(e))
    }

    /// Name of the Java class representing this value (used in error messages
    /// that Java produces from a `ClassCastException`).
    pub fn java_class_name(&self) -> &'static str {
        match self {
            Value::Bool(_) => "tlc2.value.impl.BoolValue",
            Value::Int(_) => "tlc2.value.impl.IntValue",
            Value::Str(_) => "tlc2.value.impl.StringValue",
            Value::Model(_) => "tlc2.value.impl.ModelValue",
            Value::Set(_) => "tlc2.value.impl.SetEnumValue",
            Value::Interval(..) => "tlc2.value.impl.IntervalValue",
            Value::Tuple(_) => "tlc2.value.impl.TupleValue",
            Value::Record(r) if r.fcn => "tlc2.value.impl.FcnRcdValue",
            Value::Record(_) => "tlc2.value.impl.RecordValue",
            Value::Fcn(_) => "tlc2.value.impl.FcnRcdValue",
            Value::FcnLambda(_) => "tlc2.value.impl.FcnLambdaValue",
            Value::Op(_) => "tlc2.value.impl.OpLambdaValue",
            Value::Lazy(l) => match &**l {
                LazySet::Nat
                | LazySet::Int
                | LazySet::Real
                | LazySet::StringSet
                | LazySet::Any
                | LazySet::Seq(_) => "tlc2.value.impl.UserValue",
                LazySet::SetOfFcns(..) => "tlc2.value.impl.SetOfFcnsValue",
                LazySet::SetOfRcds(..) => "tlc2.value.impl.SetOfRcdsValue",
                LazySet::SetOfTuples(..) => "tlc2.value.impl.SetOfTuplesValue",
                LazySet::Subset(_) => "tlc2.value.impl.SubsetValue",
                LazySet::KSubset(..) => "tlc2.value.impl.KSubsetValue",
                LazySet::Union(_) => "tlc2.value.impl.UnionValue",
                LazySet::Cup(..) => "tlc2.value.impl.SetCupValue",
                LazySet::Cap(..) => "tlc2.value.impl.SetCapValue",
                LazySet::Diff(..) => "tlc2.value.impl.SetDiffValue",
                LazySet::Pred(..) => "tlc2.value.impl.SetPredValue",
                LazySet::Unnorm(_) => "tlc2.value.impl.SetEnumValue",
            },
        }
    }

    // ------------------------------------------------------- functions

    /// Domain of a function-like value as a set.
    pub fn domain(&self) -> VResult<Value> {
        match self {
            Value::Tuple(t) => Ok(Value::Interval(1, t.len() as i32)),
            Value::Record(r) => {
                let mut v: Vec<Value> = r.names.iter().map(|n| Value::Str(*n)).collect();
                normalize(&mut v)?;
                Ok(Value::set_sorted(v))
            }
            Value::Fcn(f) => Ok(match &f.domain {
                FcnDomain::Interval(lo, hi) => Value::Interval(*lo, *hi),
                // The domain is stored normalized, as a set's elements: share them.
                FcnDomain::Values(v) => Value::Set(v.clone()),
            }),
            // DOMAIN normalizes a lazy function with a finite domain (toFcnRcd).
            // DOMAIN of a lazy function normalizes its domain set (which errors
            // for incomparable elements such as {1, "a"}); the function itself is
            // not materialized.
            Value::FcnLambda(f) => match f.domain() {
                d @ Value::Lazy(l) if matches!(&**l, LazySet::Unnorm(_)) => Ok(Value::Set(d.to_set_vec()?)),
                d => Ok(d.clone()),
            },
            _ => Err(EvalError::new(format!(
                "Attempted to apply the operator DOMAIN to the following value,\nwhich is not a function:\n{}",
                ppr(self)
            ))),
        }
    }

    /// Function application `f[arg]`.
    pub fn apply(&self, arg: &Value) -> VResult<Value> {
        match self {
            Value::Tuple(t) => {
                if let Value::Int(i) = arg {
                    if *i >= 1 && (*i as usize) <= t.len() {
                        return Ok(t[*i as usize - 1].clone());
                    }
                    return Err(EvalError::new(format!(
                        "Attempted to access index {} of tuple\n{}\nwhich is out of bounds.",
                        i,
                        ppr(self)
                    )));
                }
                Err(EvalError::new(format!(
                    "Attempted to access tuple at a non integral index: {}",
                    ppr(arg)
                )))
            }
            Value::Record(r) => {
                if let Value::Str(s) = arg {
                    if let Some(i) = r.names.iter().position(|n| n == s) {
                        return Ok(r.values[i].clone());
                    }
                }
                if r.fcn {
                    // FcnRcdValue.apply.
                    fcn_record_select(r, arg)?;
                    return Err(fcn_not_in_domain(self, arg));
                }
                if let Value::Str(s) = arg {
                    return Err(EvalError::new(format!(
                        "Attempted to access nonexistent field '{}' of record\n{}",
                        s,
                        ppr(self)
                    )));
                }
                Err(EvalError::new(format!(
                    "Attempted to access record by a non-string argument: {}",
                    ppr(arg)
                )))
            }
            Value::Fcn(f) => {
                match &f.domain {
                    FcnDomain::Interval(lo, hi) => match arg {
                        Value::Int(i) => {
                            if i >= lo && i <= hi {
                                let off = (*i as i64 - *lo as i64) as usize;
                                if let Some(v) = f.values.get(off) {
                                    return Ok(v.clone());
                                }
                            }
                        }
                        _ => {
                            return Err(EvalError::new(format!(
                                "Attempted to apply function with integer domain to the non-integer argument {}",
                                ppr(arg)
                            )))
                        }
                    },
                    FcnDomain::Values(d) => {
                        if let Some(i) = find_in_sorted(d, arg)? {
                            return Ok(f.values[i].clone());
                        }
                    }
                }
                Err(EvalError::new(format!(
                    "Attempted to apply function:\n{}\nto argument {}, which is not in the domain of the function.",
                    ppr(self),
                    ppr(arg)
                )))
            }
            Value::FcnLambda(f) => f.apply(arg),
            _ => Err(EvalError::new(format!(
                "Attempted to apply a non-function value:\n{}\nto argument {}.",
                ppr(self),
                ppr(arg)
            ))),
        }
    }

    /// Convert a function-like value to explicit (domain, values) form.
    pub fn to_fcn_parts(&self) -> VResult<Option<(Vec<Value>, Vec<Value>)>> {
        Ok(match self {
            Value::Tuple(t) => Some((
                (1..=t.len() as i32).map(Value::Int).collect(),
                (**t).clone(),
            )),
            Value::Record(r) => Some((
                r.names.iter().map(|n| Value::Str(*n)).collect(),
                r.values.clone(),
            )),
            Value::Fcn(f) => Some(match &f.domain {
                FcnDomain::Interval(lo, _) => (
                    (0..f.values.len())
                        .map(|i| Value::Int((*lo as i64 + i as i64) as i32))
                        .collect(),
                    f.values.clone(),
                ),
                FcnDomain::Values(d) => ((**d).clone(), f.values.clone()),
            }),
            // A cached conversion (`fcnRcd`, normalized) is used as Java does.
            Value::FcnLambda(f) => Some(lambda_to_parts(&***f)?),
            _ => None,
        })
    }

    /// Normalize a function-like value to an explicit `Fcn`/`Tuple`/`Record`.
    pub fn to_explicit_fcn(&self) -> VResult<Value> {
        match self {
            Value::FcnLambda(fl) => lambda_to_explicit(&***fl),
            _ => Ok(self.clone()),
        }
    }

    /// Sequence view (tuple or function with domain 1..n).
    pub fn as_seq(&self) -> VResult<Option<VArc<Vec<Value>>>> {
        Ok(match self {
            Value::Tuple(t) => Some(t.clone()),
            Value::Fcn(f) => match &f.domain {
                FcnDomain::Interval(1, _) => Some(VArc::new(f.values.clone())),
                FcnDomain::Interval(lo, hi) if hi < lo => Some(VArc::new(vec![])),
                FcnDomain::Values(d) if is_one_to_n(d) => Some(VArc::new(f.values.clone())),
                _ => None,
            },
            Value::Record(r) if r.names.is_empty() => Some(VArc::new(vec![])),
            Value::FcnLambda(_) => self.to_explicit_fcn()?.as_seq()?,
            _ => None,
        })
    }

    // -------------------------------------------------- equality / order

    /// TLC `equals`. Like every Java `equals`, a failure is wrapped in a
    /// `FingerprintException` when this value has a source.
    #[inline]
    pub fn equals(&self, other: &Value) -> VResult<bool> {
        if let Some(b) = simple_eq(self, other) {
            return Ok(b);
        }
        match self.equals_inner(other) {
            Ok(b) => Ok(b),
            Err(e) => self.equals_failed(e),
        }
    }

    #[cold]
    #[inline(never)]
    fn equals_failed(&self, e: EvalError) -> VResult<bool> {
        crate::eval::fpsrc::wrap(self, Err(e))
    }

    fn equals_inner(&self, other: &Value) -> VResult<bool> {
        use Value::*;
        match (self, other) {
            (Bool(a), Bool(b)) => Ok(a == b),
            (Int(a), Int(b)) => Ok(a == b),
            (Str(a), Str(b)) => Ok(a == b),
            (Model(a), Model(b)) => {
                if a.typ == 0 || b.typ == 0 || a.typ == b.typ {
                    Ok(a.name == b.name)
                } else {
                    Err(EvalError::new(format!(
                        "Attempted to check equality of the differently-typed model values {} and {}",
                        a.name, b.name
                    )))
                }
            }
            (Model(m), x) | (x, Model(m)) => {
                if m.typ != 0 {
                    // ModelValue.equals vs. ModelValue.modelValueEquals
                    let the = if matches!(self, Model(_)) { "" } else { "the " };
                    let non = if matches!(self, Model(_)) { "" } else { "the " };
                    Err(EvalError::new(format!(
                        "Attempted to check equality of {}typed model value {} and {}non-model value\n{}",
                        the,
                        m.name,
                        non,
                        ppr(x)
                    )))
                } else {
                    Ok(false)
                }
            }
            (Interval(a, b), Interval(c, d)) => Ok((a == c && b == d) || (b < a && d < c)),
            (Tuple(a), Tuple(b)) => {
                if a.len() != b.len() {
                    return Ok(false);
                }
                for (x, y) in a.iter().zip(b.iter()) {
                    if !x.equals(y)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Record(a), Record(b)) => {
                if a.names.len() != b.names.len()
                    || !a
                        .iter_sorted()
                        .zip(b.iter_sorted())
                        .all(|((x, _), (y, _))| x == y)
                {
                    return Ok(false);
                }
                for ((_, x), (_, y)) in a.iter_sorted().zip(b.iter_sorted()) {
                    if !x.equals(y)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (a, b) if a.is_set() => set_equals(a, b),
            (a, b) if b.is_set() && !matches!(a, Op(_)) => {
                // `a` is not a set: Java dispatches on `a`'s class.
                Err(non_eq_err(a, b))
            }
            (Fcn(a), Fcn(b)) => {
                if a.values.len() != b.values.len() {
                    return Ok(false);
                }
                if a.values.is_empty() {
                    return Ok(true);
                }
                match (&a.domain, &b.domain) {
                    (FcnDomain::Interval(lo1, hi1), FcnDomain::Interval(lo2, hi2)) => {
                        if lo1 != lo2 || hi1 != hi2 {
                            return Ok(false);
                        }
                    }
                    (FcnDomain::Values(d1), FcnDomain::Values(d2)) => {
                        if !VArc::ptr_eq(d1, d2) {
                            for (x, y) in d1.iter().zip(d2.iter()) {
                                if !x.equals(y)? {
                                    return Ok(false);
                                }
                            }
                        }
                    }
                    (FcnDomain::Interval(lo, _), FcnDomain::Values(d))
                    | (FcnDomain::Values(d), FcnDomain::Interval(lo, _)) => {
                        for (i, k) in d.iter().enumerate() {
                            match k {
                                Value::Int(x) => {
                                    if *x as i64 != *lo as i64 + i as i64 {
                                        return Ok(false);
                                    }
                                }
                                _ => {
                                    return Err(EvalError::new(format!(
                                        "Attempted to compare an integer with non-integer:\n{}.",
                                        ppr(k)
                                    )));
                                }
                            }
                        }
                    }
                }
                for (x, y) in a.values.iter().zip(b.values.iter()) {
                    if !x.equals(y)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (a, b) if a.is_fcn_like() && b.is_fcn_like() => {
                if let Some(r) = fcn_dom_mismatch(a, b)? {
                    return Ok(r);
                }
                let (p1, p2) = (sorted_fcn_parts(a)?, sorted_fcn_parts(b)?);
                let ((d1, v1), (d2, v2)) = (p1.parts(), p2.parts());
                if d1.len() != d2.len() {
                    return Ok(false);
                }
                for (x, y) in d1.iter().zip(d2.iter()) {
                    if !x.equals(y)? {
                        return Ok(false);
                    }
                }
                for (x, y) in v1.iter().zip(v2.iter()) {
                    if !x.equals(y)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (a, b) => Err(non_eq_err(a, b)),
        }
    }

    /// TLC `compareTo`.
    pub fn cmp_tlc(&self, other: &Value) -> VResult<Ordering> {
        use Value::*;
        match (self, other) {
            (Bool(a), Bool(b)) => Ok(a.cmp(b)),
            (Int(a), Int(b)) => Ok(a.cmp(b)),
            (Str(a), Str(b)) => Ok(a.cmp(b)),
            (Model(a), Model(b)) => {
                if a.typ == 0 || b.typ == 0 || a.typ == b.typ {
                    Ok(a.name.cmp(&b.name))
                } else {
                    Err(EvalError::new(format!(
                        "Attempted to compare the differently-typed model values {} and {}",
                        a.name, b.name
                    )))
                }
            }
            (Model(m), x) => {
                if m.typ != 0 {
                    Err(EvalError::new(format!(
                        "Attempted to compare the typed model value {} and non-model value\n{}",
                        m.name,
                        ppr(x)
                    )))
                } else {
                    Ok(Ordering::Less)
                }
            }
            (x, Model(m)) => {
                if m.typ != 0 {
                    Err(EvalError::new(format!(
                        "Attempted to compare the typed model value {} and the non-model value\n{}",
                        m.name,
                        ppr(x)
                    )))
                } else {
                    Ok(Ordering::Greater)
                }
            }
            (Tuple(a), Tuple(b)) => {
                if a.len() != b.len() {
                    return Ok(a.len().cmp(&b.len()));
                }
                for (x, y) in a.iter().zip(b.iter()) {
                    let c = x.cmp_tlc(y)?;
                    if c != Ordering::Equal {
                        return Ok(c);
                    }
                }
                Ok(Ordering::Equal)
            }
            (Record(a), Record(b)) => {
                if a.names.len() != b.names.len() {
                    return Ok(a.names.len().cmp(&b.names.len()));
                }
                for ((x, _), (y, _)) in a.iter_sorted().zip(b.iter_sorted()) {
                    let c = x.cmp(y);
                    if c != Ordering::Equal {
                        return Ok(c);
                    }
                }
                for ((_, x), (_, y)) in a.iter_sorted().zip(b.iter_sorted()) {
                    let c = x.cmp_tlc(y)?;
                    if c != Ordering::Equal {
                        return Ok(c);
                    }
                }
                Ok(Ordering::Equal)
            }
            (a, b) if a.is_set() => set_compare(a, b),
            (Fcn(a), Fcn(b)) => {
                if a.values.len() != b.values.len() {
                    return Ok(a.values.len().cmp(&b.values.len()));
                }
                if a.values.is_empty() {
                    return Ok(Ordering::Equal);
                }
                match (&a.domain, &b.domain) {
                    (FcnDomain::Interval(lo1, _), FcnDomain::Interval(lo2, _)) => {
                        let c = lo1.cmp(lo2);
                        if c != Ordering::Equal {
                            return Ok(c);
                        }
                    }
                    (FcnDomain::Values(d1), FcnDomain::Values(d2)) => {
                        if !VArc::ptr_eq(d1, d2) {
                            for (x, y) in d1.iter().zip(d2.iter()) {
                                let c = x.cmp_tlc(y)?;
                                if c != Ordering::Equal {
                                    return Ok(c);
                                }
                            }
                        }
                    }
                    (FcnDomain::Interval(lo, _), FcnDomain::Values(d)) => {
                        for (i, y) in d.iter().enumerate() {
                            let c = Value::Int(lo + i as i32).cmp_tlc(y)?;
                            if c != Ordering::Equal {
                                return Ok(c);
                            }
                        }
                    }
                    (FcnDomain::Values(d), FcnDomain::Interval(lo, _)) => {
                        for (i, x) in d.iter().enumerate() {
                            let c = x.cmp_tlc(&Value::Int(lo + i as i32))?;
                            if c != Ordering::Equal {
                                return Ok(c);
                            }
                        }
                    }
                }
                for (x, y) in a.values.iter().zip(b.values.iter()) {
                    let c = x.cmp_tlc(y)?;
                    if c != Ordering::Equal {
                        return Ok(c);
                    }
                }
                Ok(Ordering::Equal)
            }
            (a, b) if a.is_fcn_like() && b.is_fcn_like() => {
                let (p1, p2) = (sorted_fcn_parts(a)?, sorted_fcn_parts(b)?);
                let ((d1, v1), (d2, v2)) = (p1.parts(), p2.parts());
                if v1.len() != v2.len() {
                    return Ok(v1.len().cmp(&v2.len()));
                }
                for (x, y) in d1.iter().zip(d2.iter()) {
                    let c = x.cmp_tlc(y)?;
                    if c != Ordering::Equal {
                        return Ok(c);
                    }
                }
                for (x, y) in v1.iter().zip(v2.iter()) {
                    let c = x.cmp_tlc(y)?;
                    if c != Ordering::Equal {
                        return Ok(c);
                    }
                }
                Ok(Ordering::Equal)
            }
            (a, b) => Err(non_cmp_err(a, b)),
        }
    }

    // ---------------------------------------------------- fingerprints

    pub fn fingerprint(&self, fp64: &Fp64, fp: u64) -> VResult<u64> {
        let mut n = 0;
        self.fp_acc(fp64, fp, &mut n)
    }

    /// [`Value::fingerprint`] and the number of bytes it absorbed.
    pub fn fingerprint_len(&self, fp64: &Fp64, fp: u64) -> VResult<(u64, u64)> {
        let mut n = 0;
        let fp = self.fp_acc(fp64, fp, &mut n)?;
        Ok((fp, n))
    }

    /// Entries of an explicit function or tuple, for fingerprinting it entry
    /// by entry: `Some(count)` if `self` and `old` have the same domain (the
    /// same allocation or interval), so that their fingerprints have the same
    /// header and differ only in the entries [`Value::fp_entry_same`] tells
    /// apart.
    pub fn fp_entries_like(&self, old: &Value) -> Option<usize> {
        match (self, old) {
            (Value::Fcn(f), Value::Fcn(g)) if f.values.len() == g.values.len() => {
                match (&f.domain, &g.domain) {
                    (FcnDomain::Interval(a, _), FcnDomain::Interval(b, _)) if a == b => {
                        Some(f.values.len())
                    }
                    (FcnDomain::Values(d), FcnDomain::Values(e)) if VArc::ptr_eq(d, e) => {
                        Some(f.values.len())
                    }
                    _ => None,
                }
            }
            (Value::Tuple(a), Value::Tuple(b)) if a.len() == b.len() => Some(a.len()),
            _ => None,
        }
    }

    /// Whether entry `i` (see [`Value::fp_entries_like`]) is the same object.
    #[inline]
    pub fn fp_entry_same(&self, old: &Value, i: usize) -> bool {
        match (self, old) {
            (Value::Fcn(f), Value::Fcn(g)) => f.values[i].same_object(&g.values[i]),
            (Value::Tuple(a), Value::Tuple(b)) => a[i].same_object(&b[i]),
            _ => false,
        }
    }

    /// The fingerprint header of an explicit function or tuple (what
    /// [`Value::fp_raw`] absorbs before the entries), and its byte count.
    pub fn fp_header(&self, fp64: &Fp64, fp: u64) -> (u64, u64) {
        let len = match self {
            Value::Fcn(f) => f.values.len(),
            Value::Tuple(t) => t.len(),
            _ => unreachable!("fp_header of a non-function"),
        };
        (
            fp64.extend_int(fp64.extend_byte(fp, FCNRCDVALUE), len as i32),
            5,
        )
    }

    /// Absorb entry `i` (its key and value) onto `fp`; adds its bytes to `n`.
    pub fn fp_entry(&self, i: usize, fp64: &Fp64, fp: u64, n: &mut u64) -> VResult<u64> {
        match self {
            Value::Fcn(f) => match &f.domain {
                FcnDomain::Interval(lo, _) => {
                    *n += 5;
                    let fp = fp64.extend_byte(fp, INTVALUE);
                    let fp = fp64.extend_int(fp, lo.wrapping_add(i as i32));
                    f.values[i].fp_acc(fp64, fp, n)
                }
                FcnDomain::Values(d) => {
                    let fp = d[i].fp_acc(fp64, fp, n)?;
                    f.values[i].fp_acc(fp64, fp, n)
                }
            },
            Value::Tuple(t) => {
                *n += 5;
                let fp = fp64.extend_byte(fp, INTVALUE);
                let fp = fp64.extend_int(fp, i as i32 + 1);
                t[i].fp_acc(fp64, fp, n)
            }
            _ => unreachable!("fp_entry of a non-function"),
        }
    }

    /// The same value object: an equal scalar or the same allocation (cheap;
    /// false for equal values built separately).
    #[inline]
    pub fn same_object(&self, o: &Value) -> bool {
        match (self, o) {
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) => a == b,
            (Value::Model(a), Value::Model(b)) => std::ptr::eq(a.0, b.0),
            (Value::Interval(a, b), Value::Interval(c, d)) => a == c && b == d,
            (Value::Set(a), Value::Set(b)) | (Value::Tuple(a), Value::Tuple(b)) => {
                VArc::ptr_eq(a, b)
            }
            (Value::Record(a), Value::Record(b)) => VArc::ptr_eq(a, b),
            (Value::Fcn(a), Value::Fcn(b)) => VArc::ptr_eq(a, b),
            (Value::Lazy(a), Value::Lazy(b)) => LazyVal::ptr_eq(a, b),
            _ => false,
        }
    }

    /// Fingerprint `self` onto `fp`, adding the number of bytes absorbed to
    /// `n`. Large explicit composites are served from a per-thread cache of
    /// `(F(0, v), len)` keyed by their `Arc` (see `Fp64::shift`).
    fn fp_acc(&self, fp64: &Fp64, fp: u64, n: &mut u64) -> VResult<u64> {
        if let Value::Lazy(l) = self {
            let poly = fp64.irred_poly;
            if let Some(&(p, c, len)) = l.0.fp.get() {
                if p == poly {
                    *n += len;
                    return Ok(c ^ fp64.shift_steps(fp, len));
                }
            }
            let mut len = 0;
            let c = self.fp_raw(fp64, 0, &mut len)?;
            let _ = l.0.fp.set((poly, c, len));
            *n += len;
            return Ok(c ^ fp64.shift_steps(fp, len));
        }
        let key = match self {
            // Low bits tag the kind: a Set and a Tuple may share one Arc<Vec>.
            // Immortal values (constants, initial-state values, e.g. the process ids that key
            // `pc`) never change: cached whatever their size.
            Value::Set(a) if a.len() >= FP_CACHE_MIN || VArc::is_immortal_value(a) => {
                Some(VArc::as_ptr(a) as *const u8 as usize | 1)
            }
            Value::Tuple(a) if a.len() >= FP_CACHE_MIN || VArc::is_immortal_value(a) => {
                Some(VArc::as_ptr(a) as *const u8 as usize | 2)
            }
            Value::Record(r) if r.values.len() >= FP_CACHE_MIN || VArc::is_immortal_value(r) => {
                Some(VArc::as_ptr(r) as *const u8 as usize | 3)
            }
            Value::Fcn(f) if f.values.len() >= FP_CACHE_MIN || VArc::is_immortal_value(f) => {
                Some(VArc::as_ptr(f) as *const u8 as usize | 4)
            }
            // Interned strings are static: a long one (a label) is shifted in, not rehashed.
            Value::Str(st) if st.as_str().len() >= FP_CACHE_MIN_STR => {
                Some(st.0 as *const _ as *const u8 as usize | 6)
            }
            _ => None,
        };
        let Some(key) = key else {
            return self.fp_raw(fp64, fp, n);
        };
        let poly = fp64.irred_poly;
        let slot = (key >> 4) % FP_CACHE_SIZE;
        let hit = FP_CACHE.with(|c| {
            let c = c.borrow();
            match &c[slot] {
                Some(e) if e.key == key && e.poly == poly => Some((
                    e.len,
                    e.c ^ match &e.table {
                        Some(t) => Fp64::apply_shift(t, fp),
                        None => fp64.shift_steps(fp, e.len),
                    },
                )),
                _ => None,
            }
        });
        if let Some((len, out)) = hit {
            *n += len;
            return Ok(out);
        }
        let mut len = 0;
        let c = self.fp_raw(fp64, 0, &mut len)?;
        let table = fp64.shift_table(len);
        let out = c ^ match &table {
            Some(t) => Fp64::apply_shift(t, fp),
            None => fp64.shift_steps(fp, len),
        };
        let old = FP_CACHE.with(|cache| {
            cache.borrow_mut()[slot].replace(FpCacheEntry {
                key,
                poly,
                keep: match self {
                    // A weak reference keeps the address reserved without
                    // keeping the set (and its cached enumeration) alive.
                    Value::Lazy(l) => FpKeep::Lazy(LazyVal::downgrade(l)),
                    _ => FpKeep::Value(self.clone()),
                },
                c,
                len,
                table,
            })
        });
        drop(old);
        *n += len;
        Ok(out)
    }

    fn fp_raw(&self, fp64: &Fp64, fp: u64, n: &mut u64) -> VResult<u64> {
        Ok(match self {
            Value::Bool(b) => {
                *n += 2;
                let fp = fp64.extend_byte(fp, BOOLVALUE);
                fp64.extend_char(fp, if *b { b't' as u16 } else { b'f' as u16 })
            }
            Value::Int(i) => {
                *n += 5;
                fp64.extend_int(fp64.extend_byte(fp, INTVALUE), *i)
            }
            Value::Str(s) => {
                let len = java_len(s.as_str());
                *n += 5 + len as u64;
                let fp = fp64.extend_byte(fp, STRINGVALUE);
                let fp = fp64.extend_int(fp, len);
                fp64.extend_str(fp, s.as_str())
            }
            Value::Model(m) => {
                *n += 5;
                fp64.extend_int(fp64.extend_byte(fp, MODELVALUE), m.name.tok() as i32)
            }
            Value::Interval(lo, hi) => {
                let sz = if hi >= lo { hi - lo + 1 } else { 0 };
                *n += 5 + 5 * sz as u64;
                let mut fp = fp64.extend_byte(fp, SETENUMVALUE);
                fp = fp64.extend_int(fp, sz);
                for i in 0..sz {
                    fp = fp64.extend_byte(fp, INTVALUE);
                    fp = fp64.extend_int(fp, lo + i);
                }
                fp
            }
            Value::Set(v) => {
                *n += 5;
                let mut fp = fp64.extend_byte(fp, SETENUMVALUE);
                fp = fp64.extend_int(fp, v.len() as i32);
                for e in v.iter() {
                    fp = e.fp_acc(fp64, fp, n)?;
                }
                fp
            }
            Value::Lazy(_) => {
                let v = self.convert_and_cache()?;
                *n += 5;
                let mut fp = fp64.extend_byte(fp, SETENUMVALUE);
                fp = fp64.extend_int(fp, v.len() as i32);
                for e in v.iter() {
                    fp = e.fp_acc(fp64, fp, n)?;
                }
                fp
            }
            Value::Tuple(t) => {
                *n += 5 + 5 * t.len() as u64;
                let mut fp = fp64.extend_byte(fp, FCNRCDVALUE);
                fp = fp64.extend_int(fp, t.len() as i32);
                for (i, e) in t.iter().enumerate() {
                    fp = fp64.extend_byte(fp, INTVALUE);
                    fp = fp64.extend_int(fp, i as i32 + 1);
                    fp = e.fp_acc(fp64, fp, n)?;
                }
                fp
            }
            Value::Record(r) => {
                *n += 5;
                let mut fp = fp64.extend_byte(fp, FCNRCDVALUE);
                fp = fp64.extend_int(fp, r.names.len() as i32);
                for (name, v) in r.iter_sorted() {
                    let len = java_len(name.as_str());
                    *n += 5 + len as u64;
                    fp = fp64.extend_byte(fp, STRINGVALUE);
                    fp = fp64.extend_int(fp, len);
                    fp = fp64.extend_str(fp, name.as_str());
                    fp = v.fp_acc(fp64, fp, n)?;
                }
                fp
            }
            Value::Fcn(f) => {
                *n += 5;
                let mut fp = fp64.extend_byte(fp, FCNRCDVALUE);
                fp = fp64.extend_int(fp, f.values.len() as i32);
                match &f.domain {
                    FcnDomain::Interval(lo, _) => {
                        *n += 5 * f.values.len() as u64;
                        for (i, v) in f.values.iter().enumerate() {
                            fp = fp64.extend_byte(fp, INTVALUE);
                            fp = fp64.extend_int(fp, lo.wrapping_add(i as i32));
                            fp = v.fp_acc(fp64, fp, n)?;
                        }
                    }
                    FcnDomain::Values(d) => {
                        for (k, v) in d.iter().zip(f.values.iter()) {
                            fp = k.fp_acc(fp64, fp, n)?;
                            fp = v.fp_acc(fp64, fp, n)?;
                        }
                    }
                }
                fp
            }
            Value::FcnLambda(_) => self.to_explicit_fcn()?.fp_acc(fp64, fp, n)?,
            Value::Op(o) => {
                return Err(EvalError::new(format!(
                    "Attempted to fingerprint the operator {}",
                    o.name()
                )))
            }
        })
    }

    // --------------------------------------------------------- printing

    pub fn write_tlc(&self, out: &mut String) {
        if TERSE_USED.load(std::sync::atomic::Ordering::Relaxed) && !expand() {
            if let Some(t) = terse_of(self) {
                out.push_str(&t);
                return;
            }
        }
        match self {
            Value::Bool(b) => out.push_str(if *b { "TRUE" } else { "FALSE" }),
            Value::Int(i) => {
                let _ = write!(out, "{}", i);
            }
            Value::Str(s) => {
                out.push('"');
                print_version(s.as_str(), out);
                out.push('"');
            }
            Value::Model(m) => out.push_str(m.name.as_str()),
            Value::Interval(lo, hi) => {
                if hi < lo {
                    out.push_str("{}");
                } else {
                    let _ = write!(out, "{}..{}", lo, hi);
                }
            }
            Value::Set(v) => write_seq(out, "{", "}", v),
            Value::Tuple(t) => write_seq(out, "<<", ">>", t),
            Value::Record(r) => {
                out.push('[');
                let normalized = PRINT_NORMALIZED.with(|c| c.get());
                for i in 0..r.names.len() {
                    let j = if normalized { r.at(i) } else { i };
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(r.names[j].as_str());
                    out.push_str(" |-> ");
                    r.values[j].write_tlc(out);
                }
                out.push(']');
            }
            Value::Fcn(f) => write_fcn(out, f),
            // FcnLambdaValue.toString: with TLCGlobals.expand = false (-terse)
            // it prints `[x \in S |-> <expression ...>]` (if it has params).
            Value::FcnLambda(f) if !expand() && f.keeps_lambda() && f.terse_string().is_some() => {
                out.push_str(&f.terse_string().unwrap_or_default())
            }
            // FcnLambdaValue.toString: the symbolic form if toFcnRcd fails.
            Value::FcnLambda(f) => match self.to_explicit_fcn() {
                Ok(v) => v.write_tlc(out),
                Err(_) => match f.terse_string() {
                    Some(t) => out.push_str(&t),
                    None => out.push_str("<function>"),
                },
            },
            Value::Lazy(l) => write_lazy(out, l, self),
            Value::Op(o) => out.push_str(&o.display()),
        }
    }
}

impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut s = String::new();
        self.write_tlc(&mut s);
        f.write_str(&s)
    }
}

/// `StringValue.PrintVersion`: escape quotes, backslashes and control chars.
fn print_version(s: &str, out: &mut String) {
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0c' => out.push_str("\\f"),
            c => out.push(c),
        }
    }
}

fn write_seq(out: &mut String, open: &str, close: &str, v: &[Value]) {
    out.push_str(open);
    for (i, e) in v.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        e.write_tlc(out);
    }
    out.push_str(close);
}

/// A normalized explicit domain that is `1..n` (`FcnRcdValue.isTuple`).
pub(crate) fn is_one_to_n(d: &[Value]) -> bool {
    d.iter()
        .enumerate()
        .all(|(i, x)| matches!(x, Value::Int(k) if *k as i64 == i as i64 + 1))
}

fn write_fcn(out: &mut String, f: &Fcn) {
    if f.values.is_empty() {
        out.push_str("<<>>");
        return;
    }
    match &f.domain {
        FcnDomain::Interval(1, _) => write_seq(out, "<<", ">>", &f.values),
        // FcnRcdValue.isTuple of an explicit domain 1..n.
        FcnDomain::Values(d) if is_one_to_n(d) => write_seq(out, "<<", ">>", &f.values),
        FcnDomain::Values(d)
            if d.iter()
                .all(|x| matches!(x, Value::Str(s) if is_rcd_name(s.as_str()))) =>
        {
            out.push('[');
            for (i, (k, v)) in d.iter().zip(f.values.iter()).enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                if let Value::Str(s) = k {
                    out.push_str(s.as_str());
                }
                out.push_str(" |-> ");
                v.write_tlc(out);
            }
            out.push(']');
        }
        dom => {
            out.push('(');
            let keys: Vec<Value> = match dom {
                // Only as many keys as there are values (guards malformed intervals).
                FcnDomain::Interval(lo, _) => (0..f.values.len() as i64)
                    .map(|i| Value::Int((*lo as i64 + i) as i32))
                    .collect(),
                FcnDomain::Values(d) => (**d).clone(),
            };
            for (i, (k, v)) in keys.iter().zip(f.values.iter()).enumerate() {
                if i > 0 {
                    out.push_str(" @@ ");
                }
                k.write_tlc(out);
                out.push_str(" :> ");
                v.write_tlc(out);
            }
            out.push(')');
        }
    }
}

/// `FcnRcdValue.isName`: functions whose domain consists of such strings are
/// printed in record syntax.
fn is_rcd_name(name: &str) -> bool {
    let mut has_letter = false;
    let mut len = 0;
    for ch in name.chars() {
        len += ch.len_utf16();
        if ch == '_' {
            continue;
        }
        if !ch.is_alphanumeric() {
            return false;
        }
        has_letter = has_letter || ch.is_alphabetic();
    }
    has_letter && (len < 4 || (!name.starts_with("WF_") && !name.starts_with("SF_")))
}

// ------------------------------------------------- printing switches

static EXPAND: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
static ENUM_BOUND: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(2000);

thread_local! {
    static EXPAND_OVERRIDE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    static ENUM_BOUND_OVERRIDE: std::cell::Cell<Option<i32>> = const { std::cell::Cell::new(None) };
}

/// The thread-local printing overrides ([`set_thread_expand`] and the
/// enumeration bound), carried over to TLC worker threads.
#[derive(Clone, Copy)]
pub struct ThreadPrinting {
    expand: Option<bool>,
    enum_bound: Option<i32>,
}

impl ThreadPrinting {
    pub fn current() -> ThreadPrinting {
        ThreadPrinting {
            expand: EXPAND_OVERRIDE.with(|c| c.get()),
            enum_bound: ENUM_BOUND_OVERRIDE.with(|c| c.get()),
        }
    }
    pub fn install(&self) {
        EXPAND_OVERRIDE.with(|c| c.set(self.expand));
        ENUM_BOUND_OVERRIDE.with(|c| c.set(self.enum_bound));
    }
}

/// A stored function that TLC keeps as a `FcnLambdaValue` (its domain is not
/// `Reducible`, or it is a recursive function) prints as
/// `[x \in S |-> <expression ...>]` with `-terse`; the port stores the
/// explicit function and remembers that form here, by allocation.
enum TerseKey {
    Tuple(crate::varc::VWeak<Vec<Value>>),
    Fcn(crate::varc::VWeak<Fcn>),
    Record(crate::varc::VWeak<Record>),
}

static TERSE_USED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
type TerseMap = std::collections::HashMap<usize, (TerseKey, String)>;
static TERSE: std::sync::Mutex<Option<TerseMap>> = std::sync::Mutex::new(None);

fn terse_key(v: &Value) -> Option<(usize, TerseKey)> {
    Some(match v {
        Value::Tuple(a) => (
            VArc::as_ptr(a) as usize,
            TerseKey::Tuple(VArc::downgrade(a)),
        ),
        Value::Fcn(f) => (VArc::as_ptr(f) as usize, TerseKey::Fcn(VArc::downgrade(f))),
        Value::Record(r) => (
            VArc::as_ptr(r) as usize,
            TerseKey::Record(VArc::downgrade(r)),
        ),
        _ => return None,
    })
}

fn terse_alive(k: &TerseKey, ptr: usize) -> bool {
    match k {
        TerseKey::Tuple(w) => w
            .upgrade()
            .is_some_and(|a| VArc::as_ptr(&a) as usize == ptr),
        TerseKey::Fcn(w) => w
            .upgrade()
            .is_some_and(|a| VArc::as_ptr(&a) as usize == ptr),
        TerseKey::Record(w) => w
            .upgrade()
            .is_some_and(|a| VArc::as_ptr(&a) as usize == ptr),
    }
}

/// Remember the `-terse` string of the (explicit) function `v`.
pub fn register_terse(v: &Value, s: String) {
    let Some((ptr, key)) = terse_key(v) else {
        return;
    };
    TERSE_USED.store(true, std::sync::atomic::Ordering::Relaxed);
    let mut g = TERSE.lock().unwrap();
    let m = g.get_or_insert_with(Default::default);
    if m.len() >= 4096 && m.len().is_power_of_two() {
        m.retain(|p, (k, _)| terse_alive(k, *p));
    }
    m.insert(ptr, (key, s));
}

/// Simulation does not fingerprint the states of a behavior, so a stored
/// `FcnLambdaValue` is never converted (`toFcnRcd`): an EXCEPT on it is
/// another `FcnLambdaValue` (whose `-terse` string ignores the EXCEPT).
static TERSE_EXCEPT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// See [`TERSE_EXCEPT`] (set by the simulator).
pub fn set_unfingerprinted_states(b: bool) {
    TERSE_EXCEPT.store(b, std::sync::atomic::Ordering::Relaxed);
}

/// Whether `[base EXCEPT ...]` needs to preserve `base` for [`terse_except`].
#[inline]
pub fn needs_terse_except() -> bool {
    use std::sync::atomic::Ordering::Relaxed;
    TERSE_USED.load(Relaxed) && TERSE_EXCEPT.load(Relaxed) && !expand()
}

/// `[base EXCEPT ...]` evaluated to `res`: see [`TERSE_EXCEPT`].
#[inline]
pub fn terse_except(base: &Value, res: &Value) {
    if needs_terse_except() {
        if let Some(t) = terse_of(base) {
            register_terse(res, t);
        }
    }
}

fn terse_of(v: &Value) -> Option<String> {
    let (ptr, _) = terse_key(v)?;
    let g = TERSE.lock().unwrap();
    let (k, s) = g.as_ref()?.get(&ptr)?;
    if terse_alive(k, ptr) {
        Some(s.clone())
    } else {
        None
    }
}

/// The default of `TLCGlobals.setBound` (`-maxSetSize`).
pub const SET_BOUND: i32 = 1_000_000;

static SET_BOUND_VALUE: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(SET_BOUND);

/// `TLCGlobals.setBound`.
pub fn set_bound() -> i32 {
    SET_BOUND_VALUE.load(std::sync::atomic::Ordering::Relaxed)
}

/// `TLCGlobals.setBound = bound` (TLC's `-maxSetSize`).
pub fn set_set_bound(bound: i32) {
    SET_BOUND_VALUE.store(bound, std::sync::atomic::Ordering::Relaxed);
}

/// `TLCGlobals.expand` (`false` with TLC's `-terse`): whether `toString` of
/// lazy values (SUBSET S, [S -> T], S \cup T, ...) enumerates them.
pub fn expand() -> bool {
    EXPAND_OVERRIDE
        .with(|c| c.get())
        .unwrap_or_else(|| EXPAND.load(std::sync::atomic::Ordering::Relaxed))
}

/// Set `TLCGlobals.expand` process-wide (TLC's `-terse` sets it to false).
pub fn set_expand(b: bool) {
    EXPAND.store(b, std::sync::atomic::Ordering::Relaxed);
}

/// Override `TLCGlobals.expand` for the current thread only (`None` restores
/// the process-wide setting). Used by tests that run in parallel threads.
pub fn set_thread_expand(b: Option<bool>) {
    EXPAND_OVERRIDE.with(|c| c.set(b));
}

/// `TLCGlobals.enumBound` (default 2000): sets of functions/records/tuples
/// with fewer elements are enumerated by `toString`.
pub fn enum_bound() -> i32 {
    ENUM_BOUND_OVERRIDE
        .with(|c| c.get())
        .unwrap_or_else(|| ENUM_BOUND.load(std::sync::atomic::Ordering::Relaxed))
}

/// Set `TLCGlobals.enumBound` process-wide.
pub fn set_enum_bound(n: i32) {
    ENUM_BOUND.store(n, std::sync::atomic::Ordering::Relaxed);
}

/// Override `TLCGlobals.enumBound` for the current thread only.
pub fn set_thread_enum_bound(n: Option<i32>) {
    ENUM_BOUND_OVERRIDE.with(|c| c.set(n));
}

/// Whether Java's `toString` of a lazy set expands it (`TLCGlobals.expand`,
/// `enumBound` = 2000, SUBSET only for |S| < 7).
fn expand_lazy(l: &LazySet) -> bool {
    if !expand() {
        return false;
    }
    let bound = enum_bound() as i64;
    let sz = |v: &Value| -> Option<i64> { v.set_size().ok().map(|n| n as i64) };
    match l {
        LazySet::SetOfFcns(d, r) => {
            let total = if d.is_empty_set().unwrap_or(false) {
                Some(1)
            } else {
                match (sz(d), sz(r)) {
                    (Some(ds), Some(rs)) => {
                        let mut t: i64 = 1;
                        for _ in 0..ds {
                            if t > 2147483647 {
                                break;
                            }
                            t = t.saturating_mul(rs);
                        }
                        Some(t)
                    }
                    _ => None,
                }
            };
            matches!(total, Some(t) if t < bound)
        }
        LazySet::SetOfRcds(_, ss) | LazySet::SetOfTuples(ss) => {
            let mut t: i64 = 1;
            for s in ss {
                match sz(s) {
                    Some(0) => {
                        t = 0;
                        break;
                    }
                    Some(n) => {
                        if t <= 2147483647 {
                            t = t.saturating_mul(n);
                        }
                    }
                    None => return false,
                }
            }
            t < bound
        }
        LazySet::Subset(s) => matches!(sz(s), Some(n) if n < 7),
        _ => true,
    }
}

fn write_lazy(out: &mut String, l: &LazySet, whole: &Value) {
    if let LazySet::KSubset(k, s) = l {
        // KSubsetValue.toString (swallowing errors).
        if !expand() {
            crate::ksubset::write_symbolic(out, *k, s);
            return;
        }
        match crate::ksubset::expand(*k, s) {
            Ok(Some(0)) => out.push_str("{}"),
            Ok(Some(_)) => match crate::ksubset::to_set_enum(*k, s) {
                Ok(v) => write_seq(out, "{", "}", &v),
                Err(_) => crate::ksubset::write_symbolic(out, *k, s),
            },
            _ => crate::ksubset::write_symbolic(out, *k, s),
        }
        return;
    }
    if !expand_lazy(l) {
        match l {
            LazySet::SetOfFcns(d, r) => {
                out.push('[');
                d.write_tlc(out);
                out.push_str(" -> ");
                r.write_tlc(out);
                out.push(']');
                return;
            }
            LazySet::Subset(s) => {
                out.push_str("SUBSET ");
                let paren = matches!(s, Value::Interval(..))
                    || matches!(s, Value::Lazy(x) if matches!(&**x, LazySet::Cup(..) | LazySet::Cap(..) | LazySet::Diff(..)));
                if paren {
                    out.push('(');
                }
                s.write_tlc(out);
                if paren {
                    out.push(')');
                }
                return;
            }
            LazySet::SetOfRcds(names, sets) => {
                out.push('[');
                for (i, (n, v)) in names.iter().zip(sets.iter()).enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(n.as_str());
                    out.push_str(": ");
                    v.write_tlc(out);
                }
                out.push(']');
                return;
            }
            LazySet::SetOfTuples(sets) => {
                if !sets.is_empty() {
                    out.push('(');
                }
                for (i, v) in sets.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" \\X ");
                    }
                    v.write_tlc(out);
                }
                if !sets.is_empty() {
                    out.push(')');
                }
                return;
            }
            _ => {}
        }
    }
    match l {
        LazySet::Nat => out.push_str("Nat"),
        LazySet::Int => out.push_str("Int"),
        LazySet::Real => out.push_str("Real"),
        LazySet::StringSet => out.push_str("STRING"),
        LazySet::Any => out.push_str("ANY"),
        LazySet::Seq(s) => {
            out.push_str("Seq(");
            s.write_tlc(out);
            out.push(')');
        }
        // TLCGlobals.expand = false (-terse): UnionValue, SetCupValue,
        // SetCapValue, SetDiffValue and SetPredValue print symbolically.
        LazySet::Union(_)
        | LazySet::Cup(..)
        | LazySet::Cap(..)
        | LazySet::Diff(..)
        | LazySet::Pred(..)
            if !expand() =>
        {
            write_lazy_symbolic(out, l)
        }
        _ => {
            thread_local! { static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) }; }
            let enumerated = if DEPTH.with(|d| d.get()) == 0 {
                DEPTH.with(|d| d.set(d.get() + 1));
                let r = whole.to_set_vec();
                DEPTH.with(|d| d.set(d.get() - 1));
                r.ok()
            } else {
                None
            };
            match enumerated {
                Some(v) => write_seq(out, "{", "}", &v),
                None => write_lazy_symbolic(out, l),
            }
        }
    }
}

/// `toStringForCupCapDiff`: operands that are `EnumerableValue`s (incl.
/// intervals) are parenthesized, other values (e.g. `Nat`) are not.
fn write_cup_operand(out: &mut String, v: &Value) {
    if v.is_enumerable() {
        out.push('(');
        v.write_tlc(out);
        out.push(')');
    } else {
        v.write_tlc(out);
    }
}

/// The non-expanded `toString` of lazy sets.
fn write_lazy_symbolic(out: &mut String, l: &LazySet) {
    match l {
        LazySet::SetOfFcns(d, r) => {
            out.push('[');
            d.write_tlc(out);
            out.push_str(" -> ");
            r.write_tlc(out);
            out.push(']');
        }
        LazySet::Subset(s) => {
            out.push_str("SUBSET ");
            s.write_tlc(out);
        }
        LazySet::KSubset(k, s) => crate::ksubset::write_symbolic(out, *k, s),
        LazySet::Union(s) => {
            out.push_str("UNION(");
            s.write_tlc(out);
            out.push(')');
        }
        LazySet::Cup(a, b) | LazySet::Cap(a, b) | LazySet::Diff(a, b) => {
            write_cup_operand(out, a);
            out.push_str(match l {
                LazySet::Cup(..) => " \\cup ",
                LazySet::Cap(..) => " \\cap ",
                _ => " \\ ",
            });
            write_cup_operand(out, b);
        }
        // SetPredValue.toString (with TLCGlobals.expand = false, or when the
        // set cannot be enumerated).
        LazySet::Pred(s, p) => match p.terse_string(s) {
            Some(t) => out.push_str(&t),
            None => {
                let _ = write!(out, "{{x \\in {} : <expression {}> }}", s, p.describe());
            }
        },
        LazySet::Unnorm(v) => write_seq(out, "{", "}", v),
        _ => out.push_str("<set>"),
    }
}

impl Value {
    /// Java's `toString()` normalizes (and, with `TLCGlobals.expand`,
    /// enumerates) lazy and unnormalized sets, so building an error message or
    /// printing such a value can itself fail. This returns that failure (if
    /// any) without producing the string.
    pub fn check_to_string(&self) -> VResult<()> {
        self.check_to_string_impl(false)
    }

    /// [`Value::check_to_string`] for `toString()` (`swallow = true`): the
    /// lazy sets whose `toString` catches failures of their enumeration
    /// (`SetOfFcnsValue`, `SetCupValue`, ...) print symbolically instead.
    pub fn check_to_string_swallow(&self) -> VResult<()> {
        self.check_to_string_impl(true)
    }

    fn check_to_string_impl(&self, swallow: bool) -> VResult<()> {
        match self {
            Value::Set(v) | Value::Tuple(v) => {
                for x in v.iter() {
                    x.check_to_string_impl(swallow)?;
                }
                Ok(())
            }
            Value::Record(r) => {
                for x in r.values.iter() {
                    x.check_to_string_impl(swallow)?;
                }
                Ok(())
            }
            Value::Fcn(f) => {
                if let FcnDomain::Values(d) = &f.domain {
                    for x in d.iter() {
                        x.check_to_string_impl(swallow)?;
                    }
                }
                for x in f.values.iter() {
                    x.check_to_string_impl(swallow)?;
                }
                Ok(())
            }
            // FcnLambdaValue.toString swallows every failure of toFcnRcd
            // (and of printing it) and then prints symbolically.
            Value::FcnLambda(f) if f.keeps_lambda() && f.terse_string().is_some() => Ok(()),
            Value::FcnLambda(_) => {
                if let Some((d, v)) = self.to_fcn_parts()? {
                    let _ = sort_fcn(d.clone(), v.clone())?;
                    for x in d.iter().chain(v.iter()) {
                        x.check_to_string_impl(swallow)?;
                    }
                }
                Ok(())
            }
            Value::Lazy(l) if !expand() => {
                // -terse: lazy sets print symbolically (their operands only).
                match &**l {
                    LazySet::SetOfFcns(a, b)
                    | LazySet::Cup(a, b)
                    | LazySet::Cap(a, b)
                    | LazySet::Diff(a, b) => {
                        a.check_to_string_impl(swallow)?;
                        b.check_to_string_impl(swallow)
                    }
                    LazySet::SetOfRcds(_, ss) | LazySet::SetOfTuples(ss) => {
                        for x in ss {
                            x.check_to_string_impl(swallow)?;
                        }
                        Ok(())
                    }
                    LazySet::Subset(s)
                    | LazySet::KSubset(_, s)
                    | LazySet::Union(s)
                    | LazySet::Seq(s)
                    | LazySet::Pred(s, _) => s.check_to_string_impl(swallow),
                    LazySet::Unnorm(_) => {
                        for x in self.to_set_vec()?.iter() {
                            x.check_to_string_impl(swallow)?;
                        }
                        Ok(())
                    }
                    LazySet::Nat
                    | LazySet::Int
                    | LazySet::Real
                    | LazySet::StringSet
                    | LazySet::Any => Ok(()),
                }
            }
            Value::Lazy(l) => {
                match &**l {
                    LazySet::Nat
                    | LazySet::Int
                    | LazySet::Real
                    | LazySet::StringSet
                    | LazySet::Any => return Ok(()),
                    LazySet::Seq(s) => return s.check_to_string_impl(swallow),
                    LazySet::Subset(s) => {
                        // SubsetValue.toString: a failing size() is swallowed
                        // (printed as `SUBSET S`).
                        if !matches!(s.set_size(), Ok(n) if n < 7) {
                            return s.check_to_string_impl(swallow);
                        }
                    }
                    LazySet::KSubset(k, s) => {
                        if crate::ksubset::expand(*k, s)?.is_none() {
                            return s.check_to_string_impl(swallow);
                        }
                    }
                    LazySet::SetOfFcns(d, r) => {
                        if !d.is_empty_set()? {
                            d.set_size()?;
                            r.set_size()?;
                        }
                        if !expand_lazy(l) {
                            d.check_to_string_impl(swallow)?;
                            return r.check_to_string_impl(swallow);
                        }
                    }
                    LazySet::SetOfRcds(_, ss) | LazySet::SetOfTuples(ss) => {
                        for x in ss {
                            if x.set_size()? == 0 {
                                break;
                            }
                        }
                        if !expand_lazy(l) {
                            for x in ss {
                                x.check_to_string_impl(swallow)?;
                            }
                            return Ok(());
                        }
                    }
                    _ => {}
                }
                let enumerated = self.to_set_vec().and_then(|v| {
                    for x in v.iter() {
                        x.check_to_string_impl(swallow)?;
                    }
                    Ok(())
                });
                match (enumerated, &**l) {
                    (Ok(()), _) => Ok(()),
                    (Err(e), _) if !swallow => Err(e),
                    // toString(swallow = true): a failing enumeration (e.g.
                    // ValueVec's set bound) is swallowed and the set printed
                    // symbolically (SetCupValue & co. also swallow failures
                    // of the enumeration's toString).
                    (Err(_), LazySet::Cup(a, b) | LazySet::Cap(a, b) | LazySet::Diff(a, b)) => {
                        a.check_to_string_impl(swallow)?;
                        b.check_to_string_impl(swallow)
                    }
                    (Err(_), LazySet::Pred(s, _)) => s.check_to_string_impl(swallow),
                    (Err(e), LazySet::SetOfFcns(a, b)) if !e.is_stateful() => {
                        a.check_to_string_impl(swallow)?;
                        b.check_to_string_impl(swallow)
                    }
                    (Err(e), LazySet::SetOfRcds(_, ss) | LazySet::SetOfTuples(ss))
                        if !e.is_stateful() =>
                    {
                        for x in ss {
                            x.check_to_string_impl(swallow)?;
                        }
                        Ok(())
                    }
                    (Err(e), _) => Err(e),
                }
            }
            _ => Ok(()),
        }
    }
}

// ------------------------------------------------- EXCEPT (ValueExcept)

/// Java `tlc2.value.impl.ValueExcept`: one `![a][b]... = v` clause applied by
/// [`Value::take_except`]. `idx` is the current position in `path`.
#[derive(Clone, Debug)]
pub struct ValueExcept {
    pub path: VArc<Vec<Value>>,
    pub value: Value,
    pub idx: usize,
}

impl ValueExcept {
    /// `new ValueExcept(lhs, rhs)`.
    pub fn new(path: Vec<Value>, value: Value) -> ValueExcept {
        ValueExcept {
            path: VArc::new(path),
            value,
            idx: 0,
        }
    }
    /// `new ValueExcept(ex, idx)`.
    pub fn at(&self, idx: usize) -> ValueExcept {
        ValueExcept {
            path: self.path.clone(),
            value: self.value.clone(),
            idx,
        }
    }
    /// `current()`: `path[idx]`.
    pub fn current(&self) -> &Value {
        &self.path[self.idx]
    }
    /// `isLast()`.
    pub fn is_last(&self) -> bool {
        self.idx == self.path.len() - 1
    }
}

/// A `FcnLambdaValue` with `excepts` (Java keeps the EXCEPT clauses of a lazy
/// function and applies them on `apply`/`select`/`toFcnRcd`).
#[derive(Debug)]
struct ExceptFcn {
    base: Arc<Box<dyn FcnFn>>,
    excepts: Vec<ValueExcept>,
}

impl FcnFn for ExceptFcn {
    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
    fn domain(&self) -> &Value {
        self.base.domain()
    }
    /// `FcnLambdaValue.apply`: the latest matching clause that ends here wins;
    /// longer matching clauses are applied (oldest first) to the body's value.
    fn apply(&self, arg: &Value) -> VResult<Value> {
        let mut pending: Vec<ValueExcept> = vec![];
        for ex in self.excepts.iter().rev() {
            if ex.current().equals(arg)? {
                if ex.is_last() {
                    return take_excepts_rev(ex.value.clone(), pending);
                }
                pending.push(ex.at(ex.idx + 1));
            }
        }
        take_excepts_rev(self.base.apply(arg)?, pending)
    }
    fn terse_string(&self) -> Option<String> {
        self.base.terse_string()
    }
    fn keeps_lambda(&self) -> bool {
        self.base.keeps_lambda()
    }
}

/// Applies `pending` (collected newest first) oldest first.
fn take_excepts_rev(mut v: Value, pending: Vec<ValueExcept>) -> VResult<Value> {
    for ex in pending.into_iter().rev() {
        v = v.take_except(ex)?;
    }
    Ok(v)
}

impl Value {
    /// Java `Value.takeExcept(ValueExcept)`: the value with the clause
    /// `ex` (from position `ex.idx` on) applied. Arguments outside a
    /// function's domain leave it unchanged (the same value).
    pub fn take_except(&self, mut ex: ValueExcept) -> VResult<Value> {
        if ex.idx >= ex.path.len() {
            return Ok(ex.value);
        }
        let fail = |what: &str| -> VResult<Value> {
            Err(EvalError::new(format!(
                "Attempted to apply EXCEPT construct to the {} {}.",
                what,
                ppr(self)
            )))
        };
        match self {
            Value::Bool(_) => fail("boolean"),
            Value::Int(_) => fail("integer"),
            Value::Str(_) => fail("string"),
            Value::Model(_) => fail("model value"),
            Value::Interval(..) => fail("interval value"),
            Value::Op(_) => fail("operator"),
            Value::Tuple(t) => {
                let arc = ex.current().clone();
                if let Value::Int(i) = arc {
                    let idx = i as i64 - 1;
                    if 0 <= idx && (idx as usize) < t.len() {
                        let idx = idx as usize;
                        let mut elems = (**t).clone();
                        ex.idx += 1;
                        elems[idx] = t[idx].take_except(ex)?;
                        return Ok(Value::Tuple(VArc::new(elems)));
                    }
                    // Java returns a TupleValue of nulls here; the evaluator
                    // never gets here (it checks the domain first).
                    return Ok(self.clone());
                }
                let _ =
                    crate::mp::print_warning(crate::ec::TLC_WRONG_TUPLE_FIELD_NAME, &[ppr(&arc)]);
                Ok(ex.value)
            }
            Value::Record(r) => {
                let arc = ex.current().clone();
                if let Value::Str(name) = arc {
                    if let Some(i) = r.names.iter().position(|n| *n == name) {
                        let mut values = r.values.clone();
                        ex.idx += 1;
                        values[i] = r.values[i].take_except(ex)?;
                        return Ok(Value::Record(VArc::new(Record {
                            names: r.names.clone(),
                            values,
                            order: r.order.clone(),
                            fcn: r.fcn,
                        })));
                    }
                    return Ok(self.clone());
                }
                let _ =
                    crate::mp::print_warning(crate::ec::TLC_WRONG_RECORD_FIELD_NAME, &[ppr(&arc)]);
                Ok(ex.value)
            }
            Value::Fcn(f) => {
                let arg = ex.current().clone();
                let idx = match &f.domain {
                    FcnDomain::Interval(lo, hi) => match arg {
                        Value::Int(i) if i >= *lo && i <= *hi => {
                            let offset = i as i64 - *lo as i64;
                            if offset >= f.values.len() as i64 {
                                return Ok(self.clone());
                            }
                            Some(offset as usize)
                        }
                        Value::Int(_) => None,
                        // Java: a non-int argument falls through to the
                        // (null) domain array search: no match.
                        _ => return Ok(self.clone()),
                    },
                    FcnDomain::Values(d) => match find_in_sorted(d, &arg)? {
                        Some(i) => Some(i),
                        None => return Ok(self.clone()),
                    },
                };
                let mut values = f.values.clone();
                if let Some(i) = idx {
                    ex.idx += 1;
                    values[i] = f.values[i].take_except(ex)?;
                }
                let domain = match &f.domain {
                    FcnDomain::Interval(a, b) => FcnDomain::Interval(*a, *b),
                    FcnDomain::Values(d) => FcnDomain::Values(d.clone()),
                };
                Ok(Value::Fcn(VArc::new(Fcn { domain, values })))
            }
            Value::FcnLambda(f) => {
                if let Some(u) = f.as_any().downcast_ref::<UnnormFcn>() {
                    // An unnormalized FcnRcdValue.
                    let arg = ex.current().clone();
                    for (i, k) in u.keys.iter().enumerate() {
                        if arg.equals(k)? {
                            let mut values = u.values.clone();
                            ex.idx += 1;
                            values[i] = u.values[i].take_except(ex)?;
                            return Ok(Value::fcn_lambda(UnnormFcn {
                                dom: u.dom.clone(),
                                keys: u.keys.clone(),
                                values,
                            }));
                        }
                    }
                    return Ok(self.clone());
                }
                // FcnLambdaValue.takeExcept: record the clause.
                let (base, mut excepts) = match f.as_any().downcast_ref::<ExceptFcn>() {
                    Some(e) => (e.base.clone(), e.excepts.clone()),
                    None => (f.clone(), vec![]),
                };
                excepts.push(ex);
                Ok(Value::fcn_lambda(ExceptFcn { base, excepts }))
            }
            Value::Lazy(l) => match &**l {
                LazySet::SetOfTuples(_) => Err(EvalError::new(format!(
                    "Attempted to apply EXCEPT construct to the set of tuples:\n{}",
                    ppr(self)
                ))),
                LazySet::SetOfRcds(..) => Err(EvalError::new(format!(
                    "Attempted to apply EXCEPT to the set of records:\n{}",
                    ppr(self)
                ))),
                LazySet::SetOfFcns(..) => Err(EvalError::new(format!(
                    "Attempted to apply EXCEPT to the set of functions:\n{}",
                    ppr(self)
                ))),
                LazySet::Union(_) => Err(EvalError::new(format!(
                    "Attempted to apply EXCEPT to the set:\n{}",
                    ppr(self)
                ))),
                _ => Err(EvalError::new(format!(
                    "Attempted to apply EXCEPT to the set {}.",
                    ppr(self)
                ))),
            },
            Value::Set(_) => Err(EvalError::new(format!(
                "Attempted to apply EXCEPT to the set {}.",
                ppr(self)
            ))),
        }
    }

    /// Java `Value.takeExcept(ValueExcept[])`: the clauses applied in order.
    pub fn take_excepts(&self, exs: &[ValueExcept]) -> VResult<Value> {
        let mut v = self.clone();
        for ex in exs {
            v = v.take_except(ex.clone())?;
        }
        Ok(v)
    }

    /// `FcnLambdaValue.toRcd()` / `FcnRcdValue.toRcd()`: the function as a
    /// record if its (finite) domain consists of strings only, else `None`
    /// (Java `null`).
    pub fn to_rcd(&self) -> VResult<Option<Value>> {
        match self {
            Value::Record(_) => Ok(Some(self.clone())),
            Value::Fcn(_) | Value::FcnLambda(_) => match self.to_explicit_fcn()? {
                Value::Fcn(f) => match &f.domain {
                    // FcnRcdValue with an interval domain (`domain == null`).
                    FcnDomain::Interval(..) => Ok(None),
                    FcnDomain::Values(d) => {
                        let mut names = Vec::with_capacity(d.len());
                        for x in d.iter() {
                            match x {
                                Value::Str(s) => names.push(*s),
                                _ => return Ok(None),
                            }
                        }
                        Ok(Some(Value::Record(VArc::new(Record::new(
                            names,
                            f.values.clone(),
                        )))))
                    }
                },
                r @ Value::Record(_) => Ok(Some(r)),
                _ => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// `IntervalValue.elementAt(idx)`.
    pub fn element_at(&self, idx: i32) -> VResult<Value> {
        match self {
            Value::Interval(lo, _) => {
                if 0 <= idx && (idx as usize) < self.set_size()? {
                    return Ok(Value::Int(lo + idx));
                }
                Err(EvalError::new(format!(
                    "Attempted to retrieve out-of-bounds element from the interval value {}.",
                    ppr(self)
                )))
            }
            _ => {
                let v = self.to_set_vec()?;
                v.get(idx.max(0) as usize)
                    .filter(|_| idx >= 0)
                    .cloned()
                    .ok_or_else(|| EvalError::new(format!("Index {} out of bounds", idx)))
            }
        }
    }

    /// `Enumerable.isSubsetEq(other)` (with IntervalValue's and SubsetValue's
    /// symbolic shortcuts).
    pub fn is_subset_eq(&self, other: &Value) -> VResult<Value> {
        Ok(Value::Bool(crate::modules::is_subset_eq(self, other)?))
    }
}

// ------------------------------------------------- normalization

impl Value {
    /// Java `isNormalized()`. Explicit Rust values are normalized on
    /// construction except for unnormalized enumerated sets
    /// (`LazySet::Unnorm`, Java `SetEnumValue` with `isNorm == false`),
    /// records whose fields are not in intern order and unnormalized explicit
    /// functions. Rust's enumeration caches of lazy sets are transparent, so a
    /// lazy set counts as normalized iff the operands Java consults are.
    pub fn is_normalized(&self) -> bool {
        match self {
            Value::Record(r) => r.is_normalized(),
            Value::FcnLambda(f) => f.as_any().downcast_ref::<UnnormFcn>().is_none(),
            Value::Lazy(l) => match &**l {
                LazySet::Unnorm(_) => false,
                LazySet::Union(s) | LazySet::Subset(s) | LazySet::KSubset(_, s) => {
                    s.is_normalized()
                }
                LazySet::Cup(a, b) | LazySet::Cap(a, b) | LazySet::SetOfFcns(a, b) => {
                    a.is_normalized() && b.is_normalized()
                }
                LazySet::Diff(a, _) => a.is_normalized(),
                LazySet::SetOfRcds(_, ss) | LazySet::SetOfTuples(ss) => {
                    ss.iter().all(|x| x.is_normalized())
                }
                _ => true,
            },
            _ => true,
        }
    }

    /// Whether the value behaves alike wherever it is shared: it contains no
    /// lazily represented set (except an unnormalized enumeration, which the
    /// port never converts in place), no lazy function and no operator. (A
    /// lazy set records its conversion, e.g. by a fingerprint, in the shared
    /// allocation and then enumerates in normalized order, like the Java
    /// object it stands for.)
    pub fn is_stateless(&self) -> bool {
        match self {
            Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::Interval(..) => true,
            Value::Set(v) | Value::Tuple(v) => v.iter().all(|x| x.is_stateless()),
            Value::Record(r) => r.values.iter().all(|x| x.is_stateless()),
            Value::Fcn(f) => {
                (match &f.domain {
                    FcnDomain::Interval(..) => true,
                    FcnDomain::Values(d) => d.iter().all(|x| x.is_stateless()),
                }) && f.values.iter().all(|x| x.is_stateless())
            }
            Value::Lazy(l) => match &**l {
                LazySet::Unnorm(v) => v.iter().all(|x| x.is_stateless()),
                _ => false,
            },
            Value::FcnLambda(_) | Value::Op(_) => false,
        }
    }

    /// A stateless value ([`Value::is_stateless`]) with its unnormalized
    /// enumerated sets normalized (records keep their field order). Java's
    /// `SetEnumValue` normalizes itself in place at its first enumeration,
    /// fingerprint, comparison or `toString`, so a normalized set behaves like
    /// a fresh unnormalized one after its first use.
    pub fn normalize_sets(&self) -> VResult<Value> {
        fn all(v: &[Value]) -> VResult<Vec<Value>> {
            v.iter().map(|x| x.normalize_sets()).collect()
        }
        Ok(match self {
            Value::Set(v) => Value::Set(VArc::new(all(v)?)),
            Value::Tuple(v) => Value::Tuple(VArc::new(all(v)?)),
            Value::Record(r) => Value::Record(VArc::new(Record {
                names: r.names.clone(),
                values: all(&r.values)?,
                order: r.order.clone(),
                fcn: r.fcn,
            })),
            Value::Lazy(l) => match &**l {
                LazySet::Unnorm(v) => Value::set_enum(all(v)?, false)
                    .to_set_vec()
                    .map(Value::Set)?,
                _ => self.clone(),
            },
            _ => self.clone(),
        })
    }

    /// `convertAndCache()` of a lazy set (done by its `fingerPrint`, `write`
    /// and `permute`): its normalized enumeration, which it keeps and from
    /// then on enumerates (`elements()`). Other values: [`Value::to_set_vec`].
    pub fn convert_and_cache(&self) -> VResult<VArc<Vec<Value>>> {
        let v = self.to_set_vec()?;
        if let Value::Lazy(l) = self {
            if !matches!(&**l, LazySet::Unnorm(_)) {
                lazy_cache_put(l, &v, true);
            }
        }
        Ok(v)
    }

    /// Whether a lazy set has been converted ([`Value::convert_and_cache`]).
    pub fn is_converted(&self) -> bool {
        match self {
            Value::Lazy(l) => lazy_cache_get(l, true).is_some(),
            _ => false,
        }
    }

    /// Java `deepNormalize()`: the value with every nested enumerated set,
    /// record and explicit function normalized (Rust values are immutable, so
    /// the normalized value is returned). Lazy sets are not enumerated; only
    /// their operands are normalized. Fails like Java's `normalize` when
    /// elements cannot be compared.
    /// Make this value and everything in it immortal (see [`crate::varc`]): it is never
    /// freed, and cloning or dropping it no longer updates reference counts, which workers
    /// would contend on. For values that live for the whole run: constant definitions,
    /// literals, the initial states. Stops at parts already immortal.
    pub fn make_immortal(&self) {
        fn all(v: &[Value]) {
            for x in v {
                x.make_immortal();
            }
        }
        match self {
            Value::Set(v) | Value::Tuple(v) => {
                if !VArc::is_immortal_value(v) {
                    VArc::make_immortal(v);
                    all(v);
                }
            }
            Value::Record(r) => {
                if !VArc::is_immortal_value(r) {
                    VArc::make_immortal(r);
                    VArc::make_immortal(&r.names);
                    if let Some(o) = &r.order {
                        VArc::make_immortal(o);
                    }
                    all(&r.values);
                }
            }
            Value::Fcn(f) => {
                if !VArc::is_immortal_value(f) {
                    VArc::make_immortal(f);
                    if let FcnDomain::Values(d) = &f.domain {
                        if !VArc::is_immortal_value(d) {
                            VArc::make_immortal(d);
                            all(d);
                        }
                    }
                    all(&f.values);
                }
            }
            Value::Lazy(l) => {
                if !LazyVal::is_immortal(l) {
                    LazyVal::make_immortal(l);
                    if let Some(elems) = l.0.elems.get() {
                        VArc::make_immortal(elems);
                    }
                    match &**l {
                        LazySet::SetOfFcns(a, b)
                        | LazySet::Cup(a, b)
                        | LazySet::Cap(a, b)
                        | LazySet::Diff(a, b) => {
                            a.make_immortal();
                            b.make_immortal();
                        }
                        LazySet::SetOfRcds(_, ss) | LazySet::SetOfTuples(ss) => all(ss),
                        LazySet::Subset(s)
                        | LazySet::KSubset(_, s)
                        | LazySet::Union(s)
                        | LazySet::Seq(s)
                        | LazySet::Pred(s, _) => s.make_immortal(),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    pub fn deep_normalize(&self) -> VResult<Value> {
        fn all(v: &[Value]) -> VResult<Vec<Value>> {
            v.iter().map(|x| x.deep_normalize()).collect()
        }
        /// The deep-normalized elements, or `None` if each is the element itself: like Java's
        /// in-place `deepNormalize`, an already normalized value is kept (the same `Arc`s), so
        /// constants and the states built from them share their elements (e.g. the process
        /// ids that `pc[self]` finds by identity, see `find_in_sorted`).
        fn changed(v: &[Value]) -> VResult<Option<Vec<Value>>> {
            for (i, x) in v.iter().enumerate() {
                let n = x.deep_normalize()?;
                if !same_value(x, &n) {
                    let mut out = Vec::with_capacity(v.len());
                    out.extend(v[..i].iter().cloned());
                    out.push(n);
                    for y in &v[i + 1..] {
                        out.push(y.deep_normalize()?);
                    }
                    return Ok(Some(out));
                }
            }
            Ok(None)
        }
        Ok(match self {
            Value::Set(v) => match changed(v)? {
                Some(w) => Value::Set(VArc::new(w)),
                None => self.clone(),
            },
            Value::Tuple(v) => match changed(v)? {
                Some(w) => Value::Tuple(VArc::new(w)),
                None => self.clone(),
            },
            Value::Record(r) => {
                let values = changed(&r.values)?;
                if values.is_none() && matches!(r.sorted(), std::borrow::Cow::Borrowed(_)) {
                    return Ok(self.clone());
                }
                let values = values.unwrap_or_else(|| r.values.clone());
                let rec = Record {
                    names: r.names.clone(),
                    values,
                    order: r.order.clone(),
                    fcn: r.fcn,
                };
                Value::Record(VArc::new(rec.sorted().into_owned()))
            }
            Value::Fcn(f) => {
                let domain = match &f.domain {
                    FcnDomain::Values(d) => changed(d)?.map(|w| FcnDomain::Values(VArc::new(w))),
                    FcnDomain::Interval(..) => None,
                };
                let values = changed(&f.values)?;
                if domain.is_none() && values.is_none() {
                    return Ok(self.clone());
                }
                Value::Fcn(VArc::new(Fcn {
                    domain: domain.unwrap_or_else(|| match &f.domain {
                        FcnDomain::Interval(a, b) => FcnDomain::Interval(*a, *b),
                        FcnDomain::Values(d) => FcnDomain::Values(d.clone()),
                    }),
                    values: values.unwrap_or_else(|| f.values.clone()),
                }))
            }
            Value::FcnLambda(f) => match f.as_any().downcast_ref::<UnnormFcn>() {
                Some(u) => {
                    let (d, v) = sort_fcn(all(&u.keys)?, all(&u.values)?)?;
                    make_fcn(d, v)?
                }
                None => self.clone(),
            },
            Value::Lazy(l) => {
                let n = |v: &Value| v.deep_normalize();
                let lz = match &**l {
                    LazySet::Unnorm(v) => {
                        let mut w = all(v)?;
                        normalize(&mut w)?;
                        return Ok(Value::Set(VArc::new(w)));
                    }
                    LazySet::Union(s) => LazySet::Union(n(s)?),
                    LazySet::Subset(s) => LazySet::Subset(n(s)?),
                    LazySet::KSubset(k, s) => LazySet::KSubset(*k, n(s)?),
                    LazySet::Cup(a, b) => LazySet::Cup(n(a)?, n(b)?),
                    LazySet::Cap(a, b) => LazySet::Cap(n(a)?, n(b)?),
                    LazySet::Diff(a, b) => LazySet::Diff(n(a)?, n(b)?),
                    LazySet::SetOfFcns(a, b) => LazySet::SetOfFcns(n(a)?, n(b)?),
                    LazySet::SetOfRcds(names, ss) => LazySet::SetOfRcds(names.clone(), all(ss)?),
                    LazySet::SetOfTuples(ss) => LazySet::SetOfTuples(all(ss)?),
                    LazySet::Pred(s, p) => LazySet::Pred(n(s)?, p.clone()),
                    _ => return Ok(self.clone()),
                };
                Value::lazy(lz)
            }
            _ => self.clone(),
        })
    }

    /// Java `IValue.initialize()`: `deepNormalize()` and then `fingerPrint(0L)`
    /// (which makes lazy sets enumerate and cache themselves).
    pub fn initialize(&self) -> VResult<Value> {
        let v = self.deep_normalize()?;
        v.fingerprint(&Fp64::new(0), 0)?;
        Ok(v)
    }

    /// Java `deepCopy()` (values are immutable, so this is a clone).
    pub fn deep_copy(&self) -> Value {
        self.clone()
    }

    /// `new FcnRcdValue(domain, values, false)`: an explicit function kept in
    /// construction order until it is normalized (lookups by `equals`).
    pub fn fcn_unnormalized(domain: Vec<Value>, values: Vec<Value>) -> Value {
        Value::fcn_lambda(UnnormFcn {
            dom: Value::lazy(LazySet::Unnorm(domain.clone())),
            keys: domain,
            values,
        })
    }
}

// ------------------------------------------------- equality helpers

fn model_member(m: &ModelValue, set: &Value) -> VResult<bool> {
    // ModelValue.modelValueMember
    if m.typ != 0 {
        return Err(EvalError::new(format!(
            "Attempted to check if the typed model value {} is an element of\n{}",
            m.name,
            ppr(set)
        )));
    }
    Ok(false)
}

fn user_name(l: &LazySet) -> Option<&'static str> {
    match l {
        LazySet::Nat => Some("Nat"),
        LazySet::Int => Some("Int"),
        LazySet::Real => Some("Real"),
        LazySet::StringSet => Some("STRING"),
        LazySet::Any => Some("ANY"),
        _ => None,
    }
}

/// `convertAndCache()` of the lazy sets whose `equals`/`compareTo` delegate
/// to their `SetEnumValue` (SetCupValue, SubsetValue, SetPredValue, ...):
/// the conversion happens (and can fail) regardless of `-terse`, and the
/// `SetEnumValue` then reports the error and prints itself.
#[cold]
fn converted_lazy(a: &Value) -> VResult<Option<Value>> {
    match a {
        Value::Lazy(l) if !is_user_set(l) => Ok(Some(Value::Set(a.to_set_vec()?))),
        _ => Ok(None),
    }
}

/// Error raised by `a.equals(b)` when `b` has an incompatible kind.
/// `a.equals` rethrows it as `FingerprintException.getNewHead(a, e)` when
/// `a` has a source (only in the `CallStackTool` replay).
#[cold]
fn non_eq_err(a: &Value, b: &Value) -> EvalError {
    fp_head(a, non_eq_err0(a, b))
}

/// `FingerprintException.getNewHead(v, e)` if `v` has a source.
#[cold]
fn fp_head(v: &Value, e: EvalError) -> EvalError {
    match crate::eval::fpsrc::wrap::<()>(v, Err(e)) {
        Err(e) => e,
        Ok(()) => unreachable!(),
    }
}

fn non_eq_err0(a: &Value, b: &Value) -> EvalError {
    use Value::*;
    // FcnLambdaValue.equals: `toFcnRcd()` first (which can fail, e.g. on a
    // domain that is not a set), then FcnRcdValue.equals.
    if let FcnLambda(_) = a {
        return match a.to_explicit_fcn() {
            Ok(f @ (Fcn(_) | Tuple(_) | Record(_))) => non_eq_err0(&f, b),
            Ok(_) => non_eq_err_plain(a, b),
            Err(e) => e,
        };
    }
    non_eq_err_plain(a, b)
}

fn non_eq_err_plain(a: &Value, b: &Value) -> EvalError {
    use Value::*;
    // `a.equals(b)` converts (enumerates) a lazy `a` first; `b` is only
    // printed (toString(), which swallows failed enumerations).
    let conv;
    let a = match converted_lazy(a) {
        Ok(Some(v)) => {
            conv = v;
            &conv
        }
        Ok(None) => a,
        Err(e) => return e,
    };
    if let Err(e) = a
        .check_to_string()
        .and_then(|_| b.check_to_string_swallow())
    {
        return e;
    }
    let msg = match a {
        Bool(_) => format!(
            "Attempted to compare equality of boolean {} with non-boolean:\n{}",
            ppr(a),
            ppr(b)
        ),
        Int(_) => format!(
            "Attempted to check equality of integer {} with non-integer:\n{}",
            ppr(a),
            ppr(b)
        ),
        Str(_) => format!(
            "Attempted to check equality of string {} with non-string:\n{}",
            ppr(a),
            ppr(b)
        ),
        Record(r) if r.fcn => format!(
            "Attempted to check equality of the function {} with the value:\n{}",
            ppr(a),
            ppr(b)
        ),
        Record(_) => format!(
            "Attempted to check equality of record:\n{}\nwith non-record\n{}",
            ppr(a),
            ppr(b)
        ),
        Tuple(_) | Fcn(_) | FcnLambda(_) => {
            format!(
                "Attempted to check equality of the function {} with the value:\n{}",
                ppr(a),
                ppr(b)
            )
        }
        Op(_) => format!(
            "Attempted to check equality of operator {} with value:\n{}",
            ppr(a),
            ppr(b)
        ),
        Lazy(l) if is_user_set(l) => return user_cmp_err(a, l, b),
        _ => format!(
            "Attempted to check equality of the set {} with the value:\n{}",
            set_ppr(a),
            ppr(b)
        ),
    };
    EvalError::new(msg)
}

/// Error raised by `a.compareTo(b)` when `b` has an incompatible kind
/// (a FingerprintException when `a` has a source, see [`non_eq_err`]).
#[cold]
fn non_cmp_err(a: &Value, b: &Value) -> EvalError {
    fp_head(a, non_cmp_err0(a, b))
}

fn non_cmp_err0(a: &Value, b: &Value) -> EvalError {
    use Value::*;
    // `a.equals(b)` converts (enumerates) a lazy `a` first; `b` is only
    // printed (toString(), which swallows failed enumerations).
    let conv;
    let a = match converted_lazy(a) {
        Ok(Some(v)) => {
            conv = v;
            &conv
        }
        Ok(None) => a,
        Err(e) => return e,
    };
    if let Err(e) = a
        .check_to_string()
        .and_then(|_| b.check_to_string_swallow())
    {
        return e;
    }
    let msg = match a {
        Bool(_) => format!(
            "Attempted to compare boolean {} with non-boolean:\n{}",
            ppr(a),
            ppr(b)
        ),
        Int(_) => format!(
            "Attempted to compare integer {} with non-integer:\n{}",
            ppr(a),
            ppr(b)
        ),
        Str(_) => format!(
            "Attempted to compare string {} with non-string:\n{}",
            ppr(a),
            ppr(b)
        ),
        Record(_) => format!(
            "Attempted to compare record:\n{}\nwith non-record\n{}",
            ppr(a),
            ppr(b)
        ),
        Tuple(_) | Fcn(_) | FcnLambda(_) => {
            format!(
                "Attempted to compare the function {} with the value:\n{}",
                ppr(a),
                ppr(b)
            )
        }
        Op(_) => format!(
            "Attempted to compare operator {} with value:\n{}",
            ppr(a),
            ppr(b)
        ),
        Lazy(l) if is_user_set(l) => return user_cmp_err(a, l, b),
        _ => format!(
            "Attempted to compare the set {} with the value:\n{}",
            set_ppr(a),
            ppr(b)
        ),
    };
    EvalError::new(msg)
}

/// The set `a` of a failed `equals`/`compareTo`: `IntervalValue` converts
/// itself (`toSetEnum()`) and the `SetEnumValue` reports the error.
#[cold]
fn set_ppr(a: &Value) -> String {
    match a {
        Value::Interval(lo, hi) => ppr(&Value::Set(VArc::new(
            (*lo..=*hi).map(Value::Int).collect(),
        ))),
        _ => ppr(a),
    }
}

fn has_interval_domain(v: &Value) -> bool {
    match v {
        Value::Tuple(_) => true,
        Value::Fcn(f) => matches!(f.domain, FcnDomain::Interval(..)),
        Value::FcnLambda(f) => matches!(f.domain(), Value::Interval(..)),
        _ => false,
    }
}

/// The parts of `FcnRcdValue.equals` / `RecordValue.equals` that decide (or
/// fail) on the representation of the domains before comparing elements.
fn fcn_dom_mismatch(a: &Value, b: &Value) -> VResult<Option<bool>> {
    if let Value::Record(_) = a {
        // RecordValue.equals: obj.toRcd() must succeed.
        let (d, _) = b.to_fcn_parts()?.unwrap();
        if !d.iter().all(|k| matches!(k, Value::Str(_))) {
            return Err(non_eq_err(a, b));
        }
        return Ok(None);
    }
    let (ai, bi) = (has_interval_domain(a), has_interval_domain(b));
    if ai == bi {
        return Ok(None);
    }
    let (iv, other) = if ai { (a, b) } else { (b, a) };
    let lo = match iv {
        Value::Fcn(f) => match f.domain {
            FcnDomain::Interval(lo, _) => lo,
            _ => 1,
        },
        Value::FcnLambda(f) => match f.domain() {
            Value::Interval(lo, _) => *lo,
            _ => 1,
        },
        _ => 1,
    };
    let (d1, _) = iv.to_fcn_parts()?.unwrap();
    let (d2, v2) = other.to_fcn_parts()?.unwrap();
    if d1.len() != d2.len() {
        return Ok(Some(false));
    }
    let (d2, _) = sort_fcn(d2, v2)?;
    for (i, k) in d2.iter().enumerate() {
        match k {
            Value::Int(x) => {
                if *x as i64 != lo as i64 + i as i64 {
                    return Ok(Some(false));
                }
            }
            _ => {
                return Err(EvalError::new(format!(
                    "Attempted to compare an integer with non-integer:\n{}.",
                    ppr(k)
                )))
            }
        }
    }
    Ok(None)
}

fn is_user_set(l: &LazySet) -> bool {
    matches!(
        l,
        LazySet::Nat
            | LazySet::Int
            | LazySet::Real
            | LazySet::StringSet
            | LazySet::Any
            | LazySet::Seq(_)
    )
}

/// `UserValue.compareTo` failure: against another `UserValue` the module's
/// `compareTo` raises `TLC_MODULE_COMPARE_VALUE`, otherwise `UserValue` itself fails.
fn user_cmp_err(a: &Value, l: &LazySet, b: &Value) -> EvalError {
    if matches!(b, Value::Lazy(m) if is_user_set(m)) {
        return match l {
            LazySet::Seq(_) => {
                EvalError::code(crate::ec::TLC_MODULE_COMPARE_VALUE, vec![ppr(a), ppr(b)])
            }
            _ => EvalError::code(
                crate::ec::TLC_MODULE_COMPARE_VALUE,
                vec![user_name(l).unwrap_or("").into(), ppr(b)],
            ),
        };
    }
    EvalError::new(format!(
        "Attempted to compare overridden value {} with non-overridden value:\n{}",
        ppr(a),
        ppr(b)
    ))
}

/// True for sets Java can convert with `toSetEnum` (finite, enumerable).
fn to_set_enum_ok(v: &Value) -> VResult<bool> {
    Ok(v.is_enumerable())
}

/// `a.equals(b)` where `a` is a set (SetEnumValue, IntervalValue, lazy sets,
/// or one of the `UserValue` sets Nat/Int/STRING/Seq(S)).
fn set_equals(a: &Value, b: &Value) -> VResult<bool> {
    use Value::*;
    if let Model(m) = b {
        if m.typ != 0 {
            return Err(EvalError::new(format!(
                "Attempted to check equality of the typed model value {} and the non-model value\n{}",
                m.name,
                ppr(a)
            )));
        }
        return Ok(false);
    }
    if let Lazy(l) = a {
        // UserValue: userObj.compareTo(b) == 0
        if let Some(name) = user_name(l) {
            if let Lazy(m) = b {
                if let Some(n2) = user_name(m) {
                    return Ok(name == n2);
                }
            }
            return Err(non_eq_err(a, b));
        }
        if let LazySet::Seq(r1) = &**l {
            if let Lazy(m) = b {
                if let LazySet::Seq(r2) = &**m {
                    return Ok(r1.cmp_tlc(r2)? == Ordering::Equal);
                }
            }
            return Err(non_eq_err(a, b));
        }
        // KSubsetValue.equals; SubsetValue.equals(KSubsetValue) delegates to it.
        if let LazySet::KSubset(k, s) = &**l {
            if let Some(r) = crate::ksubset::equals(*k, s, b)? {
                return Ok(r);
            }
        } else if let (LazySet::Subset(_), Lazy(m)) = (&**l, b) {
            if let LazySet::KSubset(k, s) = &**m {
                if let Some(r) = crate::ksubset::equals(*k, s, a)? {
                    return Ok(r);
                }
            }
        }
        if let Lazy(m) = b {
            match (&**l, &**m) {
                // SetOfFcnsValue.equals(SetOfFcnsValue)
                (LazySet::SetOfFcns(d1, r1), LazySet::SetOfFcns(d2, r2)) => {
                    let u1 = d1.is_empty_set()?;
                    let u2 = d2.is_empty_set()?;
                    if u1 || u2 {
                        return Ok(u1 == u2);
                    }
                    let e1 = r1.is_empty_set()?;
                    let e2 = r2.is_empty_set()?;
                    if e1 || e2 {
                        return Ok(e1 == e2);
                    }
                    return Ok(d1.equals(d2)? && r1.equals(r2)?);
                }
                // SetOfRcdsValue.equals(SetOfRcdsValue)
                (LazySet::SetOfRcds(n1, v1), LazySet::SetOfRcds(n2, v2)) => {
                    if a.is_empty_set()? {
                        return b.is_empty_set();
                    }
                    if b.is_empty_set()? {
                        return Ok(false);
                    }
                    if n1.len() != n2.len() {
                        return Ok(false);
                    }
                    let mut p1: Vec<(IStr, &Value)> = n1.iter().cloned().zip(v1.iter()).collect();
                    let mut p2: Vec<(IStr, &Value)> = n2.iter().cloned().zip(v2.iter()).collect();
                    p1.sort_by_key(|x| x.0);
                    p2.sort_by_key(|x| x.0);
                    for (x, y) in p1.iter().zip(p2.iter()) {
                        if x.0 != y.0 || !x.1.equals(y.1)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                // SetOfTuplesValue.equals(SetOfTuplesValue)
                (LazySet::SetOfTuples(s1), LazySet::SetOfTuples(s2)) => {
                    if a.is_empty_set()? {
                        return b.is_empty_set();
                    }
                    if b.is_empty_set()? {
                        return Ok(false);
                    }
                    if s1.len() != s2.len() {
                        return Ok(false);
                    }
                    for (x, y) in s1.iter().zip(s2.iter()) {
                        if !x.equals(y)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                // SubsetValue.equals(SubsetValue)
                (LazySet::Subset(s1), LazySet::Subset(s2)) => return s1.equals(s2),
                _ => {}
            }
        }
    }
    if let (Interval(a1, b1), Interval(a2, b2)) = (a, b) {
        return Ok((a1 == a2 && b1 == b2) || (b1 < a1 && b2 < a2));
    }
    if !b.is_set() || !to_set_enum_ok(b)? {
        return Err(non_eq_err(a, b));
    }
    let x = a.set_elems()?;
    let y = b.set_elems()?;
    if x.len() != y.len() {
        return Ok(false);
    }
    for (p, q) in x.iter().zip(y.iter()) {
        if !p.equals(q)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn set_compare(a: &Value, b: &Value) -> VResult<Ordering> {
    use Value::*;
    if let Model(m) = b {
        if m.typ != 0 {
            return Err(EvalError::new(format!(
                "Attempted to compare the typed model value {} and the non-model value\n{}",
                m.name,
                ppr(a)
            )));
        }
        return Ok(Ordering::Greater);
    }
    if let Lazy(l) = a {
        if let Some(name) = user_name(l) {
            if let Lazy(m) = b {
                if let Some(n2) = user_name(m) {
                    // Naturals < Integers
                    let rank = |n: &str| if n == "Nat" { 0 } else { 1 };
                    return Ok(if name == n2 {
                        Ordering::Equal
                    } else {
                        rank(name).cmp(&rank(n2))
                    });
                }
            }
            return Err(non_cmp_err(a, b));
        }
        if let LazySet::Seq(r1) = &**l {
            if let Lazy(m) = b {
                if let LazySet::Seq(r2) = &**m {
                    return r1.cmp_tlc(r2);
                }
            }
            return Err(non_cmp_err(a, b));
        }
        // KSubsetValue.compareTo; SubsetValue.compareTo(KSubsetValue) negates it.
        if let LazySet::KSubset(k, s) = &**l {
            if let Some(r) = crate::ksubset::compare(*k, s, b)? {
                return Ok(r);
            }
        } else if let (LazySet::Subset(_), Lazy(m)) = (&**l, b) {
            if let LazySet::KSubset(k, s) = &**m {
                if let Some(r) = crate::ksubset::compare(*k, s, a)? {
                    return Ok(r.reverse());
                }
            }
        }
        if let (LazySet::Subset(s1), Lazy(m)) = (&**l, b) {
            if let LazySet::Subset(s2) = &**m {
                return s1.cmp_tlc(s2);
            }
        }
    }
    if let (Interval(a1, b1), Interval(a2, b2)) = (a, b) {
        let s1 = if b1 < a1 {
            0
        } else {
            *b1 as i64 - *a1 as i64 + 1
        };
        let s2 = if b2 < a2 {
            0
        } else {
            *b2 as i64 - *a2 as i64 + 1
        };
        if s1 != s2 {
            return Ok(s1.cmp(&s2));
        }
        if s1 == 0 {
            return Ok(Ordering::Equal);
        }
        return Ok(a1.cmp(a2));
    }
    if !b.is_set() || !to_set_enum_ok(b)? {
        return Err(non_cmp_err(a, b));
    }
    let x = a.set_elems()?;
    let y = b.set_elems()?;
    if x.len() != y.len() {
        return Ok(x.len().cmp(&y.len()));
    }
    for (p, q) in x.iter().zip(y.iter()) {
        let c = p.cmp_tlc(q)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

/// `IntervalValue.size()`.
fn interval_size(lo: i32, hi: i32) -> VResult<usize> {
    if hi < lo {
        return Ok(0);
    }
    let sz = hi as i64 - lo as i64 + 1;
    if sz > i32::MAX as i64 {
        return Err(EvalError::new(format!(
            "Size of interval value exceeds the maximum representable size (32bits): {}..{}.",
            lo, hi
        )));
    }
    Ok(sz as usize)
}

fn size_overflow(v: &Value) -> EvalError {
    EvalError::new(format!(
        "Overflow when computing the number of elements in:\n{}",
        ppr(v)
    ))
}

fn pow_checked(base: usize, exp: usize, v: &Value) -> VResult<usize> {
    let mut r: usize = 1;
    for _ in 0..exp {
        r = r.checked_mul(base).ok_or_else(|| size_overflow(v))?;
        if r > i32::MAX as usize {
            return Err(size_overflow(v));
        }
    }
    Ok(r)
}

/// `ValueVec.sort(true)`: binary insertion sort comparing the new element
/// against the sorted prefix (`elem.compareTo(sorted[idx])`), dropping
/// duplicates. Ported exactly so that errors on incomparable elements carry
/// Java's message.
fn java_sort_nodup(v: Vec<Value>) -> VResult<Vec<Value>> {
    let mut out: Vec<Value> = Vec::with_capacity(v.len());
    let mut it = v.into_iter();
    if let Some(first) = it.next() {
        out.push(first);
    }
    for elem in it {
        let (mut cmp, mut idx, mut low, mut high) = (Ordering::Equal, 0usize, 0usize, out.len());
        while low < high {
            idx = low + ((high - low) >> 1);
            cmp = elem.cmp_tlc(&out[idx])?;
            if cmp == Ordering::Equal {
                break;
            }
            if cmp == Ordering::Less {
                high = idx;
            } else {
                low = idx + 1;
            }
        }
        if cmp != Ordering::Equal {
            let at = if cmp == Ordering::Less { idx } else { idx + 1 };
            out.insert(at, elem);
        }
    }
    Ok(out)
}

/// Sort and dedup a vector of values using TLC order (Java `normalize`).
pub fn normalize(v: &mut Vec<Value>) -> VResult<()> {
    if v.len() <= 1 {
        return Ok(());
    }
    // Fast path: already sorted.
    let mut sorted = true;
    for i in 1..v.len() {
        match v[i].cmp_tlc(&v[i - 1]) {
            Ok(Ordering::Greater) => {}
            _ => {
                sorted = false;
                break;
            }
        }
    }
    if sorted {
        return Ok(());
    }
    let mut err = false;
    let mut w = v.clone();
    w.sort_by(|a, b| match a.cmp_tlc(b) {
        Ok(o) => o,
        Err(_) => {
            err = true;
            Ordering::Equal
        }
    });
    if err {
        // Reproduce Java's exact comparison sequence (and error).
        *v = java_sort_nodup(std::mem::take(v))?;
        return Ok(());
    }
    let mut out: Vec<Value> = Vec::with_capacity(w.len());
    for x in w.into_iter() {
        if let Some(last) = out.last() {
            if last.cmp_tlc(&x)? == Ordering::Equal {
                continue;
            }
        }
        out.push(x);
    }
    *v = out;
    Ok(())
}

/// `a.equals(b)` for the values whose equality can neither fail nor depend on anything but
/// their contents: booleans, integers, strings and tuples of these (process ids such as
/// `<<"worker", 1>>`). `None`: some other pair; ask [`Value::equals`].
#[inline]
fn simple_eq(a: &Value, b: &Value) -> Option<bool> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Some(x == y),
        (Value::Str(x), Value::Str(y)) => Some(x == y),
        (Value::Bool(x), Value::Bool(y)) => Some(x == y),
        (Value::Model(x), Value::Model(y)) => {
            if std::ptr::eq(x.0, y.0) {
                Some(true)
            } else if x.typ == y.typ || x.typ == 0 || y.typ == 0 {
                Some(false)
            } else {
                None
            }
        }
        (Value::Tuple(x), Value::Tuple(y)) => {
            if x.len() != y.len() {
                return Some(false);
            }
            for (p, q) in x.iter().zip(y.iter()) {
                let eq = match (p, q) {
                    (Value::Int(x), Value::Int(y)) => x == y,
                    (Value::Str(x), Value::Str(y)) => x == y,
                    (Value::Bool(x), Value::Bool(y)) => x == y,
                    (Value::Model(x), Value::Model(y)) => {
                        if std::ptr::eq(x.0, y.0) {
                            true
                        } else if x.typ == y.typ || x.typ == 0 || y.typ == 0 {
                            false
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                };
                if !eq {
                    return Some(false);
                }
            }
            Some(true)
        }
        _ => None,
    }
}

/// Membership in a small normalized set without ordering comparisons, when it cannot fail:
/// a string among strings (equal iff the same interned string), a boolean among booleans,
/// an integer among integers, or a value identical to an
/// element or equal to it as booleans, integers, strings and tuples of these are (see
/// [`simple_eq`]). `None`: anything else (e.g. an element TLC cannot compare `elem` with,
/// which is an error); ask the binary search.
#[inline]
fn member_simple(v: &[Value], elem: &Value) -> Option<bool> {
    if v.len() > 64 {
        return None;
    }
    match elem {
        Value::Str(s) => {
            for x in v {
                match x {
                    Value::Str(t) if t == s => return Some(true),
                    Value::Str(_) => {}
                    _ => return None,
                }
            }
            Some(false)
        }
        Value::Bool(b) => {
            for x in v {
                match x {
                    Value::Bool(c) if c == b => return Some(true),
                    Value::Bool(_) => {}
                    _ => return None,
                }
            }
            Some(false)
        }
        Value::Int(i) => {
            for x in v {
                match x {
                    Value::Int(j) if j == i => return Some(true),
                    Value::Int(_) => {}
                    _ => return None,
                }
            }
            Some(false)
        }
        Value::Model(m) => {
            for x in v {
                match x {
                    Value::Model(y) if std::ptr::eq(y.0, m.0) => return Some(true),
                    Value::Model(y) if y.typ == m.typ || y.typ == 0 || m.typ == 0 => {}
                    _ => return None,
                }
            }
            Some(false)
        }
        Value::Tuple(_) => {
            if v.iter().any(|x| same_composite(x, elem)) {
                return Some(true);
            }
            for x in v {
                if simple_eq(x, elem)? {
                    return Some(true);
                }
            }
            Some(false)
        }
        _ => None,
    }
}

/// Whether `b` is `a` itself: the same composite (one `Arc`) or the same scalar.
fn same_value(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Model(x), Value::Model(y)) => std::ptr::eq(x.0, y.0),
        (Value::Interval(a, b), Value::Interval(c, d)) => a == c && b == d,
        (Value::Lazy(x), Value::Lazy(y)) => LazyVal::ptr_eq(x, y),
        (Value::FcnLambda(x), Value::FcnLambda(y)) => Arc::ptr_eq(x, y),
        (Value::Op(x), Value::Op(y)) => Arc::ptr_eq(x, y),
        _ => same_composite(a, b),
    }
}

/// Whether `a` and `b` are the same composite value (one `Arc`).
#[inline]
fn same_composite(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Tuple(x), Value::Tuple(y)) | (Value::Set(x), Value::Set(y)) => VArc::ptr_eq(x, y),
        (Value::Record(x), Value::Record(y)) => VArc::ptr_eq(x, y),
        (Value::Fcn(x), Value::Fcn(y)) => VArc::ptr_eq(x, y),
        _ => false,
    }
}

pub fn find_in_sorted(d: &[Value], arg: &Value) -> VResult<Option<usize>> {
    // The argument is often one of the domain's own elements (`pc[self]` with `self` drawn
    // from the set the domain was built from): found by identity, without reading its
    // contents. A normalized domain's elements are distinct and mutually comparable, so
    // the identical element is the one `equals` finds, and comparing with the others first
    // could not have failed.
    if d.len() < 32
        && matches!(
            arg,
            Value::Tuple(_) | Value::Set(_) | Value::Record(_) | Value::Fcn(_)
        )
    {
        if let Some(i) = d.iter().position(|x| same_composite(x, arg)) {
            return Ok(Some(i));
        }
    }
    // FcnRcdValue.selectBinarySearch: normalized domains with at least
    // LINEAR_SEARCH_THRESHOLD (32) elements use Arrays.binarySearch with
    // `domain[mid].compareTo(arg)`, smaller ones a linear `equals` scan.
    if d.len() >= 32 {
        let (mut lo, mut hi) = (0i64, d.len() as i64 - 1);
        while lo <= hi {
            let mid = ((lo + hi) as u64 >> 1) as i64;
            match d[mid as usize].cmp_tlc(arg)? {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid - 1,
                Ordering::Equal => {
                    return Ok(if d[mid as usize].equals(arg)? {
                        Some(mid as usize)
                    } else {
                        None
                    });
                }
            }
        }
        return Ok(None);
    }
    if let Value::Model(b) = arg {
        // Model values are unique per name (`ModelValue.mvTable`): equal iff
        // the same object. Compatible ones (same type, or one untyped) that
        // differ are just unequal; any other pair goes through `equals`
        // (TLC's error for differently typed model values, or another kind).
        for (i, x) in d.iter().enumerate() {
            if let Value::Model(a) = x {
                if std::ptr::eq(a.0, b.0) {
                    return Ok(Some(i));
                }
                if a.typ == b.typ || a.typ == 0 || b.typ == 0 {
                    continue;
                }
            }
            if x.equals(arg)? {
                return Ok(Some(i));
            }
        }
        return Ok(None);
    }
    for (i, x) in d.iter().enumerate() {
        // Same-kind keys compare directly; any other pair goes through
        // `equals` (which raises TLC's errors for incomparable values).
        let eq = match (x, arg) {
            (Value::Model(a), Value::Model(b)) if std::ptr::eq(a.0, b.0) => true,
            // Interned names are equal iff they are the same IStrData.
            (Value::Model(a), Value::Model(b)) if a.typ == b.typ || a.typ == 0 || b.typ == 0 => {
                std::ptr::eq(a.name.0, b.name.0)
            }
            _ => match simple_eq(x, arg) {
                Some(b) => b,
                None => x.equals(arg)?,
            },
        };
        if eq {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

fn sort_fcn(d: Vec<Value>, v: Vec<Value>) -> VResult<(Vec<Value>, Vec<Value>)> {
    let mut pairs: Vec<(Value, Value)> = d.into_iter().zip(v).collect();
    let mut err = None;
    pairs.sort_by(|a, b| match a.0.cmp_tlc(&b.0) {
        Ok(o) => o,
        Err(e) => {
            err.get_or_insert(e);
            Ordering::Equal
        }
    });
    if let Some(e) = err {
        return Err(e);
    }
    Ok(pairs.into_iter().unzip())
}

fn sort_fcn_parts(a: &Value) -> VResult<(Vec<Value>, Vec<Value>)> {
    let (d, v) = a.to_fcn_parts()?.unwrap();
    sort_fcn(d, v)
}

/// Construct a function value from domain/values, choosing TLC's canonical
/// representation (tuple for 1..n, record for string domains).
///
/// If the domain elements cannot be compared (Java keeps such an
/// `FcnRcdValue` unnormalized until it has to normalize it), the result is a
/// function that looks up its argument by a linear `equals` scan and fails
/// only when it is normalized (DOMAIN, equality, fingerprint, printing).
pub fn make_fcn(domain: Vec<Value>, values: Vec<Value>) -> VResult<Value> {
    let n = domain.len();
    if n == 0 {
        return Ok(empty_fcn());
    }
    if n == 1 {
        return Ok(Value::Fcn(VArc::new(Fcn {
            domain: FcnDomain::Values(VArc::new(domain)),
            values,
        })));
    }
    // Fast check: already sorted (zero extra allocations).
    let mut already_sorted = true;
    for i in 1..n {
        match domain[i - 1].cmp_tlc(&domain[i]) {
            Ok(Ordering::Greater) => {
                already_sorted = false;
                break;
            }
            Ok(_) => {}
            Err(_) => {
                return Ok(Value::fcn_lambda(UnnormFcn {
                    dom: Value::lazy(LazySet::Unnorm(domain.clone())),
                    keys: domain,
                    values,
                }));
            }
        }
    }
    if already_sorted {
        return Ok(Value::Fcn(VArc::new(Fcn {
            domain: FcnDomain::Values(VArc::new(domain)),
            values,
        })));
    }
    if n <= 16 {
        // Zero-allocation in-place insertion sort for small domains.
        let mut d = domain;
        let mut v = values;
        for i in 1..n {
            let mut j = i;
            while j > 0 {
                match d[j - 1].cmp_tlc(&d[j]) {
                    Ok(Ordering::Greater) => {
                        d.swap(j - 1, j);
                        v.swap(j - 1, j);
                        j -= 1;
                    }
                    Ok(_) => break,
                    Err(_) => {
                        return Ok(Value::fcn_lambda(UnnormFcn {
                            dom: Value::lazy(LazySet::Unnorm(d.clone())),
                            keys: d,
                            values: v,
                        }));
                    }
                }
            }
        }
        return Ok(Value::Fcn(VArc::new(Fcn {
            domain: FcnDomain::Values(VArc::new(d)),
            values: v,
        })));
    }
    let mut order: Vec<usize> = (0..n).collect();
    let mut ok = true;
    order.sort_by(|&a, &b| match domain[a].cmp_tlc(&domain[b]) {
        Ok(o) => o,
        Err(_) => {
            ok = false;
            Ordering::Equal
        }
    });
    if !ok {
        return Ok(Value::fcn_lambda(UnnormFcn {
            dom: Value::lazy(LazySet::Unnorm(domain.clone())),
            keys: domain,
            values,
        }));
    }
    let mut d_slots: Vec<Option<Value>> = domain.into_iter().map(Some).collect();
    let mut v_slots: Vec<Option<Value>> = values.into_iter().map(Some).collect();
    let mut d = Vec::with_capacity(n);
    let mut v = Vec::with_capacity(n);
    for idx in order {
        d.push(d_slots[idx].take().unwrap());
        v.push(v_slots[idx].take().unwrap());
    }
    Ok(Value::Fcn(VArc::new(Fcn {
        domain: FcnDomain::Values(VArc::new(d)),
        values: v,
    })))
}

/// A function whose domain is kept in construction order: printed as a
/// record in that order if all keys are identifier-like strings (Java prints
/// an unnormalized `FcnRcdValue` in its construction order), otherwise
/// normalized like [`make_fcn`].
pub fn make_fcn_ordered(domain: Vec<Value>, values: Vec<Value>) -> VResult<Value> {
    if !domain.is_empty()
        && domain
            .iter()
            .all(|k| matches!(k, Value::Str(s) if is_rcd_name(s.as_str())))
    {
        let fields = domain
            .into_iter()
            .zip(values)
            .map(|(k, v)| match k {
                Value::Str(s) => (s, v),
                _ => unreachable!(),
            })
            .collect();
        let v = Value::record(fields);
        return Ok(match v {
            Value::Record(mut r) => {
                VArc::make_mut(&mut r).fcn = true;
                Value::Record(r)
            }
            v => v,
        });
    }
    make_fcn(domain, values)
}

/// Unnormalizable explicit function (see [`make_fcn`]).
#[derive(Debug)]
struct UnnormFcn {
    dom: Value,
    keys: Vec<Value>,
    values: Vec<Value>,
}

impl FcnFn for UnnormFcn {
    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
    fn domain(&self) -> &Value {
        &self.dom
    }
    fn apply(&self, arg: &Value) -> VResult<Value> {
        for (k, v) in self.keys.iter().zip(self.values.iter()) {
            if k.equals(arg)? {
                return Ok(v.clone());
            }
        }
        Err(EvalError::new(format!(
            "Attempted to apply function:\n<function>\nto argument {}, which is not in the domain of the function.",
            ppr(arg)
        )))
    }
}

/// The (domain, values) of an unnormalized explicit function (Java
/// `FcnRcdValue` with `isNorm == false`), in construction order.
pub fn unnormalized_fcn_parts(v: &Value) -> Option<(Vec<Value>, Vec<Value>)> {
    match v {
        Value::FcnLambda(f) => f
            .as_any()
            .downcast_ref::<UnnormFcn>()
            .map(|u| (u.keys.clone(), u.values.clone())),
        _ => None,
    }
}

/// The empty function (a FcnRcdValue with an empty domain; prints as `<<>>`).
pub fn empty_fcn() -> Value {
    Value::Fcn(VArc::new(Fcn {
        domain: FcnDomain::Values(VArc::new(vec![])),
        values: vec![],
    }))
}

/// Function over an interval domain.
pub fn make_interval_fcn(lo: i32, values: Vec<Value>) -> Value {
    if values.is_empty() {
        return empty_fcn();
    }
    let hi = lo + values.len() as i32 - 1;
    Value::Fcn(VArc::new(Fcn {
        domain: FcnDomain::Interval(lo, hi),
        values,
    }))
}

/// Function over the domain `dom`, whose normalized elements are `domain`:
/// TLC's `FcnRcdValue` over an `IntervalValue` keeps the interval (`intv`),
/// else the domain array.
pub fn make_fcn_over(dom: &Value, domain: VArc<Vec<Value>>, values: Vec<Value>) -> Value {
    match dom {
        Value::Interval(lo, hi) if lo <= hi => make_interval_fcn(*lo, values),
        _ => make_fcn_sorted_domain(domain, values),
    }
}

/// Function over a normalized domain set (an explicit domain array, also
/// for consecutive integers: see [`make_fcn`]).
pub fn make_fcn_sorted_domain(domain: VArc<Vec<Value>>, values: Vec<Value>) -> Value {
    if domain.is_empty() {
        return empty_fcn();
    }
    Value::Fcn(VArc::new(Fcn {
        // Shares the set's (normalized) elements: `[p \in Procs |-> ...]` keeps Procs.
        domain: FcnDomain::Values(domain),
        values,
    }))
}

// ------------------------------------------------------------- lazy sets

fn non_enumerable_err(l: &LazySet) -> EvalError {
    let name = match l {
        LazySet::Nat => "Nat".to_string(),
        LazySet::Int => "Int".to_string(),
        LazySet::Real => "Real".to_string(),
        LazySet::StringSet => "STRING".to_string(),
        LazySet::Any => "ANY".to_string(),
        LazySet::Seq(s) => format!("Seq({})", s),
        _ => "<set>".to_string(),
    };
    EvalError::new(format!(
        "Attempted to enumerate {} which is a non-enumerable set.",
        name
    ))
}

/// Normalized enumeration (Java `toSetEnum().normalize()`).
fn enumerate_lazy(l: &LazySet, whole: &Value) -> VResult<Vec<Value>> {
    if let LazySet::Subset(_) = l {
        // SubsetValue#elementsNormalized already yields normalized order.
        return elements_lazy(l, whole);
    }
    if let LazySet::KSubset(k, s) = l {
        // SubsetValue#toSetEnum: KElementEnumerator yields normalized order.
        return crate::ksubset::to_set_enum(*k, s);
    }
    // toSetEnum collects elements() into a `new ValueVec()`; an unnormalized
    // SetEnumValue is its own enumeration.
    let lim = match l {
        LazySet::Unnorm(_) => usize::MAX,
        _ => vv_limit(VV_DEFAULT),
    };
    let mut v = elements_lazy_lim(l, whole, lim)?;
    normalize(&mut v)?;
    Ok(v)
}

/// [`Value::elements`] that fails with [`too_many_elements`] once more than
/// `lim` elements of a lazy set would be collected.
fn elements_lim(v: &Value, lim: usize) -> VResult<Vec<Value>> {
    match v {
        Value::Lazy(l) if lim != usize::MAX => match lazy_cache_get(l, true) {
            Some(c) => Ok((*c).clone()),
            None => elements_lazy_lim(l, v, lim),
        },
        _ => v.elements(),
    }
}

/// Odometer over `sets` (last component varies fastest), as the enumerators of
/// SetOfFcnsValue, SetOfRcdsValue and SetOfTuplesValue.
fn odometer(
    ss: &[Vec<Value>],
    lim: usize,
    mut mk: impl FnMut(Vec<Value>) -> Value,
) -> VResult<Vec<Value>> {
    let mut out = Vec::new();
    if ss.iter().any(|s| s.is_empty()) {
        return Ok(out);
    }
    let n = ss.len();
    let mut idx = vec![0usize; n];
    loop {
        if out.len() >= lim {
            return Err(too_many_elements());
        }
        out.push(mk(idx
            .iter()
            .enumerate()
            .map(|(k, &i)| ss[k][i].clone())
            .collect()));
        let mut k = n;
        loop {
            if k == 0 {
                return Ok(out);
            }
            k -= 1;
            idx[k] += 1;
            if idx[k] < ss[k].len() {
                break;
            }
            idx[k] = 0;
        }
    }
}

/// Java `Enumerable#elements()` order of a lazy set.
fn elements_lazy(l: &LazySet, whole: &Value) -> VResult<Vec<Value>> {
    elements_lazy_lim(l, whole, usize::MAX)
}

/// [`elements_lazy`] collected into a Java `ValueVec` that can hold `lim`
/// elements (`toSetEnum`): fails with [`too_many_elements`] at element
/// `lim + 1`, which also stops the enumeration there like Java's.
fn elements_lazy_lim(l: &LazySet, whole: &Value, lim: usize) -> VResult<Vec<Value>> {
    match l {
        LazySet::Unnorm(v) => {
            let mut w = v.clone();
            normalize(&mut w)?;
            Ok(w)
        }
        LazySet::Nat
        | LazySet::Int
        | LazySet::Real
        | LazySet::StringSet
        | LazySet::Any
        | LazySet::Seq(_) => Err(non_enumerable_err(l)),
        LazySet::SetOfFcns(d, r) => {
            if whole.is_empty_set()? {
                return Ok(vec![]);
            }
            if !d.is_enumerable() || !d.is_finite_set()? {
                return Err(EvalError::new(format!(
                    "Attempted to enumerate a set of the form [D -> R],but the domain D:\n{}\ncannot be enumerated.",
                    ppr(d)
                )));
            }
            let dom = d.to_set_vec()?;
            if dom.is_empty() {
                return Ok(vec![Value::Tuple(VArc::new(vec![]))]);
            }
            if !r.is_enumerable() {
                return Err(EvalError::new(format!(
                    "Attempted to enumerate a set of the form [D -> R],but the range R:\n{}\ncannot be enumerated.",
                    ppr(r)
                )));
            }
            let rng = r.elements()?;
            let ss: Vec<Vec<Value>> = vec![rng; dom.len()];
            odometer(&ss, lim, |vals| make_fcn_over(d, dom.clone(), vals))
        }
        LazySet::SetOfRcds(names, sets) => {
            if whole.is_empty_set()? {
                return Ok(vec![]);
            }
            // Field names are kept sorted (RecordValue order).
            let mut pairs: Vec<(IStr, &Value)> = names.iter().cloned().zip(sets.iter()).collect();
            pairs.sort_by_key(|a| a.0);
            let mut ss = Vec::with_capacity(pairs.len());
            for (_, s) in pairs.iter() {
                if !s.is_enumerable() {
                    return Err(EvalError::new(format!(
                        "Attempted to enumerate a set of the form [l1 : v1, ..., ln : vn],\nbut can't enumerate the value of the `{}' field:\n{}",
                        pairs[ss.len()].0,
                        ppr(s)
                    )));
                }
                ss.push(s.elements()?);
            }
            let ns: Vec<IStr> = pairs.iter().map(|p| p.0).collect();
            odometer(&ss, lim, |values| {
                Value::Record(VArc::new(Record::new(ns.clone(), values)))
            })
        }
        LazySet::SetOfTuples(sets) => {
            if whole.is_empty_set()? {
                return Ok(vec![]);
            }
            let mut ss = Vec::with_capacity(sets.len());
            for (i, s) in sets.iter().enumerate() {
                if !s.is_enumerable() {
                    return Err(EvalError::new(format!(
                        "Attempted to enumerate a set of the form s1 \\X s2 ... \\X sn,\nbut can't enumerate s{}:\n{}",
                        i,
                        ppr(s)
                    )));
                }
                ss.push(s.elements()?);
            }
            odometer(&ss, lim, |t| Value::Tuple(VArc::new(t)))
        }
        LazySet::KSubset(k, s) => crate::ksubset::elements(*k, s),
        LazySet::Subset(s) => {
            s.set_size()?;
            if !s.is_enumerable() || !s.is_finite_set()? {
                return Err(EvalError::new(format!(
                    "Attempted to compute the value of an expression of form\nSUBSET S, but S is a non-enumerable value:\n{}",
                    ppr(s)
                )));
            }
            let base = s.to_set_vec()?;
            let n = base.len();
            if n >= 31 {
                return Err(EvalError::assert_code(
                    crate::ec::TLC_MODULE_OVERFLOW,
                    vec![format!("the number of elements in:\n{}", ppr(whole))],
                ));
            }
            // SubsetValue#elementsNormalized: by cardinality, then lexicographic.
            let mut out = Vec::with_capacity(1 << n);
            out.push(Value::Set(VArc::new(vec![])));
            for k in 1..=n {
                let mut idx: Vec<usize> = (0..k).collect();
                loop {
                    out.push(Value::Set(VArc::new(
                        idx.iter().map(|&i| base[i].clone()).collect(),
                    )));
                    let mut i = k;
                    let mut found = false;
                    while i > 0 {
                        i -= 1;
                        if idx[i] != n - k + i {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        break;
                    }
                    idx[i] += 1;
                    for j in i + 1..k {
                        idx[j] = idx[j - 1] + 1;
                    }
                }
            }
            Ok(out)
        }
        LazySet::Union(s) => {
            // UnionValue.Enumerator: `this.toString()` is the enumerator's
            // (Object.toString: class@identity hash).
            let enumerator = || {
                crate::mp::java_object_string(
                    "tlc2.value.impl.UnionValue$Enumerator",
                    l as *const LazySet as usize,
                )
            };
            if !s.is_enumerable() {
                return Err(EvalError::new(format!(
                    "Attempted to enumerate the nonenumerable set:\n{}",
                    enumerator()
                )));
            }
            let mut out = Vec::new();
            for (i, x) in s.elements()?.into_iter().enumerate() {
                if i == 0 && !x.is_enumerable() {
                    return Err(EvalError::new(
                        "Attempted to enumerate UNION(s), but some element of s is nonenumerable.",
                    ));
                }
                if !x.is_enumerable() {
                    return Err(EvalError::new(format!(
                        "Attempted to enumerate the nonenumerable set:\n{}\nwhen enumerating:\n{}",
                        ppr(&x),
                        enumerator()
                    )));
                }
                let rest = lim.saturating_sub(out.len());
                out.extend(elements_lim(&x, rest)?);
                if out.len() > lim {
                    return Err(too_many_elements());
                }
            }
            Ok(out)
        }
        LazySet::Cup(a, b) => {
            if !a.is_enumerable() || !b.is_enumerable() {
                return Err(EvalError::new(format!(
                    "Attempted to enumerate S \\cup T when S:\n{}\nand T:\n{}\nare not both enumerable",
                    ppr(a),
                    ppr(b)
                )));
            }
            let mut out = elements_lim(a, lim)?;
            if out.len() > lim {
                return Err(too_many_elements());
            }
            out.extend(elements_lim(b, lim - out.len())?);
            if out.len() > lim {
                return Err(too_many_elements());
            }
            Ok(out)
        }
        LazySet::Cap(a, b) => {
            let (e, other) = if a.is_enumerable() {
                (a, b)
            } else if b.is_enumerable() {
                (b, a)
            } else {
                return Err(EvalError::new(format!(
                    "Attempted to enumerate S \\cap T when neither S:\n{}\nnor T:\n{}\nis enumerable",
                    ppr(a),
                    ppr(b)
                )));
            };
            let mut out = Vec::new();
            for x in e.elements()? {
                if other.member(&x)? {
                    vv_push(&mut out, x, lim)?;
                }
            }
            Ok(out)
        }
        LazySet::Diff(a, b) => {
            if !a.is_enumerable() {
                return Err(EvalError::new(format!(
                    "Attempted to enumerate S \\ T when S:\n{}\nis not enumerable.",
                    ppr(a)
                )));
            }
            let mut out = Vec::new();
            for x in a.elements()? {
                if !b.member(&x)? {
                    vv_push(&mut out, x, lim)?;
                }
            }
            Ok(out)
        }
        LazySet::Pred(s, p) => {
            if !s.is_enumerable() {
                return Err(EvalError::new(format!(
                    "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
                    ppr(s)
                )));
            }
            let mut out = Vec::new();
            for x in s.elements()? {
                if p.test(&x)? {
                    vv_push(&mut out, x, lim)?;
                }
            }
            Ok(out)
        }
    }
}

/// Java `toTuple()`: tuples, functions with domain 1..n and the empty record.
fn to_tuple(v: &Value) -> VResult<Option<VArc<Vec<Value>>>> {
    match v {
        Value::Tuple(t) => Ok(Some(t.clone())),
        Value::Fcn(_) | Value::Record(_) | Value::FcnLambda(_) => v.as_seq(),
        _ => Ok(None),
    }
}

/// A lazy function's domain and values (`FcnLambdaValue.toFcnRcd`), evaluated.
pub(crate) fn lambda_parts<F: FcnFn + ?Sized>(f: &F) -> VResult<(Vec<Value>, Vec<Value>)> {
    // FcnLambdaValue.toFcnRcd sizes the domain first.
    f.domain().set_size()?;
    let d = f.domain().to_set_vec()?;
    let mut vals = Vec::with_capacity(d.len());
    for x in d.iter() {
        vals.push(f.apply(x)?);
    }
    Ok(((*d).clone(), vals))
}

/// `elem \in [d -> r]` (`SetOfFcnsValue.member`); `whole` makes `[d -> r]` itself, needed
/// only for error messages: `x \in [D -> R]` is tested without building the set (see
/// `eval::eval_in`).
pub(crate) fn fcn_set_member(
    elem: &Value,
    d: &Value,
    r: &Value,
    whole: impl FnOnce() -> Value,
) -> VResult<bool> {
    if !elem.is_fcn_like() {
        if let Value::Model(m) = elem {
            return model_member(m, &whole());
        }
        let whole = whole();
        whole.check_to_string_swallow()?;
        return Err(EvalError::new(format!(
            "Attempted to check if \n{}\nwhich is not a TLC function value, is in the set of functions:\n{}",
            elem,
            ppr(&whole)
        )));
    }
    // An explicit function whose domain is this very set (`[p \in S |-> ...]` keeps
    // S's elements; so do EXCEPT and the states derived from it): the domains are
    // equal. Its values are read in place.
    if let (Value::Fcn(f), Value::Set(ds)) = (elem, d) {
        if let FcnDomain::Values(dv) = &f.domain {
            if VArc::ptr_eq(ds, dv) {
                for v in f.values.iter() {
                    if !r.member(v)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
        }
    }
    // FcnRcdValue with an interval domain: intv.equals(domain);
    // otherwise domain.equals(DOMAIN fcn).
    let fd = elem.domain()?;
    let same = if matches!(fd, Value::Interval(..)) {
        fd.equals(d)?
    } else {
        d.equals(&fd)?
    };
    if !same {
        return Ok(false);
    }
    // An explicit function's values in place; other function-like values converted.
    let converted;
    let vals: &[Value] = match elem {
        Value::Fcn(f) => &f.values,
        _ => {
            converted = elem.to_fcn_parts()?.unwrap().1;
            &converted
        }
    };
    for v in vals.iter() {
        if !r.member(v)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn member_lazy(l: &LazySet, elem: &Value, whole: &Value) -> VResult<bool> {
    let check_member_of = |name: String| {
        EvalError::code(crate::ec::TLC_MODULE_CHECK_MEMBER_OF, vec![ppr(elem), name])
    };
    match l {
        LazySet::Nat => match elem {
            Value::Int(i) => Ok(*i >= 0),
            Value::Model(m) => model_member(m, whole),
            _ => Err(check_member_of("Nat".into())),
        },
        LazySet::Int => match elem {
            Value::Int(_) => Ok(true),
            Value::Model(m) => model_member(m, whole),
            _ => Err(check_member_of("Int".into())),
        },
        LazySet::Real => match elem {
            Value::Int(_) => Ok(true),
            Value::Model(m) => model_member(m, whole),
            _ => Err(check_member_of("Real".into())),
        },
        LazySet::Any => Ok(true),
        LazySet::StringSet => match elem {
            Value::Str(_) => Ok(true),
            Value::Model(m) => model_member(m, whole),
            _ => Err(check_member_of("STRING".into())),
        },
        LazySet::SetOfFcns(d, r) => fcn_set_member(elem, d, r, || whole.clone()),
        LazySet::SetOfRcds(names, sets) => {
            let parts = match elem {
                v if v.is_fcn_like() => {
                    let (d, vals) = v.to_fcn_parts()?.unwrap();
                    if d.iter().all(|k| matches!(k, Value::Str(_))) {
                        Some((d, vals))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            let Some((d, vals)) = parts else {
                if let Value::Model(m) = elem {
                    return model_member(m, whole);
                }
                whole.check_to_string_swallow()?;
                return Err(EvalError::new(format!(
                    "Attempted to check if non-record\n{}\nis in the set of records:\n{}",
                    elem,
                    ppr(whole)
                )));
            };
            if d.len() != names.len() {
                return Ok(false);
            }
            for (k, val) in d.iter().zip(vals.iter()) {
                let Value::Str(s) = k else { return Ok(false) };
                let Some(i) = names.iter().position(|n| n == s) else {
                    return Ok(false);
                };
                if !sets[i].member(val)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        LazySet::SetOfTuples(sets) => match to_tuple(elem)? {
            Some(t) => {
                if t.len() != sets.len() {
                    return Ok(false);
                }
                for (v, s) in t.iter().zip(sets.iter()) {
                    if !s.member(v)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            None => {
                elem.check_to_string_swallow()?;
                whole.check_to_string_swallow()?;
                let err = || {
                    EvalError::new(format!(
                        "Attempted to check if non-tuple\n{}\nis in the set of tuples:\n{}",
                        ppr(elem),
                        ppr(whole)
                    ))
                };
                match elem {
                    Value::Model(m) => model_member(m, whole),
                    Value::Fcn(f) => match &f.domain {
                        FcnDomain::Interval(..) => Ok(false),
                        FcnDomain::Values(d) => {
                            if d.iter().all(|x| matches!(x, Value::Int(_))) {
                                Ok(false)
                            } else {
                                Err(err())
                            }
                        }
                    },
                    Value::FcnLambda(f) => {
                        if matches!(f.domain(), Value::Interval(..)) {
                            return Ok(false);
                        }
                        let (d, _) = elem.to_fcn_parts()?.unwrap();
                        if d.iter().all(|x| matches!(x, Value::Int(_))) {
                            Ok(false)
                        } else {
                            Err(err())
                        }
                    }
                    Value::Record(_) => Err(err()),
                    _ => Err(err()),
                }
            }
        },
        LazySet::KSubset(k, s) => crate::ksubset::member(*k, s, elem),
        LazySet::Subset(s) => {
            if !elem.is_enumerable() {
                elem.check_to_string_swallow()?;
                whole.check_to_string_swallow()?;
                return Err(EvalError::new(format!(
                    "Attempted to check if the non-enumerable value\n{}\nis element of\n{}",
                    ppr(elem),
                    ppr(whole)
                )));
            }
            if crate::coverage::on() {
                crate::covcost::subset_member(s, elem);
            }
            for x in elem.elements_ref()?.iter() {
                if !s.member(x)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        LazySet::Union(s) => {
            if !s.is_enumerable() {
                return Err(EvalError::new(format!(
                    "Attempted to check if:\n {}\nis an element of the non-enumerable set:\n {}",
                    ppr(elem),
                    ppr(whole)
                )));
            }
            for x in s.elements_ref()?.iter() {
                if x.member(elem)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        LazySet::Cup(a, b) => Ok(a.member(elem)? || b.member(elem)?),
        LazySet::Cap(a, b) => Ok(a.member(elem)? && b.member(elem)?),
        LazySet::Diff(a, b) => Ok(a.member(elem)? && !b.member(elem)?),
        LazySet::Seq(s) => match to_tuple(elem)? {
            Some(t) => {
                for v in t.iter() {
                    if !s.member(v)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            None => {
                if let Value::Model(m) = elem {
                    return model_member(m, whole);
                }
                Err(EvalError::code(
                    crate::ec::TLC_MODULE_CHECK_MEMBER_OF,
                    vec![ppr(elem), ppr(whole)],
                ))
            }
        },
        LazySet::Pred(s, p) => match s.member(elem).and_then(|m| Ok(m && p.test_member(elem)?)) {
            Err(e) if e.eval_exception && e.java_class.is_none() => {
                Err(pred_member_err(elem, s, &**p))
            }
            r => r,
        },
        LazySet::Unnorm(v) => {
            for x in v.iter() {
                if x.equals(elem)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
    }
}

// ------------------------------------------------------------ java.util.Random

/// Bit-exact port of `java.util.Random` (48-bit LCG), used by TLC's
/// randomized operators (`RandomElement`, `RandomSubset`, ...).
#[derive(Debug, Clone)]
pub struct JavaRandom {
    seed: u64,
}

const JR_MULT: u64 = 0x5DEECE66D;
const JR_MASK: u64 = (1u64 << 48) - 1;

impl JavaRandom {
    pub fn new(seed: i64) -> Self {
        JavaRandom {
            seed: (seed as u64 ^ JR_MULT) & JR_MASK,
        }
    }
    pub fn set_seed(&mut self, seed: i64) {
        self.seed = (seed as u64 ^ JR_MULT) & JR_MASK;
    }
    fn next(&mut self, bits: u32) -> i32 {
        self.seed = (self.seed.wrapping_mul(JR_MULT).wrapping_add(0xB)) & JR_MASK;
        (self.seed >> (48 - bits)) as u32 as i32
    }
    pub fn next_int(&mut self) -> i32 {
        self.next(32)
    }
    /// `nextInt(bound)`, bound > 0.
    pub fn next_int_bound(&mut self, bound: i32) -> i32 {
        let mut r = self.next(31);
        let m = bound.wrapping_sub(1);
        if bound & m == 0 {
            ((bound as i64 * r as i64) >> 31) as i32
        } else {
            let mut u = r;
            loop {
                r = u % bound;
                if u.wrapping_sub(r).wrapping_add(m) >= 0 {
                    break;
                }
                u = self.next(31);
            }
            r
        }
    }
    pub fn next_long(&mut self) -> i64 {
        ((self.next(32) as i64) << 32).wrapping_add(self.next(32) as i64)
    }
    pub fn next_double(&mut self) -> f64 {
        let hi = (self.next(26) as i64) << 27;
        let lo = self.next(27) as i64;
        (hi + lo) as f64 * (1.0f64 / (1u64 << 53) as f64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tuple_equals_fcn() {
        let t = Value::tuple(vec![Value::Int(5), Value::Int(6)]);
        let f = make_fcn(
            vec![Value::Int(2), Value::Int(1)],
            vec![Value::Int(6), Value::Int(5)],
        )
        .unwrap();
        assert!(t.equals(&f).unwrap());
        let fp = Fp64::new(0);
        assert_eq!(
            t.fingerprint(&fp, fp.new_fp()).unwrap(),
            f.fingerprint(&fp, fp.new_fp()).unwrap()
        );
    }

    #[test]
    fn interval_equals_set() {
        let a = Value::Interval(1, 3);
        let b = Value::set_from(vec![Value::Int(3), Value::Int(1), Value::Int(2)]).unwrap();
        assert!(a.equals(&b).unwrap());
        let fp = Fp64::new(0);
        assert_eq!(
            a.fingerprint(&fp, 7).unwrap(),
            b.fingerprint(&fp, 7).unwrap()
        );
        assert_eq!(b.to_string(), "{1, 2, 3}");
    }

    #[test]
    fn mixed_compare_errors() {
        assert!(Value::Int(1).equals(&Value::str("a")).is_err());
        assert!(!Value::model("m").equals(&Value::Int(1)).unwrap());
    }

    #[test]
    fn set_of_fcns() {
        let s = Value::lazy(LazySet::SetOfFcns(
            Value::Interval(1, 2),
            Value::Interval(0, 1),
        ));
        let v = s.to_set_vec().unwrap();
        assert_eq!(v.len(), 4);
        assert_eq!(v[0].to_string(), "<<0, 0>>");
        assert_eq!(v[3].to_string(), "<<1, 1>>");
    }
}

// ------------------------------------------------- lazy enumeration cache

/// Java's lazy set values (SetOfTuplesValue, SubsetValue, ...) cache their
/// normalized enumeration (`convertAndCache`: `pset`, `fcnSet`, `cupSet`,
/// ...) when they are fingerprinted, written or permuted, and then
/// enumerate (`elements()`) in its normalized order. Each [`LazyVal`] stores
/// its own inline `OnceLock<VArc<Vec<Value>>>` + `java` flag: zero locks,
/// zero global atomics, and freed immediately when the `LazyVal` drops.
const LAZY_CACHE_MIN: usize = 1024;

/// The cached enumeration of `l` (`java_only`: only if TLC would have it
/// cached, see [`Value::convert_and_cache`]).
#[inline]
fn lazy_cache_get(l: &LazyVal, java_only: bool) -> Option<VArc<Vec<Value>>> {
    if java_only && !l.0.java.load(std::sync::atomic::Ordering::Acquire) {
        return None;
    }
    l.0.elems.get().cloned()
}

#[inline]
fn lazy_cache_put(l: &LazyVal, v: &VArc<Vec<Value>>, java: bool) {
    if !java && v.len() < LAZY_CACHE_MIN {
        return;
    }
    let _ = l.0.elems.set(v.clone());
    if java {
        l.0.java.store(true, std::sync::atomic::Ordering::Release);
    }
}

// ------------------------------------------------------ fingerprint cache

/// Composites with at least this many elements use the fingerprint cache.
const FP_CACHE_MIN: usize = 4;
/// Strings at least this long are served from the fingerprint cache (shorter ones are
/// cheaper to hash than to look up and shift in).
const FP_CACHE_MIN_STR: usize = 24;
const FP_CACHE_SIZE: usize = 4096;

#[allow(dead_code)]
enum FpKeep {
    Value(Value),
    Lazy(crate::varc::VWeak<LazyCell>),
}

struct FpCacheEntry {
    key: usize,
    poly: u64,
    /// Keeps the value's address from being reused while cached.
    #[allow(dead_code)]
    keep: FpKeep,
    c: u64,
    len: u64,
    table: Option<crate::fp64::ShiftTable>,
}

thread_local! {
    static FP_CACHE: std::cell::RefCell<Vec<Option<FpCacheEntry>>> =
        std::cell::RefCell::new((0..FP_CACHE_SIZE).map(|_| None).collect());
}

/// SetPredValue.member: an EvalException while deciding membership becomes
/// `Assert.fail` (a TLCRuntimeException).
#[cold]
#[inline(never)]
fn pred_member_err(elem: &Value, s: &Value, p: &dyn PredFn) -> EvalError {
    EvalError::new(format!(
        "Cannot decide if element:\n{}\n is element of:\n{}\nand satisfies the predicate {}",
        ppr(elem),
        ppr(s),
        p.describe()
    ))
}

/// `FcnRcdValue.apply` of an argument outside the domain.
#[cold]
#[inline(never)]
fn fcn_not_in_domain(f: &Value, arg: &Value) -> EvalError {
    EvalError::new(format!(
        "Attempted to apply function:\n{}\nto argument {}, which is not in the domain of the function.",
        ppr(f),
        ppr(arg)
    ))
}

/// `FcnRcdValue.select` of an argument that is not one of the names of a
/// function with string domain kept as a record ([`Record::fcn`]): the
/// search of the normalized domain fails for a non-string argument
/// (`equals`/`compareTo` of a string with a non-string).
#[cold]
#[inline(never)]
pub fn fcn_record_select(r: &Record, arg: &Value) -> VResult<()> {
    if matches!(arg, Value::Str(_)) {
        return Ok(());
    }
    let names = r.names.iter().map(|n| Value::Str(*n)).collect();
    if let Value::Fcn(f) = make_fcn(names, r.values.clone())? {
        if let FcnDomain::Values(d) = &f.domain {
            find_in_sorted(d, arg)?;
        }
    }
    Ok(())
}

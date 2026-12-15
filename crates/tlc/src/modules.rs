//! Standard-module operators implemented natively (port of `tlc2.module.*`:
//! Naturals, Integers, Sequences, FiniteSets, TLC, TLCGetSet, TLCEval, TLCExt,
//! Bags, Randomization, AnySet) and the set operators that `Tool.eval`
//! implements directly (\cup, \cap, \, \subseteq, SUBSET, UNION, DOMAIN).
//!
//! Error codes and messages mirror the Java implementations, including the way
//! `MethodValue` wraps every non-`EvalException` raised inside a Java override
//! into `EC.TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` with the Java method
//! signature.

use crate::builtins::Bi;
use crate::ec;
use crate::eval::{runtime, Ctx};
use crate::value::*;
use crate::varc::VArc;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering as AtOrd};
use std::sync::Mutex;

/// Marker prefix: the evaluator replaces it by appending the source location.
pub const NEEDS_LOCATION: &str = "\u{1}LOC\u{1}";

fn gen_err(msg: impl Into<String>) -> EvalError {
    EvalError::new(msg)
}

pub(crate) fn arg_err(pos: &str, op: &str, typ: &str, v: &Value) -> EvalError {
    EvalError::code(
        ec::TLC_MODULE_ARGUMENT_ERROR,
        vec![pos.into(), op.into(), typ.into(), ppr(v)],
    )
}

fn arg_err_an(pos: &str, op: &str, typ: &str, v: &Value) -> EvalError {
    EvalError::code(
        ec::TLC_MODULE_ARGUMENT_ERROR_AN,
        vec![pos.into(), op.into(), typ.into(), ppr(v)],
    )
}

fn one_arg_err(op: &str, typ: &str, v: &Value) -> EvalError {
    EvalError::code(
        ec::TLC_MODULE_ONE_ARGUMENT_ERROR,
        vec![op.into(), typ.into(), ppr(v)],
    )
}

fn wrong_value(op: &str, what: &str, v: &Value) -> EvalError {
    EvalError::code(
        ec::TLC_MODULE_APPLYING_TO_WRONG_VALUE,
        vec![op.into(), what.into(), ppr(v)],
    )
}

fn overflow(expr: String) -> EvalError {
    EvalError::code(ec::TLC_MODULE_OVERFLOW, vec![expr])
}

/// `Bags.addCounts`.
fn add_counts(n1: i32, n2: i32) -> VResult<i32> {
    n1.checked_add(n2)
        .ok_or_else(|| overflow(format!("{}+{}", n1, n2)))
}

/// A Java `checkcast` failure inside an override body, e.g. `(IntValue) v`.
fn checkcast_err(v: &Value, target: &str) -> EvalError {
    let from = v.java_class_name();
    EvalError::new(format!(
        "class {} cannot be cast to class {} ({} and {} are in unnamed module of loader 'app')",
        from, target, from, target
    ))
}

fn cast_int(v: &Value) -> VResult<i32> {
    match v {
        Value::Int(i) => Ok(*i),
        _ => Err(checkcast_err(v, "tlc2.value.impl.IntValue")),
    }
}

/// Argument conversion failure of a `MethodHandle` (parameter declared as `IntValue`).
fn mh_cast_err(v: &Value, target: &str) -> EvalError {
    EvalError::new(format!("Cannot cast {} to {}", v.java_class_name(), target))
}

fn mh_int(v: &Value) -> VResult<i32> {
    match v {
        Value::Int(i) => Ok(*i),
        _ => Err(mh_cast_err(v, "tlc2.value.impl.IntValue")),
    }
}

fn npe(field: &str, var: &str) -> EvalError {
    // A NullPointerException is wrapped by MethodValue as an EvalException.
    EvalError::new(format!(
        "Cannot read field \"{}\" because \"{}\" is null",
        field, var
    ))
}

const V: &str = "tlc2.value.impl.Value";
const IV: &str = "tlc2.value.impl.IntValue";
/// Parameter list of an `@Evaluation` override.
const TOOL_ARGS: &str = "tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel";

/// `java.lang.reflect.Method#toString` of the Java override backing `b`, or
/// None if `b` is not implemented by a `MethodValue` (keyword operators and
/// `@Evaluation` overrides).
fn java_sig(b: Bi, integers: bool) -> Option<String> {
    use Bi::*;
    let m = |ret: &str, class: &str, name: &str, params: &[&str]| {
        Some(format!(
            "public static {} tlc2.module.{}.{}({})",
            ret,
            class,
            name,
            params.join(",")
        ))
    };
    let bv = "tlc2.value.IBoolValue";
    // Integers.java overrides the Naturals operators when Integers is loaded.
    let nat = if integers { "Integers" } else { "Naturals" };
    match b {
        Plus => m(IV, nat, "Plus", &[IV, IV]),
        Minus => m(IV, nat, "Minus", &[IV, IV]),
        Times => m(IV, nat, "Times", &[IV, IV]),
        Lt => m(bv, nat, "LT", &[V, V]),
        Le => m(bv, nat, "LE", &[V, V]),
        Gt if integers => m("tlc2.value.impl.BoolValue", nat, "GT", &[V, V]),
        Gt => m(bv, nat, "GT", &[V, V]),
        Ge => m(bv, nat, "GEQ", &[V, V]),
        DotDot => m("tlc2.value.impl.IntervalValue", nat, "DotDot", &[IV, IV]),
        Div => m(IV, nat, "Divide", &[IV, IV]),
        Mod => m(IV, nat, "Mod", &[IV, IV]),
        Exp => m(IV, nat, "Expt", &[IV, IV]),
        Neg => m(IV, "Integers", "Neg", &[IV]),
        Seq => m(V, "Sequences", "Seq", &[V]),
        Len => m(IV, "Sequences", "Len", &[V]),
        Concat => m(V, "Sequences", "Concat", &[V, V]),
        Append => m(V, "Sequences", "Append", &[V, V]),
        Head => m(V, "Sequences", "Head", &[V]),
        Tail => m(V, "Sequences", "Tail", &[V]),
        SubSeq => m(V, "Sequences", "SubSeq", &[V, V, V]),
        SelectSeq => m(V, "Sequences", "SelectSeq", &[V, V]),
        IsFiniteSet => m(bv, "FiniteSets", "IsFiniteSet", &[V]),
        Cardinality => m(IV, "FiniteSets", "Cardinality", &[V]),
        Print => m(V, "TLC", "Print", &[V, V]),
        PrintT => m(V, "TLC", "PrintT", &[V]),
        ToString => m(V, "TLC", "ToString", &[V]),
        ColonGt => m(V, "TLC", "MakeFcn", &[V, V]),
        AtAt => m(V, "TLC", "CombineFcn", &[V, V]),
        SortSeq => m(V, "TLC", "SortSeq", &[V, V]),
        Permutations => m(V, "TLC", "Permutations", &[V]),
        RandomElement => m(V, "TLC", "RandomElement", &[V]),
        TLCSet => m(V, "TLCGetSet", "TLCSet", &[V, V]),
        TLCGet => m(V, "TLCGetSet", "TLCGetEval", &[TOOL_ARGS]),
        TLCEval => m(V, "TLCEval", "tlcEval", &[TOOL_ARGS]),
        TLCCache => m(V, "TLCExt", "tlcEval2", &[TOOL_ARGS]),
        TLCNoOp => m(V, "TLCExt", "tlcNoOp", &[V]),
        TLCModelValue => Some(format!(
            "public static synchronized {} tlc2.module.TLCExt.tlcModelValue({})",
            V, V
        )),
        TLCFP => Some(format!(
            "public static synchronized {} tlc2.module.TLCExt.tlcFingerprint({})",
            IV, V
        )),
        TLCGetOrDefault => m(V, "TLCExt", "tlcGetOrDefault", &[V, V]),
        EmptyBag => m(V, "Bags", "EmptyBag", &[]),
        IsABag => m(bv, "Bags", "IsABag", &[V]),
        BagCardinality => m(IV, "Bags", "BagCardinality", &[V]),
        BagIn => m(bv, "Bags", "BagIn", &[V, V]),
        CopiesIn => m(IV, "Bags", "CopiesIn", &[V, V]),
        BagCup => m(V, "Bags", "BagCup", &[V, V]),
        BagDiff => m(V, "Bags", "BagDiff", &[V, V]),
        BagUnion => m(V, "Bags", "BagUnion", &[V]),
        SqSubseteq => m(bv, "Bags", "SqSubseteq", &[V, V]),
        BagOfAll => m(V, "Bags", "BagOfAll", &[V, V]),
        BagToSet => m(V, "Bags", "BagToSet", &[V]),
        SetToBag => m(V, "Bags", "SetToBag", &[V]),
        RandomSubset => m(V, "Randomization", "RandomSubset", &[V, V]),
        RandomSetOfSubsets => m(V, "Randomization", "RandomSetOfSubsets", &[V, V, V]),
        RandomSubsetSet => m(V, "Randomization", "RandomSubsetSet", &[V, V, V]),
        FoldSet => Some(format!(
            "public static {} tlc2.overrides.FiniteSetsExt.foldSet(tlc2.value.impl.OpValue,{},tlc2.value.impl.Enumerable)",
            V, V
        )),
        KSubset => Some(format!(
            "public static {} tlc2.overrides.FiniteSetsExt.kSubset({},{})",
            V, V, V
        )),
        ToJson | ToJsonArray | ToJsonObject => Some(format!(
            "public static tlc2.value.impl.StringValue tlc2.module.Json.{}(tlc2.value.IValue) throws java.io.IOException",
            match b {
                ToJson => "toJson",
                ToJsonArray => "toJsonArray",
                _ => "toJsonObject",
            }
        )),
        IODeserialize => Some(
            "public static final tlc2.value.IValue tlc2.overrides.IOUtils.ioDeserialize(tlc2.value.impl.StringValue,tlc2.value.impl.BoolValue) throws java.io.IOException"
                .to_string(),
        ),
        JsonDeserialize | NdJsonDeserialize => Some(format!(
            "public static tlc2.value.IValue tlc2.module.Json.{}(tlc2.value.impl.StringValue) throws java.io.IOException",
            if b == JsonDeserialize { "deserialize" } else { "ndDeserialize" }
        )),
        JsonSerialize | NdJsonSerialize => Some(format!(
            "public static synchronized tlc2.value.impl.BoolValue tlc2.module.Json.{}(tlc2.value.impl.StringValue,{}) throws java.io.IOException",
            if b == JsonSerialize { "serialize" } else { "ndSerialize" },
            V
        )),
        Warshall => m(V, "TransitiveClosure", "Warshall", &[V]),
        AreConnectedIn => Some(format!(
            "public static {} tlc2.overrides.Graphs.areConnectedIn({},{},{})",
            V, V, V, V
        )),
        IsStronglyConnected => Some(format!(
            "public static {} tlc2.overrides.Graphs.isStronglyConnected({})",
            V, V
        )),
        _ => None,
    }
}

/// Java registers the Integers overrides after the Naturals ones, so they
/// win for operators defined in Naturals whenever Integers is loaded.
fn integers_loaded(ctx: &Ctx) -> bool {
    ctx.spec.module_names.iter().any(|m| m == "Integers")
}

/// `EvaluatingValue.eval` of the `@Evaluation` override `method` (Java
/// `Method#toString` without the parameter list): wraps every exception.
pub(crate) fn wrap_evaluation(method: &str, mut e: EvalError) -> EvalError {
    e.eval_exception = false;
    // A FingerprintException's trace is lost in the wrapping exception.
    if crate::eval::fpsrc::has_frames() {
        let _ = crate::eval::fpsrc::take_frames();
    }
    wrap_override(&format!("{}({})", method, TOOL_ARGS), e)
}

/// `MethodValue.eval`: pass `EvalException`s through, wrap everything else.
pub(crate) fn wrap_override(sig: &str, e: EvalError) -> EvalError {
    // A FingerprintException (a failure inside a method of a value with a
    // source) is no EvalException: wrapped, and its trace is lost.
    if crate::eval::fpsrc::has_frames() {
        let _ = crate::eval::fpsrc::take_frames();
    } else if e.eval_exception {
        return e;
    }
    let text = match e.code {
        Some(c) => crate::mp::get_message(crate::mp::NONE, c, &e.params),
        None => e.msg.clone(),
    };
    EvalError::assert_code(
        ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE,
        vec![sig.to_string(), text],
    )
}

// ------------------------------------------------------------- randomness

struct RandState {
    /// `RANDOM_GEN` this state was (re)initialized for.
    gen: u64,
    /// `RandomEnumerableValues.RANDOMS` of this thread: the generator and
    /// the state object it was last initialized for (`TLCStateRandom.state`,
    /// compared by identity: see [`CurState`]).
    rng: Option<JavaRandom>,
    initialized_for: Option<u64>,
    /// `IdThread.getCurrentState()`: the state whose successors are being
    /// generated (None: initial states, or after `setErrState`).
    current: Option<CurState>,
}

/// A Java `TLCState` object as far as `TLCStateRandom` is concerned: its
/// fingerprint (the seed is `fp ^ randomSeed`) and an identity (TLC
/// re-seeds when the current state is a different *object*, even one with
/// the same fingerprint, e.g. a state reconstructed for an error trace).
/// States explored by the model checker use their trace index as identity;
/// reconstructed states get fresh ones ([`fresh_state_id`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CurState {
    pub fp: u64,
    pub id: u64,
}

/// A thread's random generator taken out by [`reset_random_snapshot`]
/// (`RandomEnumerableValues.reset()`), or the main thread's parked one.
pub struct RandSnapshot {
    gen: u64,
    rng: Option<JavaRandom>,
    initialized_for: Option<u64>,
}

/// `RandomEnumerableValues.randomSeed` (process-wide).
static RANDOM_SEED: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(0);
/// Bumped by `set_random_seed`: threads drop their generators.
static RANDOM_GEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
/// Identities of reconstructed states (disjoint from trace indices).
static NEXT_STATE_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1 << 63);
/// The main thread's generator and current state while the model checker's
/// workers run (see [`park_main_rand`]).
static MAIN_RAND: std::sync::Mutex<Option<(RandSnapshot, Option<CurState>)>> =
    std::sync::Mutex::new(None);

thread_local! {
    /// `RandomEnumerableValues.RANDOMS`: one generator per thread (each TLC
    /// worker has its own, re-seeded from the state it explores).
    static RAND: std::cell::RefCell<RandState> = const {
        std::cell::RefCell::new(RandState {
            gen: 0,
            rng: None,
            current: None,
            initialized_for: None,
        })
    };
}

fn with_rand_state<R>(f: impl FnOnce(&mut RandState) -> R) -> R {
    RAND.with(|r| {
        let mut r = r.borrow_mut();
        let gen = RANDOM_GEN.load(AtOrd::Acquire);
        if r.gen != gen {
            r.gen = gen;
            r.rng = None;
            r.initialized_for = None;
        }
        f(&mut r)
    })
}

/// `tlc2.module.TLC.OUTPUT`: the writer the REPL installs while it
/// evaluates an expression; `Print`/`PrintT` write to it instead of
/// `ToolIO.out`.
static TLC_OUTPUT_ON: AtomicBool = AtomicBool::new(false);
/// The strings written to `TLC.OUTPUT` (one `Writer.write(String)` each).
static TLC_OUTPUT: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// Install (`true`) or remove `TLC.OUTPUT`; removing it returns what was
/// written to it.
pub fn set_tlc_output(on: bool) -> String {
    set_tlc_output_writes(on).concat()
}

/// [`set_tlc_output`], returning the strings written to `TLC.OUTPUT` one by
/// one (`Writer.write(String)` calls; a test's writer logs them).
pub fn set_tlc_output_writes(on: bool) -> Vec<String> {
    let out = std::mem::take(&mut *TLC_OUTPUT.lock().unwrap_or_else(|e| e.into_inner()));
    TLC_OUTPUT_ON.store(on, AtOrd::SeqCst);
    out
}

#[cold]
fn tlc_output(text: impl FnOnce() -> String) -> bool {
    if !TLC_OUTPUT_ON.load(AtOrd::SeqCst) {
        return false;
    }
    TLC_OUTPUT
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .push(text());
    true
}

/// `RandomEnumerableValues.setSeed` (TLC's `-seed`).
pub fn set_random_seed(seed: i64) {
    RANDOM_SEED.store(seed, AtOrd::SeqCst);
    RANDOM_GEN.fetch_add(1, AtOrd::SeqCst);
}

/// `RandomEnumerableValues.getSeed()`.
pub fn random_seed() -> i64 {
    RANDOM_SEED.load(AtOrd::SeqCst)
}

/// `RandomEnumerableValues.reset()`: next use starts a fresh `Random(seed)`.
pub fn reset_random() {
    with_rand_state(|r| {
        r.rng = None;
        r.initialized_for = None;
    });
}

/// `TLCStateRandom.initialize()` (`RANDOMS.get()`): create the generator and
/// re-seed it for the current state if it was not initialized for it.
fn rand_initialize(st: &mut RandState) {
    let seed = RANDOM_SEED.load(AtOrd::Relaxed);
    let rng = st.rng.get_or_insert_with(|| JavaRandom::new(seed));
    if let Some(c) = st.current {
        if st.initialized_for != Some(c.id) {
            rng.set_seed((c.fp as i64) ^ seed);
            st.initialized_for = Some(c.id);
        }
    }
}

/// `RandomEnumerableValues.reset()` returning the previous generator (after
/// `get()` initialized it for the current state), for
/// [`restore_random_snapshot`] (`RandomEnumerableValues.set(snapshot)`):
/// `TLCTrace.getTrace` reconstructs a trace with a fresh generator.
pub fn reset_random_snapshot() -> RandSnapshot {
    with_rand_state(|r| {
        rand_initialize(r);
        RandSnapshot {
            gen: r.gen,
            rng: r.rng.take(),
            initialized_for: r.initialized_for.take(),
        }
    })
}

/// `RandomEnumerableValues.set(snapshot)`.
pub fn restore_random_snapshot(s: RandSnapshot) {
    with_rand_state(|r| {
        if s.gen == r.gen {
            r.rng = s.rng;
            r.initialized_for = s.initialized_for;
        }
    });
}

/// A fresh identity for a reconstructed state object (see [`CurState`]).
pub fn fresh_state_id() -> u64 {
    NEXT_STATE_ID.fetch_add(1, AtOrd::Relaxed)
}

/// `IdThread.setCurrentState`: in BFS model checking, TLC re-seeds the random
/// generator with `fp(state) ^ seed` whenever the current state changes, so
/// that RandomElement & co. are deterministic per state (required to
/// reconstruct error traces).
pub fn set_current_state(cur: Option<CurState>) {
    with_rand_state(|r| r.current = cur);
}

/// `IdThread.getCurrentState()`.
pub fn current_state() -> Option<CurState> {
    with_rand_state(|r| r.current)
}

/// [`set_current_state`] of a state without a known identity (a fresh one).
pub fn set_current_state_fp(fp: Option<u64>) {
    set_current_state(fp.map(|fp| CurState {
        fp,
        id: fresh_state_id(),
    }));
}

/// Swap this thread's generator and current state with `slot`'s.
fn swap_rand(slot: &mut (RandSnapshot, Option<CurState>)) {
    with_rand_state(|r| {
        let gen = r.gen;
        let mine = RandSnapshot {
            gen,
            rng: r.rng.take(),
            initialized_for: r.initialized_for.take(),
        };
        let theirs = std::mem::replace(&mut slot.0, mine);
        if theirs.gen == gen {
            r.rng = theirs.rng;
            r.initialized_for = theirs.initialized_for;
        }
        std::mem::swap(&mut r.current, &mut slot.1);
    });
}

/// The model checker runs its (first) worker on the main thread: park the
/// main thread's generator (used for the initial states and by
/// `ModelChecker`'s call-stack replay, [`with_main_rand`]) and give the
/// worker a thread's fresh one. Undone by [`unpark_main_rand`].
pub fn park_main_rand() {
    let mut slot = (
        RandSnapshot {
            gen: RANDOM_GEN.load(AtOrd::Acquire),
            rng: None,
            initialized_for: None,
        },
        None,
    );
    swap_rand(&mut slot);
    *MAIN_RAND.lock().unwrap_or_else(|e| e.into_inner()) = Some(slot);
}

/// Restore the main thread's generator parked by [`park_main_rand`].
pub fn unpark_main_rand() {
    let slot = MAIN_RAND.lock().unwrap_or_else(|e| e.into_inner()).take();
    if let Some(mut slot) = slot {
        swap_rand(&mut slot);
    }
}

/// Run `f` with the main thread's generator and current state (Java runs it
/// on the main thread), if parked.
pub fn with_main_rand<R>(f: impl FnOnce() -> R) -> R {
    let slot = MAIN_RAND.lock().unwrap_or_else(|e| e.into_inner()).take();
    let Some(mut slot) = slot else {
        return f();
    };
    swap_rand(&mut slot);
    let r = f();
    swap_rand(&mut slot);
    *MAIN_RAND.lock().unwrap_or_else(|e| e.into_inner()) = Some(slot);
    r
}

pub(crate) fn with_rng<R>(f: impl FnOnce(&mut JavaRandom) -> R) -> R {
    with_rand_state(|st| {
        rand_initialize(st);
        f(st.rng.as_mut().unwrap())
    })
}

/// `RandomGenerator.primes`.
const PRIMES: [i32; 1341] = [
    1277011, 1277021, 1277039, 1277041, 1277063, 1277069, 1277071, 1277083, 1277093, 1277099,
    1277113, 1277137, 1277147, 1277197, 1277207, 1277209, 1277233, 1277249, 1277257, 1277267,
    1277299, 1277321, 1277323, 1277357, 1277359, 1277369, 1277387, 1277429, 1277449, 1277461,
    1277477, 1277483, 1277491, 1277501, 1277543, 1277557, 1277569, 1277593, 1277597, 1277621,
    1277629, 1277651, 1277657, 1277677, 1277699, 1277723, 1277729, 1277741, 1277743, 1277753,
    1277761, 1277791, 1277803, 1277813, 1277819, 1277833, 1277849, 1277863, 1277867, 1277879,
    1277897, 1277909, 1277911, 1277957, 1277971, 1277993, 1278007, 1278029, 1278031, 1278047,
    1278097, 1278107, 1278113, 1278131, 1278139, 1278163, 1278181, 1278191, 1278197, 1278203,
    1278209, 1278217, 1278227, 1278253, 1278287, 1278289, 1278323, 1278337, 1278341, 1278371,
    1278373, 1278379, 1278391, 1278397, 1278401, 1278419, 1278437, 1278439, 1278463, 1278467,
    1278479, 1278481, 1278493, 1278527, 1278551, 1278583, 1278601, 1278611, 1278617, 1278619,
    1278623, 1278631, 1278637, 1278659, 1278671, 1278701, 1278709, 1278713, 1278721, 1278733,
    1278769, 1278779, 1278787, 1278799, 1278803, 1278811, 1278817, 1278839, 1278857, 1278881,
    1278899, 1278911, 1278983, 1278997, 1279001, 1279013, 1279021, 1279027, 1279039, 1279043,
    1279081, 1279087, 1279093, 1279111, 1279123, 1279133, 1279141, 1279163, 1279171, 1279177,
    1279181, 1279183, 1279189, 1279193, 1279211, 1279249, 1279253, 1279303, 1279307, 1279309,
    1279319, 1279321, 1279337, 1279357, 1279361, 1279417, 1279427, 1279457, 1279459, 1279483,
    1279493, 1279507, 1279511, 1279519, 1279541, 1279547, 1279549, 1279561, 1279583, 1279601,
    1279609, 1279627, 1279643, 1279657, 1279661, 1279667, 1279673, 1279679, 1279687, 1279693,
    1279703, 1279727, 1279753, 1279757, 1279787, 1279801, 1279807, 1279813, 1279819, 1279823,
    1279843, 1279847, 1279853, 1279871, 1279877, 1279907, 1279919, 1279921, 1279931, 1279937,
    1279961, 1279969, 1279997, 1280023, 1280101, 1280107, 1280113, 1280119, 1280129, 1280131,
    1280141, 1280159, 1280161, 1280173, 1280179, 1280183, 1280221, 1280231, 1280267, 1280281,
    1280291, 1280297, 1280309, 1280317, 1280333, 1280371, 1280399, 1280401, 1280407, 1280417,
    1280431, 1280453, 1280473, 1280519, 1280537, 1280549, 1280561, 1280567, 1280597, 1280603,
    1280623, 1280633, 1280651, 1280659, 1280677, 1280693, 1280707, 1280737, 1280743, 1280759,
    1280761, 1280767, 1280789, 1280791, 1280803, 1280821, 1280833, 1280837, 1280857, 1280863,
    1280869, 1280887, 1280921, 1280947, 1280969, 1280987, 1280989, 1281029, 1281041, 1281043,
    1281047, 1281083, 1281089, 1281097, 1281101, 1281131, 1281149, 1281157, 1281167, 1281187,
    1281193, 1281211, 1281221, 1281229, 1281253, 1281257, 1281263, 1281281, 1281283, 1281317,
    1281331, 1281349, 1281367, 1281383, 1281389, 1281407, 1281431, 1281433, 1281439, 1281451,
    1281457, 1281463, 1281503, 1281521, 1281523, 1281541, 1281547, 1281551, 1281563, 1281587,
    1281649, 1281653, 1281667, 1281673, 1281677, 1281691, 1281697, 1281703, 1281727, 1281739,
    1281751, 1281773, 1281779, 1281781, 1281799, 1281803, 1281809, 1281821, 1281823, 1281827,
    1281853, 1281871, 1281883, 1281899, 1281937, 1281941, 1281961, 1281971, 1281979, 1281983,
    1282007, 1282009, 1282031, 1282033, 1282051, 1282069, 1282079, 1282081, 1282093, 1282109,
    1282117, 1282121, 1282133, 1282153, 1282163, 1282187, 1282201, 1282213, 1282231, 1282241,
    1282261, 1282277, 1282279, 1282289, 1282297, 1282343, 1282349, 1282363, 1282381, 1282387,
    1282399, 1282417, 1282423, 1282427, 1282451, 1282469, 1282471, 1282493, 1282499, 1282507,
    1282511, 1282513, 1282517, 1282529, 1282543, 1282571, 1282577, 1282597, 1282607, 1282613,
    1282627, 1282637, 1282639, 1282649, 1282657, 1282661, 1282681, 1282693, 1282703, 1282717,
    1282739, 1282751, 1282763, 1282781, 1282783, 1282807, 1282817, 1282867, 1282877, 1282903,
    1282907, 1282909, 1282913, 1282933, 1282943, 1282951, 1282961, 1282969, 1282993, 1283011,
    1283017, 1283021, 1283027, 1283063, 1283069, 1283083, 1283099, 1283111, 1283119, 1283129,
    1283137, 1283159, 1283167, 1283171, 1283173, 1283179, 1283207, 1283237, 1283297, 1283323,
    1283333, 1283339, 1283353, 1283383, 1283389, 1283417, 1283437, 1283441, 1283473, 1283479,
    1283509, 1283521, 1283537, 1283539, 1283543, 1283549, 1283563, 1283573, 1283591, 1283603,
    1283677, 1283683, 1283701, 1283707, 1283717, 1283719, 1283731, 1283753, 1283759, 1283767,
    1283771, 1283797, 1283831, 1283839, 1283873, 1283879, 1283881, 1283897, 1283903, 1283939,
    1283941, 1283957, 1283969, 1283981, 1283983, 1284007, 1284037, 1284043, 1284047, 1284053,
    1284083, 1284131, 1284169, 1284187, 1284209, 1284211, 1284223, 1284263, 1284271, 1284287,
    1284293, 1284301, 1284313, 1284317, 1284329, 1284341, 1284373, 1284379, 1284383, 1284421,
    1284427, 1284433, 1284443, 1284467, 1284473, 1284487, 1284511, 1284523, 1284541, 1284551,
    1284553, 1284559, 1284583, 1284601, 1284617, 1284623, 1284631, 1284641, 1284659, 1284691,
    1284709, 1284713, 1284737, 1284739, 1284763, 1284769, 1284791, 1284793, 1284823, 1284841,
    1284847, 1284851, 1284863, 1284889, 1284901, 1284917, 1284931, 1284937, 1284967, 1284971,
    1284977, 1284991, 1285021, 1285049, 1285051, 1285057, 1285061, 1285069, 1285099, 1285111,
    1285117, 1285129, 1285139, 1285147, 1285159, 1285169, 1285181, 1285199, 1285213, 1285223,
    1285231, 1285237, 1285247, 1285259, 1285267, 1285279, 1285283, 1285289, 1285301, 1285351,
    1285381, 1285393, 1285397, 1285411, 1285429, 1285441, 1285451, 1285469, 1285481, 1285507,
    1285511, 1285513, 1285517, 1285519, 1285547, 1285549, 1285553, 1285607, 1285619, 1285633,
    1285649, 1285679, 1285699, 1285703, 1285717, 1285741, 1285747, 1285759, 1285763, 1285777,
    1285789, 1285793, 1285799, 1285811, 1285813, 1285841, 1285847, 1285853, 1285859, 1285871,
    1285877, 1285891, 1285903, 1285913, 1285937, 1285943, 1285969, 1285981, 1285993, 1286011,
    1286017, 1286039, 1286071, 1286081, 1286093, 1286099, 1286107, 1286119, 1286147, 1286149,
    1286177, 1286189, 1286191, 1286209, 1286227, 1286239, 1286261, 1286267, 1286269, 1286273,
    1286287, 1286303, 1286323, 1286359, 1286371, 1286381, 1286387, 1286399, 1286419, 1286447,
    1286489, 1286491, 1286503, 1286513, 1286521, 1286533, 1286557, 1286561, 1286569, 1286581,
    1286587, 1286617, 1286629, 1286633, 1286641, 1286647, 1286653, 1286657, 1286669, 1286683,
    1286693, 1286707, 1286711, 1286773, 1286777, 1286783, 1286797, 1286807, 1286819, 1286821,
    1286833, 1286837, 1286839, 1286843, 1286881, 1286939, 1286941, 1286953, 1286959, 1286969,
    1286981, 1286983, 1287007, 1287047, 1287059, 1287061, 1287067, 1287071, 1287101, 1287109,
    1287131, 1287133, 1287157, 1287163, 1287173, 1287179, 1287197, 1287199, 1287217, 1287233,
    1287239, 1287289, 1287323, 1287329, 1287343, 1287347, 1287353, 1287361, 1287371, 1287373,
    1287401, 1287431, 1287457, 1287467, 1287469, 1287479, 1287487, 1287491, 1287499, 1287511,
    1287541, 1287551, 1287553, 1287569, 1287589, 1287593, 1287607, 1287613, 1287623, 1287661,
    1287683, 1287691, 1287697, 1287707, 1287731, 1287739, 1287743, 1287749, 1287751, 1287757,
    1287761, 1287787, 1287799, 1287817, 1287821, 1287829, 1287841, 1287857, 1287883, 1287887,
    1287899, 1287917, 1287947, 1287961, 1287967, 1287973, 1287983, 1287989, 1287997, 1288003,
    1288009, 1288013, 1288033, 1288037, 1288043, 1288051, 1288057, 1288061, 1288099, 1288103,
    1288109, 1288117, 1288163, 1288169, 1288171, 1288187, 1288193, 1288201, 1288213, 1288247,
    1288249, 1288291, 1288307, 1288337, 1288349, 1288361, 1288363, 1288367, 1288393, 1288421,
    1288423, 1288429, 1288439, 1288487, 1288513, 1288519, 1288531, 1288541, 1288543, 1288559,
    1288571, 1288597, 1288603, 1288607, 1288613, 1288643, 1288649, 1288657, 1288691, 1288697,
    1288699, 1288709, 1288711, 1288733, 1288769, 1288783, 1288799, 1288817, 1288823, 1288829,
    1288831, 1288843, 1288849, 1288853, 1288871, 1288873, 1288877, 1288891, 1288919, 1288921,
    1288933, 1288939, 1288951, 1288967, 1288981, 1288993, 1288997, 1289003, 1289009, 1289027,
    1289039, 1289053, 1289077, 1289083, 1289111, 1289129, 1289149, 1289153, 1289159, 1289179,
    1289213, 1289231, 1289237, 1289261, 1289273, 1289287, 1289303, 1289329, 1289333, 1289341,
    1289363, 1289371, 1289381, 1289401, 1289411, 1289423, 1289429, 1289447, 1289459, 1289513,
    1289531, 1289537, 1289551, 1289557, 1289567, 1289593, 1289597, 1289599, 1289621, 1289623,
    1289627, 1289653, 1289657, 1289677, 1289711, 1289713, 1289731, 1289747, 1289749, 1289753,
    1289779, 1289789, 1289801, 1289803, 1289831, 1289839, 1289851, 1289867, 1289881, 1289921,
    1289927, 1289933, 1289963, 1289969, 1289971, 1290013, 1290019, 1290031, 1290049, 1290077,
    1290083, 1290109, 1290131, 1290143, 1290151, 1290161, 1290167, 1290169, 1290173, 1290199,
    1290203, 1290209, 1290257, 1290259, 1290287, 1290293, 1290299, 1290319, 1290329, 1290371,
    1290379, 1290427, 1290431, 1290433, 1290439, 1290463, 1290467, 1290469, 1290491, 1290503,
    1290533, 1290539, 1290551, 1290563, 1290571, 1290581, 1290593, 1290607, 1290629, 1290631,
    1290637, 1290643, 1290649, 1290659, 1290673, 1290683, 1290719, 1290791, 1290811, 1290823,
    1290847, 1290853, 1290857, 1290869, 1290901, 1290907, 1290923, 1290937, 1290983, 1291001,
    1291007, 1291009, 1291019, 1291021, 1291063, 1291079, 1291111, 1291117, 1291139, 1291153,
    1291159, 1291163, 1291177, 1291193, 1291211, 1291217, 1291219, 1291223, 1291229, 1291249,
    1291271, 1291313, 1291321, 1291327, 1291343, 1291349, 1291357, 1291369, 1291379, 1291387,
    1291391, 1291421, 1291447, 1291453, 1291471, 1291481, 1291483, 1291489, 1291501, 1291523,
    1291547, 1291567, 1291579, 1291603, 1291637, 1291669, 1291673, 1291691, 1291783, 1291793,
    1291799, 1291817, 1291819, 1291831, 1291861, 1291877, 1291883, 1291907, 1291909, 1291931,
    1291957, 1291963, 1291967, 1291991, 1291999, 1292009, 1292023, 1292029, 1292063, 1292069,
    1292089, 1292099, 1292113, 1292131, 1292141, 1292143, 1292149, 1292167, 1292177, 1292219,
    1292237, 1292243, 1292251, 1292257, 1292261, 1292281, 1292293, 1292309, 1292329, 1292339,
    1292353, 1292371, 1292383, 1292387, 1292419, 1292429, 1292441, 1292477, 1292491, 1292503,
    1292509, 1292539, 1292549, 1292563, 1292567, 1292579, 1292587, 1292591, 1292593, 1292597,
    1292609, 1292633, 1292639, 1292653, 1292657, 1292659, 1292693, 1292701, 1292713, 1292717,
    1292729, 1292737, 1292783, 1292789, 1292801, 1292813, 1292831, 1292843, 1292857, 1292887,
    1292927, 1292947, 1292953, 1292957, 1292971, 1292983, 1292989, 1292999, 1293001, 1293011,
    1293031, 1293077, 1293119, 1293133, 1293137, 1293157, 1293169, 1293179, 1293199, 1293203,
    1293233, 1293239, 1293247, 1293251, 1293277, 1293283, 1293287, 1293307, 1293317, 1293319,
    1293323, 1293329, 1293361, 1293367, 1293373, 1293401, 1293419, 1293421, 1293433, 1293473,
    1293491, 1293493, 1293499, 1293529, 1293533, 1293541, 1293553, 1293559, 1293583, 1293587,
    1293613, 1293619, 1293647, 1293659, 1293701, 1293739, 1293757, 1293763, 1293791, 1293797,
    1293821, 1293829, 1293839, 1293841, 1293857, 1293869, 1293899, 1293917, 1293923, 1293931,
    1293947, 1293949, 1293961, 1293967, 1293977, 1293979, 1293983, 1294019, 1294021, 1294031,
    1294037, 1294039, 1294061, 1294081, 1294087, 1294103, 1294121, 1294123, 1294129, 1294169,
    1294177, 1294199, 1294201, 1294231, 1294253, 1294273, 1294277, 1294301, 1294303, 1294309,
    1294339, 1294351, 1294361, 1294367, 1294369, 1294393, 1294399, 1294453, 1294459, 1294471,
    1294477, 1294483, 1294561, 1294571, 1294583, 1294597, 1294609, 1294621, 1294627, 1294633,
    1294639, 1294649, 1294651, 1294691, 1294721, 1294723, 1294729, 1294753, 1294757, 1294759,
    1294817, 1294823, 1294841, 1294849, 1294939, 1294957, 1294967, 1294973, 1294987, 1294999,
    1295003, 1295027, 1295033, 1295051, 1295057, 1295069, 1295071, 1295081, 1295089, 1295113,
    1295131, 1295137, 1295159, 1295183, 1295191, 1295201, 1295207, 1295219, 1295221, 1295243,
    1295263, 1295279, 1295293, 1295297, 1295299, 1295309, 1295317, 1295321, 1295323, 1295339,
    1295347, 1295369, 1295377, 1295387, 1295389, 1295447, 1295473, 1295491, 1295501, 1295513,
    1295533, 1295543, 1295549, 1295551, 1295561, 1295563, 1295603, 1295611, 1295617, 1295639,
    1295647, 1295653, 1295681, 1295711, 1295717, 1295737, 1295741, 1295747, 1295761, 1295783,
    1295803, 1295809, 1295813, 1295839, 1295849, 1295867, 1295869, 1295873, 1295881, 1295947,
    1295953,
];

pub(crate) fn next_prime(r: &mut JavaRandom) -> i64 {
    let mut index = PRIMES.len();
    while index == PRIMES.len() {
        index = (r.next_double() * index as f64).floor() as usize;
    }
    PRIMES[index] as i64
}

fn prime_factors(mut n: i64) -> Vec<i64> {
    let mut out = vec![];
    let mut p = 2i64;
    while p * p <= n {
        while n % p == 0 {
            out.push(p);
            n /= p;
        }
        p += 1;
    }
    if n > 1 {
        out.push(n);
    }
    out
}

/// `EnumerableValue.computeOptimalMandA`.
pub(crate) fn optimal_m_and_a(size: i32) -> (i64, i64) {
    static CACHE: Mutex<Option<HashMap<i32, (i64, i64)>>> = Mutex::new(None);
    if let Some(v) = CACHE
        .lock()
        .unwrap()
        .get_or_insert_with(HashMap::new)
        .get(&size)
    {
        return *v;
    }
    let mut n = std::cmp::max(size as i64, 9);
    loop {
        let pf = prime_factors(n);
        let mut distinct = pf.clone();
        distinct.dedup();
        if !(n % 4 == 0 || distinct.len() == pf.len()) {
            let a = distinct.iter().product::<i64>() + 1;
            CACHE.lock().unwrap().as_mut().unwrap().insert(size, (n, a));
            return (n, a);
        }
        n += 1;
    }
}

/// `EnumerableValue.SubsetEnumerator`: k pseudo-random indices in [0, n).
/// Port of `SetOfFcnsOrRcdsValue.getRandomSubset` (SetOfTuples, SetOfRcds,
/// SetOfFcns): draw random indices into the product and decode them in mixed
/// radix, without enumerating the product.
fn random_subset_product(k: i32, s: &Value) -> VResult<Option<Value>> {
    let Value::Lazy(l) = s else { return Ok(None) };
    if !matches!(
        &**l,
        LazySet::SetOfTuples(_) | LazySet::SetOfRcds(..) | LazySet::SetOfFcns(..)
    ) {
        return Ok(None);
    }
    // SetOfFcnsOrRcdsValue.elements(k): an empty set has no element to pick, and
    // its constituents need not be enumerable (e.g. [Nat -> {}], Nat \X {}).
    if s.is_empty_set()? {
        return Ok(Some(Value::empty_set()));
    }
    // (constituents, element builder)
    let (consts, build): (Vec<VArc<Vec<Value>>>, ElemBuilder) = match &**l {
        LazySet::SetOfTuples(sets) => {
            let c = sets
                .iter()
                .map(|x| x.to_set_vec())
                .collect::<VResult<Vec<_>>>()?;
            (c, Box::new(Value::tuple))
        }
        LazySet::SetOfRcds(names, sets) => {
            let c = sets
                .iter()
                .map(|x| x.to_set_vec())
                .collect::<VResult<Vec<_>>>()?;
            let names = names.clone();
            (
                c,
                Box::new(move |v| {
                    Value::Record(VArc::new(crate::value::Record::new(names.clone(), v)))
                }),
            )
        }
        LazySet::SetOfFcns(d, r) => {
            let dom = d.to_set_vec()?;
            let rng = r.to_set_vec()?;
            let c = vec![rng; dom.len()];
            (
                c,
                Box::new(move |v| crate::value::make_fcn_sorted_domain(dom.clone(), v)),
            )
        }
        _ => return Ok(None),
    };
    if consts.iter().any(|c| c.is_empty()) {
        return Ok(Some(Value::empty_set()));
    }
    // needBigInteger: running product leaves the int range.
    let mut size: u128 = 1;
    let mut big = false;
    let is_fcn_single = matches!(&**l, LazySet::SetOfFcns(..))
        && consts.first().map(|c| c.len() == 1).unwrap_or(true);
    for c in &consts {
        size = size.saturating_mul(c.len() as u128);
        if size > i32::MAX as u128 {
            big = true;
        }
    }
    if is_fcn_single {
        big = false;
    }
    let decode = |idx: u128| -> Value {
        let mut vals = Vec::with_capacity(consts.len());
        let mut rescale: u128 = 1;
        let mut scales = vec![0u128; consts.len()];
        for i in (0..consts.len()).rev() {
            scales[i] = rescale;
            rescale = rescale.saturating_mul(consts[i].len() as u128);
        }
        for (i, c) in consts.iter().enumerate() {
            vals.push(c[((idx / scales[i]) % c.len() as u128) as usize].clone());
        }
        build(vals)
    };
    let mut out = Vec::with_capacity(k.max(0) as usize);
    if !big {
        for i in random_indices(k, size as i32) {
            out.push(decode(i as u128));
        }
    } else {
        // BigIntegerSubsetEnumerator: index_i = (x * i + a) mod size.
        let a: i128 = with_rng(|r| r.next_long()).wrapping_abs() as i128;
        let x: i128 = (i64::MAX - 24) as i128;
        let sz = size as i128;
        for i in 0..k as i128 {
            let idx = (x * i + a).rem_euclid(sz);
            out.push(decode(idx as u128));
        }
    }
    Ok(Some(Value::set_from(out)?))
}

fn random_indices(k: i32, n: i32) -> Vec<i32> {
    if n <= 0 {
        return vec![];
    }
    let (m, a) = optimal_m_and_a(n);
    let (mut index, c) = with_rng(|r| {
        let i = r.next_int_bound(n) as i64;
        (i, next_prime(r))
    });
    let mut out = Vec::with_capacity(k.max(0) as usize);
    for _ in 0..k {
        loop {
            index = (a * index + c) % m;
            if index < n as i64 {
                break;
            }
        }
        out.push(index as i32);
    }
    out
}

// ---------------------------------------------------------------- registers

/// Marker for an unset register slot in `runtime().registers`.
fn unset_marker() -> Value {
    Value::model("\u{0}unset")
}

fn is_unset(v: &Value) -> bool {
    matches!(v, Value::Model(m) if m.name.as_str() == "\u{0}unset")
}

thread_local! {
    /// Id of the TLC worker running on this thread (`IdThread.GetId()`);
    /// `None` on other threads (the main thread: ASSUMEs, initial states,
    /// POSTCONDITIONs), whose `TLCSet` writes every worker's register and
    /// whose `TLCGet` reads worker 0's (`AbstractChecker.setAllValues` /
    /// `getValue(0, i)`).
    static WORKER_ID: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// Mark the current thread as TLC worker `id` (or as a non-worker thread).
pub fn set_worker_id(id: Option<usize>) {
    WORKER_ID.with(|w| w.set(id));
}

/// The id of the TLC worker running on this thread, if any.
pub fn worker_id() -> Option<usize> {
    WORKER_ID.with(|w| w.get())
}

static NUM_WORKERS: AtomicUsize = AtomicUsize::new(1);

/// `TLCGlobals.getNumWorkers()`.
pub fn num_workers() -> usize {
    NUM_WORKERS.load(AtOrd::Relaxed)
}

/// Size the per-worker registers for `n` workers (`TLCGlobals.setNumWorkers`).
/// Every run starts with empty registers (Java's `IdThread`s, which hold
/// them, are created per run).
pub fn set_num_workers(n: usize) {
    let n = n.max(1);
    NUM_WORKERS.store(n, AtOrd::Relaxed);
    let r = runtime();
    *r.registers.lock().unwrap() = vec![vec![]; n];
    *r.named_registers.lock().unwrap() = vec![HashMap::new(); n];
}

/// `AbstractChecker.getAllValue(idx)`: register `idx` of every worker
/// (`None`: not set).
pub fn get_all_value(idx: usize) -> Vec<Option<Value>> {
    runtime()
        .registers
        .lock()
        .unwrap()
        .iter()
        .map(|r| r.get(idx).filter(|v| !is_unset(v)).cloned())
        .collect()
}

/// The register index of the current thread (worker 0 for non-workers).
fn reg_worker() -> usize {
    worker_id().unwrap_or(0)
}

/// Set a named register (`TLCSet("s:..", v)`), e.g. `_Possible`'s counts.
pub fn set_named_register(k: &str, v: Value) {
    let mut regs = runtime().named_registers.lock().unwrap();
    match worker_id() {
        Some(w) => {
            if regs.len() <= w {
                regs.resize(w + 1, HashMap::new());
            }
            regs[w].insert(k.to_string(), v);
        }
        None => {
            for r in regs.iter_mut() {
                r.insert(k.to_string(), v.clone());
            }
        }
    }
}

/// `TLCGet("s:..")`: the current worker's named register.
fn get_named_register(k: &str) -> Option<Value> {
    let regs = runtime().named_registers.lock().unwrap();
    regs.get(reg_worker()).and_then(|r| r.get(k)).cloned()
}

/// `TLCGet("all:named")`: [k \in K |-> [w \in 1..workers |-> TLCGet(k)]],
/// where K are worker 0's named registers (`getAllNamedRegisterValues`).
fn all_named_registers() -> VResult<Value> {
    let regs = runtime().named_registers.lock().unwrap().clone();
    let mut dom = vec![];
    let mut vals = vec![];
    if let Some(first) = regs.first() {
        for k in first.keys() {
            dom.push(Value::str(k));
            vals.push(Value::tuple(
                regs.iter()
                    .map(|r| r.get(k).cloned().unwrap_or_else(|| Value::tuple(vec![])))
                    .collect(),
            ));
        }
    }
    if dom.is_empty() {
        return Ok(Value::tuple(vec![]));
    }
    crate::value::make_fcn(dom, vals)
}

/// `TLCGet("all")`: [i \in I |-> [w \in 1..workers |-> TLCGet(i)]], where I
/// are the registers set in worker 0 (`AbstractChecker.getAllValues`).
fn all_registers() -> VResult<Value> {
    let regs = runtime().registers.lock().unwrap().clone();
    let mut dom = vec![];
    let mut vals = vec![];
    if let Some(first) = regs.first() {
        for (i, v) in first.iter().enumerate() {
            if !is_unset(v) {
                dom.push(Value::Int(i as i32));
                vals.push(Value::tuple(
                    regs.iter()
                        .map(|r| {
                            r.get(i)
                                .filter(|v| !is_unset(v))
                                .cloned()
                                .unwrap_or_else(|| Value::tuple(vec![]))
                        })
                        .collect(),
                ));
            }
        }
    }
    if dom.is_empty() {
        Ok(Value::tuple(vec![]))
    } else {
        crate::value::make_fcn(dom, vals)
    }
}

fn get_register(i: i32) -> Option<Value> {
    let regs = runtime().registers.lock().unwrap();
    regs.get(reg_worker())
        .and_then(|r| r.get(i as usize))
        .filter(|v| !is_unset(v))
        .cloned()
}

/// `TLCSet(i, v)`: the current worker's register, or every worker's.
fn set_register(i: usize, v: &Value) {
    let mut regs = runtime().registers.lock().unwrap();
    let set = |r: &mut Vec<Value>| {
        if r.len() <= i {
            r.resize(i + 1, unset_marker());
        }
        r[i] = v.clone();
    };
    match worker_id() {
        Some(w) => {
            if regs.len() <= w {
                regs.resize(w + 1, vec![]);
            }
            set(&mut regs[w]);
        }
        None => regs.iter_mut().for_each(set),
    }
}

/// Request of `TLCSet("exit", TRUE)` (the checker should stop).
pub static EXIT_REQUESTED: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// Polynomial index used by `TLCFP` (`FP64.New()`, TLC's `-fp`).
static FP_INDEX: AtomicUsize = AtomicUsize::new(0);

/// `TLCGlobals.mainChecker.stop()` / `simulator.stop()` (the debugger's
/// `terminate` request).
pub fn request_stop() {
    EXIT_REQUESTED.store(true, std::sync::atomic::Ordering::SeqCst);
}

pub fn set_fp_index(i: usize) {
    FP_INDEX.store(i, AtOrd::Relaxed);
}

/// The `-fp` index of the run (`FP64.getIrredPoly()` is `POLYS[fp_index()]`).
pub fn fp_index() -> usize {
    FP_INDEX.load(AtOrd::Relaxed)
}

// ------------------------------------------------------------------- helpers

/// Java `toSetEnum()` (None if the value is not an enumerable set).
fn to_set_enum(v: &Value) -> VResult<Option<VArc<Vec<Value>>>> {
    if v.is_enumerable() {
        Ok(Some(v.to_set_vec()?))
    } else {
        Ok(None)
    }
}

/// Java `toTuple()`.
fn to_tuple(v: &Value) -> VResult<Option<VArc<Vec<Value>>>> {
    match v {
        Value::Tuple(_) | Value::Fcn(_) | Value::Record(_) | Value::FcnLambda(_) => v.as_seq(),
        _ => Ok(None),
    }
}

/// Java `toFcnRcd()`.
fn to_fcn(v: &Value) -> VResult<Option<(Vec<Value>, Vec<Value>)>> {
    v.to_fcn_parts()
}

fn utf16(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

fn bool_of(v: &Value) -> Option<bool> {
    v.as_bool()
}

pub fn eval_builtin(ctx: &Ctx, b: Bi, a: &[Value]) -> VResult<Value> {
    let b = if b == Bi::TLCEvalCtx { Bi::TLCEval } else { b };
    // Only build the Java signature (for MethodValue error wrapping) on error.
    eval_builtin0(ctx, b, a).map_err(|e| match java_sig(b, integers_loaded(ctx)) {
        // EvaluatingValue (@Evaluation, e.g. TLCGetEval) wraps every exception.
        Some(sig) if b == Bi::TLCGet => {
            let mut e = e;
            e.eval_exception = false;
            wrap_override(&sig, e)
        }
        Some(sig) => wrap_override(&sig, e),
        None => e,
    })
}

/// CommunityModules overrides with a fallback (`builtins::fallback_override_for`):
/// `call` is the call of the TLA+ definition, evaluated if the override
/// does not apply.
pub fn fallback_override(
    ctx: &Ctx,
    b: Bi,
    call: &crate::ir::IrRef,
    env: &crate::eval::Env,
) -> VResult<Value> {
    use crate::eval::eval;
    let crate::ir::IrKind::Call(id, a) = &call.kind else {
        return eval(ctx, call, env);
    };
    let own = ctx.spec.ops[*id].own_params;
    let args = &a[a.len().saturating_sub(own)..];
    match b {
        // SequencesExt.replaceFirstSubSeq: strings only.
        Bi::ReplaceFirstSubSeq if args.len() == 3 => {
            let r = eval(ctx, &args[0], env)?;
            let s = eval(ctx, &args[1], env)?;
            let t = eval(ctx, &args[2], env)?;
            if let (Value::Str(r), Value::Str(s), Value::Str(t)) = (&r, &s, &t) {
                let (r, s, t) = (r.as_str(), s.as_str(), t.as_str());
                if s.is_empty() {
                    return Ok(Value::str(&format!("{}{}", r, t)));
                }
                // StringUtils.replaceOnce(t, s, r)
                return Ok(Value::str(&t.replacen(s, r, 1)));
            }
            eval(ctx, call, env)
        }
        // IOUtils.textSerialize: the "TXT" format only.
        Bi::IOSerialize if args.len() == 3 => {
            let k = intern;
            let result = |code: i32, out: &str, err: &str| {
                Value::record(vec![
                    (k("exitValue"), Value::Int(code)),
                    (k("stdout"), Value::str(out)),
                    (k("stderr"), Value::str(err)),
                ])
            };
            let options = match eval(ctx, &args[2], env) {
                Ok(v @ Value::Record(_)) => v,
                Ok(v) => {
                    return Ok(result(
                        1,
                        "",
                        &format!(
                            "java.lang.ClassCastException: class {} cannot be cast to class tlc2.value.impl.RecordValue",
                            v.java_class_name()
                        ),
                    ))
                }
                Err(e) => return Ok(result(1, "", &crate::checker::error_text(&e))),
            };
            let format = options.apply(&Value::str("format"))?;
            if !matches!(&format, Value::Str(f) if f.as_str() == "TXT") {
                return eval(ctx, call, env);
            }
            let value = eval(ctx, &args[0], env)?;
            let dest = eval(ctx, &args[1], env)?;
            let (Value::Str(text), Value::Str(dest)) = (&value, &dest) else {
                return Ok(result(1, "", "java.lang.ClassCastException"));
            };
            let open = options.apply(&Value::str("openOptions"))?;
            let mut oo = std::fs::OpenOptions::new();
            for o in open.as_seq()?.map(|v| (*v).clone()).unwrap_or_default() {
                // StandardOpenOption.valueOf
                if let Value::Str(s) = &o {
                    match s.as_str() {
                        "WRITE" => {
                            oo.write(true);
                        }
                        "APPEND" => {
                            oo.append(true);
                        }
                        "CREATE" => {
                            oo.create(true);
                        }
                        "CREATE_NEW" => {
                            oo.create_new(true);
                        }
                        "TRUNCATE_EXISTING" => {
                            oo.truncate(true);
                        }
                        _ => {}
                    }
                }
            }
            match oo
                .open(dest.as_str())
                .and_then(|mut f| std::io::Write::write_all(&mut f, text.as_str().as_bytes()))
            {
                Ok(()) => Ok(result(0, "Finish writing to the file with success!", "")),
                Err(e) => Ok(result(1, "", &format!("java.io.IOException: {}", e))),
            }
        }
        _ => eval(ctx, call, env),
    }
}

/// `TLCEval.tlcEvalConst`: a constant-level argument with an empty context is
/// fully normalized (errors for incomparable elements), unlike `convert`.
pub fn tlc_eval_const(v: Value) -> VResult<Value> {
    let r = (|| -> VResult<Value> {
        let r = match &v {
            Value::Lazy(_) if v.is_enumerable() => Value::Set(v.to_set_vec()?),
            Value::FcnLambda(_) => v.to_explicit_fcn()?,
            _ => v.clone(),
        };
        if crate::coverage::on() {
            crate::covcost::tlc_eval(&v, &r);
        }
        Ok(r)
    })();
    r.map_err(|e| match java_sig(Bi::TLCEval, false) {
        Some(sig) => wrap_override(&sig, e),
        None => e,
    })
}

/// Try to sort `keys` into an index permutation by `cmp_tlc`. Returns `None` if
/// any two keys are mutually incomparable (caller falls back to linear `equals`).
fn sorted_index(keys: &[Value]) -> Option<Vec<usize>> {
    let n = keys.len();
    if n < 2 {
        return Some((0..n).collect());
    }
    // Fast check: already sorted (true for normalized Fcn / Tuple domains).
    let mut already_sorted = true;
    for i in 1..n {
        match keys[i - 1].cmp_tlc(&keys[i]) {
            Ok(std::cmp::Ordering::Greater) => {
                already_sorted = false;
                break;
            }
            Ok(_) => {}
            Err(_) => return None,
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    if already_sorted {
        return Some(order);
    }
    let mut ok = true;
    order.sort_by(|&a, &b| match keys[a].cmp_tlc(&keys[b]) {
        Ok(o) => o,
        Err(_) => {
            ok = false;
            std::cmp::Ordering::Equal
        }
    });
    if ok {
        Some(order)
    } else {
        None
    }
}

/// Binary search `keys` via `order` (from [`sorted_index`]) for `target`.
/// Returns `Ok(Some(orig_idx))` if found, `Ok(None)` if absent, or `Err(())` if
/// `target` is incomparable with an element (caller falls back to linear `equals`).
fn bsearch_by_order(keys: &[Value], order: &[usize], target: &Value) -> Result<Option<usize>, ()> {
    let (mut lo, mut hi) = (0i64, order.len() as i64 - 1);
    while lo <= hi {
        let mid = ((lo + hi) as u64 >> 1) as usize;
        let idx = order[mid];
        match keys[idx].cmp_tlc(target) {
            Ok(std::cmp::Ordering::Less) => lo = mid as i64 + 1,
            Ok(std::cmp::Ordering::Greater) => hi = mid as i64 - 1,
            Ok(std::cmp::Ordering::Equal) => {
                return match keys[idx].equals(target) {
                    Ok(true) => Ok(Some(idx)),
                    Ok(false) => Ok(None),
                    Err(_) => Err(()),
                };
            }
            Err(_) => return Err(()),
        }
    }
    Ok(None)
}

/// Binary search a `cmp_tlc`-sorted slice `keys` for `target`.
fn bsearch_sorted(keys: &[Value], target: &Value) -> Result<Option<usize>, ()> {
    let (mut lo, mut hi) = (0i64, keys.len() as i64 - 1);
    while lo <= hi {
        let mid = ((lo + hi) as u64 >> 1) as usize;
        match keys[mid].cmp_tlc(target) {
            Ok(std::cmp::Ordering::Less) => lo = mid as i64 + 1,
            Ok(std::cmp::Ordering::Greater) => hi = mid as i64 - 1,
            Ok(std::cmp::Ordering::Equal) => {
                return match keys[mid].equals(target) {
                    Ok(true) => Ok(Some(mid)),
                    Ok(false) => Ok(None),
                    Err(_) => Err(()),
                };
            }
            Err(_) => return Err(()),
        }
    }
    Ok(None)
}

/// Look up `target` in `keys` using `order` when `keys.len() >= 16`, falling back
/// to exact linear `equals` if `order` is `None` or `target` is incomparable.
fn find_key(keys: &[Value], order: Option<&[usize]>, target: &Value) -> VResult<Option<usize>> {
    if let Some(ord) = order {
        if let Ok(found) = bsearch_by_order(keys, ord, target) {
            return Ok(found);
        }
    }
    for (j, e) in keys.iter().enumerate() {
        if target.equals(e)? {
            return Ok(Some(j));
        }
    }
    Ok(None)
}

/// `UnionValue.union`.
fn eval_builtin_union(v: &Value) -> VResult<Value> {
    if is_reducible(v) && !matches!(v, Value::Interval(..)) {
        let outer = raw_elems(v)?;
        if outer.iter().all(|e| {
            matches!(e, Value::Set(_))
                || matches!(e, Value::Lazy(l) if matches!(&**l, LazySet::Unnorm(_)))
        }) {
            let lim = vv_limit(VV_DEFAULT);
            let mut all: Vec<Value> = vec![];
            for e in outer.iter() {
                all.extend(raw_elems(e)?);
            }
            if all.len() >= 16 {
                let mut comparable = true;
                all.sort_by(|a, b| match a.cmp_tlc(b) {
                    Ok(o) => o,
                    Err(_) => {
                        comparable = false;
                        std::cmp::Ordering::Equal
                    }
                });
                if comparable {
                    let mut deduped: Vec<Value> = Vec::with_capacity(all.len());
                    for x in all {
                        if let Some(last) = deduped.last() {
                            if last.equals(&x)? {
                                continue;
                            }
                        }
                        vv_push(&mut deduped, x, lim)?;
                    }
                    return Ok(Value::set_sorted(deduped));
                }
            }
            let mut out: Vec<Value> = vec![];
            for e in outer.iter() {
                for x in raw_elems(e)? {
                    if !linear_member(&out, &x)? {
                        vv_push(&mut out, x, lim)?;
                    }
                }
            }
            return Value::set_from(out);
        }
    }
    Ok(Value::lazy(LazySet::Union(v.clone())))
}

fn is_reducible(v: &Value) -> bool {
    match v {
        Value::Set(_) | Value::Interval(..) => true,
        Value::Lazy(l) => matches!(&**l, LazySet::Unnorm(_)),
        _ => false,
    }
}

/// The element vector of a `SetEnumValue` / `IntervalValue` as stored (no
/// normalization).
fn raw_elems(v: &Value) -> VResult<Vec<Value>> {
    match v {
        Value::Lazy(l) => match &**l {
            LazySet::Unnorm(e) => Ok(e.clone()),
            _ => Ok((*v.to_set_vec()?).clone()),
        },
        _ => Ok((*v.to_set_vec()?).clone()),
    }
}

/// Linear `equals` membership (`ValueVec.search(elem, false)`).
fn linear_member(elems: &[Value], e: &Value) -> VResult<bool> {
    for x in elems {
        if x.equals(e)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `SetEnumValue.cup` / `IntervalValue.cup` (receiver `r` is reducible);
/// a failure is a FingerprintException if `r` has a source.
fn reducible_cup(r: &Value, other: &Value) -> VResult<Value> {
    let v = reducible_cup0(r, other);
    if v.is_err() {
        return crate::eval::fpsrc::wrap(r, v);
    }
    v
}

fn reducible_cup0(r: &Value, other: &Value) -> VResult<Value> {
    if crate::coverage::on() {
        crate::covcost::cup(r, other);
    }
    // Fast O(|a| + |b|) sorted two-pointer merge when both sides are normalized sets.
    if let (Value::Set(a), Value::Set(b)) = (r, other) {
        if a.is_empty() {
            return Ok(other.clone());
        }
        if b.is_empty() {
            return Ok(r.clone());
        }
        let lim = vv_limit(VV_DEFAULT);
        if a.len() > lim {
            return Err(too_many_elements());
        }
        let mut out = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        let mut comparable = true;
        while i < a.len() && j < b.len() {
            match a[i].cmp_tlc(&b[j]) {
                Ok(std::cmp::Ordering::Less) => {
                    vv_push(&mut out, a[i].clone(), lim)?;
                    i += 1;
                }
                Ok(std::cmp::Ordering::Greater) => {
                    vv_push(&mut out, b[j].clone(), lim)?;
                    j += 1;
                }
                Ok(std::cmp::Ordering::Equal) => {
                    vv_push(&mut out, a[i].clone(), lim)?;
                    i += 1;
                    j += 1;
                }
                Err(_) => {
                    comparable = false;
                    break;
                }
            }
        }
        if comparable {
            while i < a.len() {
                vv_push(&mut out, a[i].clone(), lim)?;
                i += 1;
            }
            while j < b.len() {
                vv_push(&mut out, b[j].clone(), lim)?;
                j += 1;
            }
            return Ok(Value::set_sorted(out));
        }
    }
    let elems = raw_elems(r)?;
    if elems.is_empty() {
        return Ok(other.clone());
    }
    if is_reducible(other) {
        // new ValueVec()
        let lim = vv_limit(VV_DEFAULT);
        if elems.len() > lim {
            return Err(too_many_elements());
        }
        let mut out = elems.clone();
        for e in other.elements()? {
            if !r.member(&e)? {
                vv_push(&mut out, e, lim)?;
            }
        }
        return Value::set_from(out);
    }
    let v = Value::lazy(LazySet::Cup(r.clone(), other.clone()));
    if crate::coverage::on() {
        // new SetCupValue(this, set, cm)
        crate::covcost::register(&v, crate::covcost::cm_of(r));
    }
    Ok(v)
}

/// `Reducible.cap` / `Reducible.diff` (a failure is a FingerprintException
/// if `r` has a source).
fn reducible_filter(r: &Value, other: &Value, keep_members: bool) -> VResult<Value> {
    let v = reducible_filter0(r, other, keep_members);
    if v.is_err() {
        return crate::eval::fpsrc::wrap(r, v);
    }
    v
}

fn reducible_filter0(r: &Value, other: &Value, keep_members: bool) -> VResult<Value> {
    let lim = vv_limit(VV_DEFAULT);
    // Fast O(|a| + |b|) sorted two-pointer merge when both sides are normalized sets.
    if let (Value::Set(a), Value::Set(b)) = (r, other) {
        if a.is_empty() {
            return Ok(Value::set_sorted(vec![]));
        }
        if b.is_empty() {
            return Ok(if keep_members {
                Value::set_sorted(vec![])
            } else {
                r.clone()
            });
        }
        // Only use two-pointer merge when sizes are comparable; if `a` is much
        // smaller than `b`, binary search per element of `a` is faster.
        if a.len() * 4 >= b.len() {
            let mut out = Vec::with_capacity(if keep_members {
                a.len().min(b.len())
            } else {
                a.len()
            });
            let (mut i, mut j) = (0, 0);
            let mut comparable = true;
            while i < a.len() && j < b.len() {
                match a[i].cmp_tlc(&b[j]) {
                    Ok(std::cmp::Ordering::Less) => {
                        if !keep_members {
                            vv_push(&mut out, a[i].clone(), lim)?;
                        }
                        i += 1;
                    }
                    Ok(std::cmp::Ordering::Greater) => {
                        j += 1;
                    }
                    Ok(std::cmp::Ordering::Equal) => {
                        if keep_members {
                            vv_push(&mut out, a[i].clone(), lim)?;
                        }
                        i += 1;
                        j += 1;
                    }
                    Err(_) => {
                        comparable = false;
                        break;
                    }
                }
            }
            if comparable {
                if !keep_members {
                    while i < a.len() {
                        vv_push(&mut out, a[i].clone(), lim)?;
                        i += 1;
                    }
                }
                return Ok(Value::set_sorted(out));
            }
        } else {
            let mut out = Vec::with_capacity(a.len());
            for x in a.iter() {
                if other.member(x)? == keep_members {
                    vv_push(&mut out, x.clone(), lim)?;
                }
            }
            return Ok(Value::set_sorted(out));
        }
    }
    let mut v = vec![];
    // new ValueVec()
    let elems = match r {
        Value::Lazy(l) => match &**l {
            LazySet::Unnorm(e) => SetElems::Ref(e),
            _ => r.set_elems()?,
        },
        _ => r.set_elems()?,
    };
    for x in elems.iter() {
        if other.member(x)? == keep_members {
            vv_push(&mut v, x.clone(), lim)?;
        }
    }
    Value::set_from(v)
}

/// `Enumerable.isSubsetEq` (with the symbolic shortcuts of IntervalValue and
/// SubsetValue). Every Java implementation catches a RuntimeException and
/// rethrows it as `FingerprintException.getNewHead(this, e)` when the
/// receiver has a source, so in the `CallStackTool` replay a failing
/// `SUBSET (1..3) \subseteq (1..4)` is reported as "unable to fingerprint".
pub fn is_subset_eq(a: &Value, b: &Value) -> VResult<bool> {
    let r = is_subset_eq0(a, b);
    if r.is_err() {
        return crate::eval::fpsrc::wrap(a, r);
    }
    r
}

fn is_subset_eq0(a: &Value, b: &Value) -> VResult<bool> {
    if let (Value::Interval(l1, h1), Value::Interval(l2, h2)) = (a, b) {
        if l2 <= l1 && h2 >= h1 {
            return Ok(true);
        }
    }
    if let (Value::Lazy(x), Value::Lazy(y)) = (a, b) {
        if let (LazySet::Subset(s1), LazySet::Subset(s2)) = (&**x, &**y) {
            if s1.is_enumerable() {
                return is_subset_eq(s1, s2);
            }
        }
    }
    for x in a.elements_ref()?.iter() {
        if !b.member(x)? {
            return Ok(false);
        }
    }
    Ok(true)
}

static CONST_BOOLEAN: std::sync::LazyLock<Value> = std::sync::LazyLock::new(|| {
    let v = Value::set_sorted(vec![FALSE, TRUE]);
    v.make_immortal();
    v
});
static CONST_STRING_SET: std::sync::LazyLock<Value> = std::sync::LazyLock::new(|| {
    let v = Value::lazy(LazySet::StringSet);
    v.make_immortal();
    v
});
static CONST_NAT: std::sync::LazyLock<Value> = std::sync::LazyLock::new(|| {
    let v = Value::lazy(LazySet::Nat);
    v.make_immortal();
    v
});
static CONST_INT: std::sync::LazyLock<Value> = std::sync::LazyLock::new(|| {
    let v = Value::lazy(LazySet::Int);
    v.make_immortal();
    v
});
static CONST_REAL: std::sync::LazyLock<Value> = std::sync::LazyLock::new(|| {
    let v = Value::lazy(LazySet::Real);
    v.make_immortal();
    v
});
static CONST_ANY: std::sync::LazyLock<Value> = std::sync::LazyLock::new(|| {
    let v = Value::lazy(LazySet::Any);
    v.make_immortal();
    v
});
static CONST_EMPTY_BAG: std::sync::LazyLock<Value> = std::sync::LazyLock::new(|| {
    let v = Value::tuple(vec![]);
    v.make_immortal();
    v
});

fn eval_builtin0(ctx: &Ctx, b: Bi, a: &[Value]) -> VResult<Value> {
    use Bi::*;
    let _ = ctx;
    Ok(match b {
        Boolean => CONST_BOOLEAN.clone(),
        StringSet => CONST_STRING_SET.clone(),
        Nat => CONST_NAT.clone(),
        Int => CONST_INT.clone(),
        Real => CONST_REAL.clone(),
        Infinity => return Err(gen_err("TLC does not support Infinity")),
        // Tool: new SubsetValue(arg) (no check; errors surface on use).
        Subset => Value::lazy(LazySet::Subset(a[0].clone())),
        // UnionValue.union
        Union if crate::coverage::on() => {
            let v = eval_builtin_union(&a[0])?;
            crate::covcost::union(&a[0], &v);
            v
        }
        Union => eval_builtin_union(&a[0])?,
        Domain => {
            if !a[0].is_fcn_like() {
                // Tool OPCODE_domain
                return Err(EvalError::new(format!(
                    "{}Attempted to apply the operator DOMAIN to a non-function\n({})",
                    NEEDS_LOCATION,
                    crate::eval::kind_string(&a[0])
                )));
            }
            a[0].domain()?
        }
        Cup => {
            if is_reducible(&a[0]) {
                reducible_cup(&a[0], &a[1])?
            } else if is_reducible(&a[1]) {
                reducible_cup(&a[1], &a[0])?
            } else {
                let v = Value::lazy(LazySet::Cup(a[0].clone(), a[1].clone()));
                if crate::coverage::on() {
                    // new SetCupValue(arg1, arg2, cm)
                    crate::covcost::register(&v, crate::coverage::cur());
                }
                v
            }
        }
        Cap => {
            if is_reducible(&a[0]) {
                reducible_filter(&a[0], &a[1], true)?
            } else if is_reducible(&a[1]) {
                reducible_filter(&a[1], &a[0], true)?
            } else {
                Value::lazy(LazySet::Cap(a[0].clone(), a[1].clone()))
            }
        }
        SetMinus => {
            if is_reducible(&a[0]) {
                reducible_filter(&a[0], &a[1], false)?
            } else {
                Value::lazy(LazySet::Diff(a[0].clone(), a[1].clone()))
            }
        }
        Subseteq => {
            if !a[0].is_enumerable() {
                // Java's Assert.fail(msg, expr) appends the expression's location;
                // eval_builtin_ir adds it (see NEEDS_LOCATION).
                return Err(gen_err(format!("{}{}", NEEDS_LOCATION, "Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.")));
            }
            Value::Bool(is_subset_eq(&a[0], &a[1])?)
        }
        // ---------------------------------------------------- Naturals/Integers
        Plus => {
            let (x, y) = (mh_int(&a[0])?, mh_int(&a[1])?);
            Value::Int(
                x.checked_add(y)
                    .ok_or_else(|| overflow(format!("{}+{}", x, y)))?,
            )
        }
        Minus => {
            let (x, y) = (mh_int(&a[0])?, mh_int(&a[1])?);
            Value::Int(
                x.checked_sub(y)
                    .ok_or_else(|| overflow(format!("{}-{}", x, y)))?,
            )
        }
        Times => {
            let (x, y) = (mh_int(&a[0])?, mh_int(&a[1])?);
            Value::Int(
                x.checked_mul(y)
                    .ok_or_else(|| overflow(format!("{}*{}", x, y)))?,
            )
        }
        Neg => {
            let x = mh_int(&a[0])?;
            Value::Int(
                x.checked_neg()
                    .ok_or_else(|| overflow("--2147483648".into()))?,
            )
        }
        Lt | Le | Gt | Ge => {
            // Naturals.GEQ reports its operator as ">"; Integers.GEQ (which
            // overrides it whenever Integers is part of the spec) as ">=".
            let op = match b {
                Lt => "<",
                Le => "<=",
                Ge if integers_loaded(ctx) => ">=",
                _ => ">",
            };
            let x = match a[0] {
                Value::Int(i) => i,
                _ => return Err(arg_err_an("first", op, "integer", &a[0])),
            };
            let y = match a[1] {
                Value::Int(i) => i,
                _ => return Err(arg_err_an("second", op, "integer", &a[1])),
            };
            Value::Bool(match b {
                Lt => x < y,
                Le => x <= y,
                Gt => x > y,
                _ => x >= y,
            })
        }
        Div => {
            let (x, y) = (mh_int(&a[0])?, mh_int(&a[1])?);
            if y == 0 {
                return Err(EvalError::code(ec::TLC_MODULE_DIVISION_BY_ZERO, vec![]));
            }
            if !integers_loaded(ctx) {
                // Naturals.Divide (no overflow check; floors only negative quotients).
                let q = x.wrapping_div(y);
                return Ok(Value::Int(if q < 0 && q.wrapping_mul(y) != x {
                    q - 1
                } else {
                    q
                }));
            }
            if x == i32::MIN && y == -1 {
                return Err(overflow("-2147483648 \\div -1".into()));
            }
            let q = x / y;
            Value::Int(if ((x < 0 && y > 0) || (x > 0 && y < 0)) && q * y != x {
                q - 1
            } else {
                q
            })
        }
        Mod => {
            let (x, y) = (mh_int(&a[0])?, mh_int(&a[1])?);
            if y <= 0 {
                return Err(EvalError::code(
                    ec::TLC_MODULE_ARGUMENT_ERROR,
                    vec![
                        "second".into(),
                        "%".into(),
                        "positive number".into(),
                        y.to_string(),
                    ],
                ));
            }
            let r = x % y;
            Value::Int(if r < 0 { r + y } else { r })
        }
        Exp => {
            let (x, y) = (mh_int(&a[0])?, mh_int(&a[1])?);
            if y < 0 {
                return Err(EvalError::code(
                    ec::TLC_MODULE_ARGUMENT_ERROR,
                    vec![
                        "second".into(),
                        "^".into(),
                        "natural number".into(),
                        y.to_string(),
                    ],
                ));
            }
            if y == 0 {
                if x == 0 {
                    return Err(EvalError::code(ec::TLC_MODULE_NULL_POWER_NULL, vec![]));
                }
                return Ok(Value::Int(1));
            }
            let mut r: i64 = x as i64;
            for _ in 1..y {
                r *= x as i64;
                if r < i32::MIN as i64 || r > i32::MAX as i64 {
                    return Err(overflow(format!("{}^{}", x, y)));
                }
            }
            Value::Int(r as i32)
        }
        DotDot => Value::Interval(mh_int(&a[0])?, mh_int(&a[1])?),
        RealDiv => return Err(gen_err("TLC does not support real division")),
        // ----------------------------------------------------------- Sequences
        Seq => Value::lazy(LazySet::Seq(a[0].clone())),
        Len => {
            if let Value::Str(s) = &a[0] {
                return Ok(Value::Int(utf16(s.as_str()).len() as i32));
            }
            match to_tuple(&a[0])? {
                Some(s) => Value::Int(s.len() as i32),
                None => return Err(one_arg_err("Len", "sequence", &a[0])),
            }
        }
        Concat => {
            if let Value::Str(s1) = &a[0] {
                let Value::Str(s2) = &a[1] else {
                    return Err(EvalError::code(
                        ec::TLC_MODULE_EVALUATING,
                        vec!["t \\o s".into(), "string".into(), ppr(&a[1])],
                    ));
                };
                return Ok(Value::str(&format!("{}{}", s1.as_str(), s2.as_str())));
            }
            let x = to_tuple(&a[0])?.ok_or_else(|| {
                EvalError::code(
                    ec::TLC_MODULE_EVALUATING,
                    vec!["s \\o t".into(), "sequence".into(), ppr(&a[0])],
                )
            })?;
            let y = to_tuple(&a[1])?.ok_or_else(|| {
                EvalError::code(
                    ec::TLC_MODULE_EVALUATING,
                    vec!["t \\o s".into(), "sequence".into(), ppr(&a[1])],
                )
            })?;
            let mut v = (*x).clone();
            v.extend(y.iter().cloned());
            Value::tuple(v)
        }
        Append => {
            let x = to_tuple(&a[0])?.ok_or_else(|| {
                EvalError::code(
                    ec::TLC_MODULE_EVALUATING,
                    vec!["Append(s, v)".into(), "sequence".into(), ppr(&a[0])],
                )
            })?;
            let mut v = Vec::with_capacity(x.len() + 1);
            v.extend(x.iter().cloned());
            v.push(a[1].clone());
            Value::tuple(v)
        }
        Head => {
            let x = to_tuple(&a[0])?.ok_or_else(|| one_arg_err("Head", "sequence", &a[0]))?;
            if x.is_empty() {
                return Err(EvalError::code(
                    ec::TLC_MODULE_APPLY_EMPTY_SEQ,
                    vec!["Head".into()],
                ));
            }
            x[0].clone()
        }
        Tail => {
            if let Value::Str(s) = &a[0] {
                let u = utf16(s.as_str());
                if u.is_empty() {
                    return Err(EvalError::code(
                        ec::TLC_MODULE_APPLY_EMPTY_SEQ,
                        vec!["Tail".into()],
                    ));
                }
                return Ok(Value::str(&String::from_utf16_lossy(&u[1..])));
            }
            let x = to_tuple(&a[0])?.ok_or_else(|| one_arg_err("Tail", "sequence", &a[0]))?;
            if x.is_empty() {
                return Err(EvalError::code(
                    ec::TLC_MODULE_APPLY_EMPTY_SEQ,
                    vec!["Tail".into()],
                ));
            }
            Value::tuple(x[1..].to_vec())
        }
        SubSeq => {
            let (s, str16) = match &a[0] {
                Value::Str(s) => (None, Some(utf16(s.as_str()))),
                v => (
                    Some(to_tuple(v)?.ok_or_else(|| arg_err("first", "SubSeq", "sequence", v))?),
                    None,
                ),
            };
            let m = match a[1] {
                Value::Int(i) => i,
                _ => return Err(arg_err("second", "SubSeq", "natural number", &a[1])),
            };
            let n = match a[2] {
                Value::Int(i) => i,
                _ => return Err(arg_err("third", "SubSeq", "natural number", &a[2])),
            };
            if m > n {
                return Ok(if str16.is_some() {
                    Value::str("")
                } else {
                    Value::tuple(vec![])
                });
            }
            let len = match &str16 {
                Some(u) => u.len() as i64,
                None => s.as_ref().unwrap().len() as i64,
            };
            if m < 1 || m as i64 > len {
                return Err(EvalError::code(
                    ec::TLC_MODULE_ARGUMENT_NOT_IN_DOMAIN,
                    vec![
                        "second".into(),
                        "SubSeq".into(),
                        "first".into(),
                        ppr(&a[0]),
                        ppr(&a[1]),
                    ],
                ));
            }
            if n < 1 || n as i64 > len {
                return Err(EvalError::code(
                    ec::TLC_MODULE_ARGUMENT_NOT_IN_DOMAIN,
                    vec![
                        "third".into(),
                        "SubSeq".into(),
                        "first".into(),
                        ppr(&a[0]),
                        ppr(&a[2]),
                    ],
                ));
            }
            match str16 {
                Some(u) => Value::str(&String::from_utf16_lossy(&u[(m - 1) as usize..n as usize])),
                None => Value::tuple(s.unwrap()[(m - 1) as usize..n as usize].to_vec()),
            }
        }
        // FiniteSetsExt.foldSet: op(e, acc) over the set's elements in order.
        FoldSet => {
            let f = match &a[0] {
                Value::Op(o) => o.clone(),
                v => return Err(arg_err("first", "FoldSet", "operator", v)),
            };
            let mut acc = a[1].clone();
            for e in a[2].elements()? {
                acc = f.call(&[e, acc])?;
            }
            acc
        }
        SelectSeq => {
            let s =
                to_tuple(&a[0])?.ok_or_else(|| arg_err("first", "SelectSeq", "sequence", &a[0]))?;
            if s.is_empty() {
                return Ok(Value::tuple(vec![]));
            }
            let f = match &a[1] {
                Value::Op(o) => o.clone(),
                v => return Err(arg_err("second", "SelectSeq", "operator", v)),
            };
            let mut out = vec![];
            // new ValueVec()
            let lim = vv_limit(VV_DEFAULT);
            for x in s.iter() {
                match f.call(std::slice::from_ref(x))? {
                    Value::Bool(true) => vv_push(&mut out, x.clone(), lim)?,
                    Value::Bool(false) => {}
                    _ => {
                        return Err(arg_err(
                            "second",
                            "SelectSeq",
                            "boolean-valued operator",
                            &a[1],
                        ))
                    }
                }
            }
            Value::tuple(out)
        }
        // ---------------------------------------------------------- FiniteSets
        IsFiniteSet => Value::Bool(a[0].is_finite_set()?),
        Cardinality => {
            if !a[0].is_enumerable() {
                return Err(EvalError::code(
                    ec::TLC_MODULE_COMPUTING_CARDINALITY,
                    vec![ppr(&a[0])],
                ));
            }
            if crate::coverage::on() {
                crate::covcost::size(&a[0]);
            }
            Value::Int(a[0].set_size()? as i32)
        }
        // ----------------------------------------------------------------- TLC
        // TLC.Print/PrintT print a deep-normalized copy (records in intern order).
        Print => {
            a[0].check_to_string()?;
            a[1].check_to_string()?;
            let n = |v: &Value| v.deep_normalize().unwrap_or_else(|_| v.clone());
            let line = format!("{}  {}", ppr(&n(&a[0])), ppr(&n(&a[1])));
            if !tlc_output(|| format!("{}\n", line)) {
                crate::mp::println(&line);
            }
            a[1].clone()
        }
        PrintT => {
            a[0].check_to_string()?;
            let v = a[0].deep_normalize().unwrap_or_else(|_| a[0].clone());
            // With TLC.OUTPUT set, Java writes `Values.ppr(v.toString("\n"))`,
            // which `mypp` leaves unformatted (the trailing newline is not
            // consumed by the parse).
            if !tlc_output(|| format!("{}\n", v)) {
                crate::mp::println(&ppr(&v));
            }
            TRUE
        }
        Assert | AssertError => unreachable!(),
        // Lazy @Evaluation overrides (see eval.rs); only reached when passed
        // as an operator argument.
        TLCDefer => TRUE,
        PickSuccessor | TLCEvalDefinition => {
            return Err(gen_err(format!(
                "TLCExt!{} cannot be used as an operator argument.",
                b.name()
            )))
        }
        JavaTime => {
            let secs = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_secs();
            Value::Int((secs as i64 as i32) & 0x7fffffff)
        }
        TLCGet => match &a[0] {
            // TLCGetEval: "level" is s0.getLevel(). Under a prime, s0 is the
            // successor, whose level is one more (TLCState.setPredecessor);
            // in the initial predicate and constant expressions it is 0.
            Value::Str(k)
                if k.as_str() == "level"
                    && ctx.primed
                    && matches!(ctx.s1, crate::eval::StateView::None) =>
            {
                match tlc_get(&a[0])? {
                    Value::Int(l) if l > 0 => Value::Int(
                        l.checked_add(1)
                            .ok_or_else(|| overflow((l as i64 + 1).to_string()))?,
                    ),
                    v => v,
                }
            }
            _ => tlc_get(&a[0])?,
        },
        TLCSet => tlc_set(&a[0], &a[1])?,
        ColonGt => make_fcn_ordered(vec![a[0].clone()], vec![a[1].clone()])?,
        AtAt => {
            let f = to_fcn(&a[0])?.ok_or_else(|| arg_err("first", "@@", "function", &a[0]))?;
            let g = to_fcn(&a[1])?.ok_or_else(|| arg_err("second", "@@", "function", &a[1]))?;
            let (mut d, mut v) = f;
            let len1 = d.len();
            // TLC.combineFcn: dom and vals are `new ValueVec()`s.
            let lim = vv_limit(VV_DEFAULT);
            if len1 > lim {
                return Err(too_many_elements());
            }
            let ord = if len1 >= 16 && !g.0.is_empty() {
                sorted_index(&d[..len1])
            } else {
                None
            };
            for (k, x) in g.0.into_iter().zip(g.1) {
                if find_key(&d[..len1], ord.as_deref(), &k)?.is_none() {
                    vv_push(&mut d, k, lim)?;
                    v.push(x);
                }
            }
            make_fcn_ordered(d, v)?
        }
        Permutations => {
            let s = to_set_enum(&a[0])?
                .ok_or_else(|| wrong_value("Permutations", "a finite set", &a[0]))?;
            let n = s.len();
            if n == 0 {
                return Ok(Value::set_sorted(vec![Value::tuple(vec![])]));
            }
            let mut out = vec![];
            let mut idx: Vec<usize> = (0..n).collect();
            permute(&mut idx, 0, &mut |p| {
                out.push(make_fcn_sorted_domain(
                    s.clone(),
                    p.iter().map(|&i| s[i].clone()).collect(),
                ));
            });
            Value::set_from(out)?
        }
        SortSeq => {
            let s = to_tuple(&a[0])?
                .ok_or_else(|| arg_err("first", "SortSeq", "natural number", &a[0]))?;
            let f = match &a[1] {
                Value::Op(o) => o.clone(),
                v => return Err(arg_err("second", "SortSeq", "operator", v)),
            };
            let len = s.len();
            if len == 0 {
                return Ok(Value::Tuple(s));
            }
            let cmp = |x: &Value, y: &Value| -> VResult<bool> {
                let r = f.call(&[x.clone(), y.clone()])?;
                bool_of(&r).ok_or_else(|| arg_err("second", "SortSeq", "boolean function", &r))
            };
            // TLC.SortSeq: insertion sort.
            let mut ne: Vec<Value> = vec![s[0].clone()];
            for i in 1..len {
                let x = s[i].clone();
                let mut j = i;
                ne.push(x.clone());
                while cmp(&x, &ne[j - 1])? {
                    ne[j] = ne[j - 1].clone();
                    j -= 1;
                    if j == 0 {
                        break;
                    }
                }
                ne[j] = x;
            }
            Value::tuple(ne)
        }
        RandomElement => random_element(&a[0])?,
        Any => CONST_ANY.clone(),
        ToString => {
            a[0].check_to_string()?;
            Value::str(&a[0].to_string())
        }
        // TLCEval.convert: toSetEnum, else toFcnRcd, else the value.
        TLCEval | TLCEvalCtx => {
            let r = match &a[0] {
                // toSetEnum() does not force normalization: keep values whose elements
                // are not comparable (e.g. {1, "a"}) as they are.
                v @ Value::Lazy(_) if v.is_enumerable() => match v.to_set_vec() {
                    Ok(e) => Value::Set(e),
                    Err(_) => v.clone(),
                },
                v @ Value::FcnLambda(_) => v.to_explicit_fcn()?,
                v => v.clone(),
            };
            if crate::coverage::on() {
                crate::covcost::tlc_eval(&a[0], &r);
            }
            r
        }
        // ---------------------------------------------------------------- TLCExt
        AssertEq => {
            // Not a Java override; kept for callers that still map it.
            if !a[0].equals(&a[1])? {
                crate::mp::println("\"Assertion failed\"");
                crate::mp::println(&ppr(&a[0]));
                crate::mp::println(&ppr(&a[1]));
                FALSE
            } else {
                TRUE
            }
        }
        TLCModelValue => match &a[0] {
            Value::Str(s) => Value::Model(crate::value::Mv::try_new(s.as_str())?),
            v => return Err(one_arg_err("ModelValue", "string", v)),
        },
        TLCNoOp => a[0].clone(),
        // Evaluated lazily (eval::tlc_cache); reached only with evaluated
        // arguments, e.g. through an operator argument.
        TLCCache => a[0].clone(),
        TLCFP => {
            let fp = crate::fp64::Fp64::new(FP_INDEX.load(AtOrd::Relaxed));
            Value::Int(a[0].fingerprint(&fp, fp.new_fp())? as i32)
        }
        ToJson => crate::json::to_json(&a[0])?,
        ToJsonArray => crate::json::to_json_array(&a[0])?,
        ToJsonObject => crate::json::to_json_object(&a[0])?,
        JsonSerialize => crate::json::serialize(&a[0], &a[1])?,
        NdJsonSerialize => crate::json::nd_serialize(&a[0], &a[1])?,
        JsonDeserialize => crate::json::deserialize(&a[0])?,
        NdJsonDeserialize => crate::json::nd_deserialize(&a[0])?,
        Warshall => crate::json::warshall(&a[0])?,
        CounterExample => crate::ce::current(),
        ToTrace => crate::ce::to_trace(&a[0])?,
        TLCTraceState => match &ctx.s0 {
            crate::eval::StateView::Full(st) => crate::ce::state_record(ctx.spec, st),
            crate::eval::StateView::Partial(st) => Value::record(
                ctx.spec
                    .vars
                    .iter()
                    .zip(st.iter())
                    .filter_map(|(n, v)| v.as_ref().map(|v| (*n, v.clone())))
                    .collect(),
            ),
            crate::eval::StateView::None => Value::record(vec![]),
        },
        TLCTraceSerialize => {
            // _TLCTrace.ioSerialize: fingerPrint (normalizes), then write gzipped.
            let path = match &a[1] {
                Value::Str(s) => s.as_str().to_string(),
                v => {
                    return Err(gen_err(format!(
                        "Cannot cast {} to tlc2.value.impl.StringValue",
                        v.java_class_name()
                    )))
                }
            };
            let fp = crate::fp64::Fp64::new(FP_INDEX.load(AtOrd::Relaxed));
            a[0].fingerprint(&fp, fp.new_fp())?;
            let v = a[0].deep_normalize()?;
            let io = |e: std::io::Error| gen_err(format!("java.io.IOException: {}", e));
            let mut out = crate::vos::ValueOutputStream::with_compress(&path, true).map_err(io)?;
            out.write_value(&v).map_err(io)?;
            out.close().map_err(io)?;
            TRUE
        }
        TLCTraceDeserialize => {
            let path = match &a[0] {
                Value::Str(s) => s.as_str().to_string(),
                v => {
                    return Err(gen_err(format!(
                        "Cannot cast {} to tlc2.value.impl.StringValue",
                        v.java_class_name()
                    )))
                }
            };
            if !std::path::Path::new(&path).exists() {
                // RecordValue.EmptyRcd: the file does not exist (-dumpTrace without -loadTrace).
                Value::record(vec![])
            } else {
                let io = |e: std::io::Error| gen_err(format!("java.io.IOException: {}", e));
                let mut vis =
                    crate::vos::ValueInputStream::with_compress(&path, true).map_err(io)?;
                // vis.read(UniqueString.internTbl.toMap()) is readExternal().
                vis.read_external().map_err(io)?
            }
        }
        // IOUtils.ioDeserialize: `new ValueInputStream(new File(path),
        // compressed).read(UniqueString.internTbl.toMap())`.
        IODeserialize => {
            let path = match &a[0] {
                Value::Str(s) => s.as_str().to_string(),
                v => {
                    return Err(gen_err(format!(
                        "Cannot cast {} to tlc2.value.impl.StringValue",
                        v.java_class_name()
                    )))
                }
            };
            let compressed = match &a[1] {
                Value::Bool(b) => *b,
                v => {
                    return Err(gen_err(format!(
                        "Cannot cast {} to tlc2.value.impl.BoolValue",
                        v.java_class_name()
                    )))
                }
            };
            // FileInputStream: "<path> (<reason>)"; GZIPInputStream and the
            // reads: the exception's message.
            let raw = std::fs::read(&path).map_err(|e| crate::json::file_err(&path, &e))?;
            let msg = |e: std::io::Error| gen_err(e.to_string());
            let mut vis = crate::vos::ValueInputStream::from_bytes(raw, compressed).map_err(msg)?;
            vis.read_external().map_err(msg)?
        }
        // Reached only through an operator argument (no fallback call).
        IOSerialize | ReplaceFirstSubSeq => {
            return Err(gen_err(format!("{} is not supported", b.name())));
        }
        Trace => match crate::simulate::sim_trace(ctx) {
            Some(r) => r?,
            None => crate::checker::trace_value(ctx)?,
        },
        TLCGetOrDefault => match &a[0] {
            Value::Int(i) if *i >= 0 => get_register(*i).unwrap_or_else(|| a[1].clone()),
            Value::Int(_) => a[1].clone(),
            Value::Str(s) if s.as_str().starts_with("s:") => {
                get_named_register(s.as_str()).unwrap_or_else(|| a[1].clone())
            }
            _ => a[1].clone(),
        },
        // ------------------------------------------------------------------ Bags
        EmptyBag => CONST_EMPTY_BAG.clone(),
        IsABag => Value::Bool(match to_fcn(&a[0])? {
            Some((_, v)) => v.iter().all(|x| matches!(x, Value::Int(i) if *i > 0)),
            None => false,
        }),
        BagCardinality => {
            let (_, v) = to_fcn(&a[0])?.ok_or_else(|| {
                wrong_value("BagCardinality", "a function with a finite domain", &a[0])
            })?;
            let mut n: i32 = 0;
            for x in v {
                match x {
                    Value::Int(c) if c > 0 => n = add_counts(n, c)?,
                    _ => return Err(wrong_value("BagCardinality", "a bag", &a[0])),
                }
            }
            Value::Int(n)
        }
        BagIn | CopiesIn => {
            let found_val: Option<Value> = match &a[1] {
                Value::Fcn(f) => match &f.domain {
                    FcnDomain::Interval(lo, hi) => match a[0] {
                        Value::Int(k) if k >= *lo && k <= *hi => {
                            Some(f.values[(k as i64 - *lo as i64) as usize].clone())
                        }
                        _ => None,
                    },
                    FcnDomain::Values(d) => match bsearch_sorted(d, &a[0]) {
                        Ok(Some(i)) => Some(f.values[i].clone()),
                        Ok(None) => None,
                        Err(()) => {
                            let mut found = None;
                            for (k, x) in d.iter().zip(f.values.iter()) {
                                if a[0].equals(k)? {
                                    found = Some(x.clone());
                                    break;
                                }
                            }
                            found
                        }
                    },
                },
                Value::Tuple(t) => match a[0] {
                    Value::Int(k) if k >= 1 && (k as usize) <= t.len() => {
                        Some(t[k as usize - 1].clone())
                    }
                    _ => None,
                },
                Value::Record(r) => match &a[0] {
                    Value::Str(s) => r
                        .names
                        .iter()
                        .position(|n| n == s)
                        .map(|i| r.values[i].clone()),
                    _ => None,
                },
                _ => {
                    let (d, v) = to_fcn(&a[1])?.ok_or_else(|| npe("values", "fcn"))?;
                    let mut found = None;
                    for (k, x) in d.iter().zip(v.iter()) {
                        if a[0].equals(k)? {
                            found = Some(x.clone());
                            break;
                        }
                    }
                    found
                }
            };
            if let Some(x) = found_val {
                return match x {
                    Value::Int(c) => Ok(if b == BagIn { Value::Bool(c > 0) } else { x }),
                    _ => Err(arg_err("second", b.name(), "bag", &a[1])),
                };
            }
            if b == BagIn {
                FALSE
            } else {
                Value::Int(0)
            }
        }
        BagCup => {
            let is_bag = |f: &Option<(Vec<Value>, Vec<Value>)>| match f {
                Some((_, v)) => Ok(v.iter().all(|x| matches!(x, Value::Int(i) if *i > 0))),
                None => Err(npe("values", "fcn")),
            };
            let f1 = to_fcn(&a[0])?;
            let f2 = to_fcn(&a[1])?;
            if !is_bag(&f1)? {
                return Err(arg_err("first", "(+)", "bag", &a[0]));
            }
            if !is_bag(&f2)? {
                return Err(arg_err("second", "(+)", "bag", &a[1]));
            }
            let (d1, v1) = f1.unwrap();
            let (d2, v2) = f2.unwrap();
            let len1 = d1.len();
            let ord1 = if len1 >= 16 && !d2.is_empty() {
                sorted_index(&d1)
            } else {
                None
            };
            let mut d = d1;
            let mut v = v1;
            for (k, x) in d2.into_iter().zip(v2) {
                if let Some(j) = find_key(&d[..len1], ord1.as_deref(), &k)? {
                    v[j] = Value::Int(add_counts(cast_int(&v[j])?, cast_int(&x)?)?);
                } else {
                    d.push(k);
                    v.push(x);
                }
            }
            make_fcn(d, v)?
        }
        BagDiff => {
            let (d1, v1) = to_fcn(&a[0])?.ok_or_else(|| arg_err("first", "(-)", "bag", &a[0]))?;
            let (d2, v2) = to_fcn(&a[1])?.ok_or_else(|| arg_err("second", "(-)", "bag", &a[1]))?;
            let ord2 = if d2.len() >= 16 && !d1.is_empty() {
                sorted_index(&d2)
            } else {
                None
            };
            let mut d = vec![];
            let mut v = vec![];
            for (k, x) in d1.into_iter().zip(v1) {
                let mut n = cast_int(&x)?;
                if let Some(j) = find_key(&d2, ord2.as_deref(), &k)? {
                    n = n.wrapping_sub(cast_int(&v2[j])?);
                }
                if n > 0 {
                    d.push(k);
                    v.push(Value::Int(n));
                }
            }
            make_fcn(d, v)?
        }
        BagUnion => {
            let s = to_set_enum(&a[0])?
                .ok_or_else(|| wrong_value("BagUnion", "a finite enumerable set", &a[0]))?;
            if s.is_empty() {
                return Ok(Value::tuple(vec![]));
            }
            if s.len() == 1 {
                return Ok(s[0].clone());
            }
            let bag_union1 = || EvalError::code(ec::TLC_MODULE_BAG_UNION1, vec![ppr(&a[0])]);
            // dVec and vVec are `new ValueVec()`s.
            let lim = vv_limit(VV_DEFAULT);
            let mut pairs: Vec<(Value, Value)> = vec![];
            for (bi, e) in s.iter().enumerate() {
                let (d2, v2) = to_fcn(e)?.ok_or_else(bag_union1)?;
                if bi == 0 && d2.len() > lim {
                    return Err(too_many_elements());
                }
                pairs.extend(d2.into_iter().zip(v2));
            }
            if pairs.len() >= 16 {
                let mut order: Vec<usize> = (0..pairs.len()).collect();
                let mut comparable = true;
                order.sort_by(|&i, &j| match pairs[i].0.cmp_tlc(&pairs[j].0) {
                    Ok(o) => o,
                    Err(_) => {
                        comparable = false;
                        std::cmp::Ordering::Equal
                    }
                });
                if comparable {
                    let mut d: Vec<Value> = vec![];
                    let mut v: Vec<Value> = vec![];
                    for idx in order {
                        let (k, x) = &pairs[idx];
                        if let Some(last) = d.last() {
                            if last.equals(k)? {
                                let last_v = v.last_mut().unwrap();
                                *last_v = Value::Int(add_counts(cast_int(last_v)?, cast_int(x)?)?);
                                continue;
                            }
                        }
                        vv_push(&mut d, k.clone(), lim)?;
                        v.push(x.clone());
                    }
                    return Ok(if d.is_empty() {
                        Value::Fcn(VArc::new(Fcn {
                            domain: FcnDomain::Interval(1, 0),
                            values: vec![],
                        }))
                    } else {
                        make_fcn_sorted_domain(VArc::new(d), v)
                    });
                }
            }
            let mut d: Vec<Value> = vec![];
            let mut v: Vec<Value> = vec![];
            for (k, x) in pairs {
                let mut found = false;
                for j in 0..d.len() {
                    if k.equals(&d[j])? {
                        v[j] = Value::Int(add_counts(cast_int(&v[j])?, cast_int(&x)?)?);
                        found = true;
                        break;
                    }
                }
                if !found {
                    vv_push(&mut d, k, lim)?;
                    v.push(x);
                }
            }
            make_fcn(d, v)?
        }
        SqSubseteq => {
            let (d1, v1) = to_fcn(&a[0])?.ok_or_else(|| {
                wrong_value("\\sqsubseteq", "a function with a finite domain", &a[0])
            })?;
            let (d2, v2) = to_fcn(&a[1])?.ok_or_else(|| {
                wrong_value("\\sqsubseteq", "a function with a finite domain", &a[1])
            })?;
            let ord2 = if d2.len() >= 16 && !d1.is_empty() {
                sorted_index(&d2)
            } else {
                None
            };
            for (k, x) in d1.iter().zip(v1.iter()) {
                let mut n = cast_int(x)?;
                if let Some(j) = find_key(&d2, ord2.as_deref(), k)? {
                    n = n.wrapping_sub(cast_int(&v2[j])?);
                }
                if n > 0 {
                    return Ok(FALSE);
                }
            }
            TRUE
        }
        BagOfAll => {
            let f = match &a[0] {
                Value::Op(o) => o.clone(),
                v => return Err(arg_err_an("first", "BagOfAll", "operator", v)),
            };
            let (d, v) = to_fcn(&a[1])?.ok_or_else(|| {
                arg_err("second", "BagOfAll", "function with a finite domain", &a[1])
            })?;
            // dVec and vVec are `new ValueVec()`s.
            let lim = vv_limit(VV_DEFAULT);
            let mut pairs: Vec<(Value, Value)> = Vec::with_capacity(d.len());
            for (k, x) in d.iter().zip(v.into_iter()) {
                let val = f.call(std::slice::from_ref(k))?;
                pairs.push((val, x));
            }
            if pairs.len() >= 16 {
                let mut order: Vec<usize> = (0..pairs.len()).collect();
                let mut comparable = true;
                order.sort_by(|&i, &j| match pairs[i].0.cmp_tlc(&pairs[j].0) {
                    Ok(o) => o,
                    Err(_) => {
                        comparable = false;
                        std::cmp::Ordering::Equal
                    }
                });
                if comparable {
                    let mut dd: Vec<Value> = vec![];
                    let mut vv: Vec<Value> = vec![];
                    for idx in order {
                        let (k, x) = &pairs[idx];
                        if let Some(last) = dd.last() {
                            if last.equals(k)? {
                                let last_v = vv.last_mut().unwrap();
                                *last_v = Value::Int(add_counts(cast_int(last_v)?, cast_int(x)?)?);
                                continue;
                            }
                        }
                        vv_push(&mut dd, k.clone(), lim)?;
                        vv.push(x.clone());
                    }
                    return Ok(if dd.is_empty() {
                        Value::Fcn(VArc::new(Fcn {
                            domain: FcnDomain::Interval(1, 0),
                            values: vec![],
                        }))
                    } else {
                        make_fcn_sorted_domain(VArc::new(dd), vv)
                    });
                }
            }
            let mut dd: Vec<Value> = vec![];
            let mut vv: Vec<Value> = vec![];
            for (val, x) in pairs {
                let mut found = false;
                for j in 0..dd.len() {
                    if val.equals(&dd[j])? {
                        vv[j] = Value::Int(add_counts(cast_int(&vv[j])?, cast_int(&x)?)?);
                        found = true;
                        break;
                    }
                }
                if !found {
                    vv_push(&mut dd, val, lim)?;
                    vv.push(x);
                }
            }
            make_fcn(dd, vv)?
        }
        BagToSet => {
            to_fcn(&a[0])?
                .ok_or_else(|| wrong_value("BagToSet", "a function with a finite domain", &a[0]))?;
            a[0].domain()?
        }
        SetToBag => {
            let s = to_set_enum(&a[0])?
                .ok_or_else(|| wrong_value("BagToSet", "a function with a finite domain", &a[0]))?;
            let ones = vec![Value::Int(1); s.len()];
            make_fcn_sorted_domain(s, ones)
        }
        SubBag => return Err(gen_err("SubBag is not implemented.")),
        // --------------------------------------------------------- Randomization
        RandomSubset => {
            let k = match a[0] {
                Value::Int(k) => k,
                _ => {
                    return Err(arg_err(
                        "first",
                        "RandomSubset",
                        "nonnegative integer",
                        &a[0],
                    ))
                }
            };
            if !a[1].is_enumerable() || !a[1].is_finite_set()? {
                return Err(arg_err("second", "RandomSubset", "a finite set", &a[1]));
            }
            if k < 0 {
                // new ValueVec(k): NegativeArraySizeException
                return Err(gen_err(k.to_string()));
            }
            match &a[1] {
                Value::Interval(lo, _) => {
                    let n = a[1].set_size()? as i32;
                    let v = random_indices(k, n)
                        .into_iter()
                        .map(|i| Value::Int(lo + i))
                        .collect();
                    Value::set_from(v)?
                }
                s => {
                    if let Some(v) = random_subset_product(k, s)? {
                        v
                    } else {
                        let elems = s.to_set_vec()?;
                        let v = random_indices(k, elems.len() as i32)
                            .into_iter()
                            .map(|i| elems[i as usize].clone())
                            .collect();
                        Value::set_from(v)?
                    }
                }
            }
        }
        // tlc2.overrides.FiniteSetsExt.kSubset
        KSubset => {
            let k = match a[0] {
                Value::Int(k) => k,
                _ => return Err(arg_err("first", "kSubset", "natural number", &a[0])),
            };
            if !a[1].is_set() {
                return Err(arg_err("second", "kSubset", "set", &a[1]));
            }
            Value::lazy(LazySet::KSubset(k, a[1].clone()))
        }
        // tlc2.overrides.Graphs (AbstractGraphs)
        AreConnectedIn => {
            let g = to_graph("AreConnectedIn", "third", &a[2])?;
            let nodes = graph_set(&g, "node")?;
            if index_of(&nodes, &a[0])?.is_none() || index_of(&nodes, &a[1])?.is_none() {
                return Ok(Value::Bool(false));
            }
            if a[0].equals(&a[1])? {
                return Ok(Value::Bool(true));
            }
            let adj = graph_adjacency(&g, &nodes, false)?;
            let r = graph_reachable(&a[0], &adj)?;
            Value::Bool(index_of(&r, &a[1])?.is_some())
        }
        IsStronglyConnected => {
            let g = to_graph("IsStronglyConnected", "first", &a[0])?;
            let nodes = graph_set(&g, "node")?;
            let Some(first) = nodes.first() else {
                return Ok(Value::Bool(true));
            };
            let n = nodes.len();
            for transpose in [false, true] {
                let adj = graph_adjacency(&g, &nodes, transpose)?;
                if graph_reachable(first, &adj)?.len() != n {
                    return Ok(Value::Bool(false));
                }
            }
            Value::Bool(true)
        }
        RandomSetOfSubsets | RandomSubsetSet => {
            let op = if b == RandomSetOfSubsets {
                "RandomSetOfSubsets"
            } else {
                "RandomSubsetSetProbability"
            };
            let picks = match a[0] {
                Value::Int(k) if k >= 0 => k,
                _ => return Err(arg_err("first", op, "nonnegative integer", &a[0])),
            };
            let mut prob = 0f64;
            let mut n = 0;
            if b == RandomSetOfSubsets {
                n = match a[1] {
                    Value::Int(k) if k >= 0 => k,
                    _ => return Err(arg_err("second", op, "nonnegative integer", &a[1])),
                };
            } else {
                let Value::Str(s) = &a[1] else {
                    return Err(arg_err(
                        "second",
                        op,
                        "string literal representing a probability",
                        &a[1],
                    ));
                };
                prob = match s.as_str().trim().parse::<f64>() {
                    Ok(p) if (0.0..=1.0).contains(&p) => p,
                    _ => {
                        return Err(arg_err(
                            "second",
                            op,
                            "string literal does not represent a parsable probability",
                            &a[1],
                        ))
                    }
                };
            }
            if !a[2].is_enumerable() || !a[2].is_finite_set()? {
                return Err(arg_err("third", op, "finite set", &a[2]));
            }
            let size = a[2].set_size()? as i32;
            let bits = 32 - (picks as u32).leading_zeros() as i32;
            if bits > size && picks > (1i32.wrapping_shl(size as u32)) {
                return Err(EvalError::code(
                    ec::TLC_MODULE_ARGUMENT_ERROR,
                    vec![
                        "first".into(),
                        op.into(),
                        format!(
                            "nonnegative integer that is smaller than the subset's size of 2^{}",
                            size
                        ),
                        picks.to_string(),
                    ],
                ));
            }
            if b == RandomSetOfSubsets {
                if size < n {
                    return Err(arg_err(
                        "second",
                        op,
                        "nonnegative integer in range 0..Cardinality(S)",
                        &a[1],
                    ));
                }
                prob = n as f64 / size as f64;
            }
            // SubsetValue.CoinTossingSubsetEnumerator
            let elems = a[2].to_set_vec()?;
            let mut out = vec![];
            with_rng(|r| {
                for _ in 0..picks {
                    let mut v = vec![];
                    for e in elems.iter() {
                        if r.next_double() < prob {
                            v.push(e.clone());
                        }
                    }
                    out.push(Value::set_sorted(v));
                }
            });
            Value::set_from(out)?
        }
        // User overrides (their errors are wrapped there).
        UserOp(_) | UserEval(_) | UserCallable(_) => {
            return crate::overrides::eval_user_values(ctx, b, a.to_vec())
        }
    })
}

/// `TLC.RandomElement`.
fn random_element(v: &Value) -> VResult<Value> {
    if let Value::Lazy(l) = v {
        match &**l {
            LazySet::SetOfFcns(d, r) => {
                let dom = to_set_enum(d)?
                    .ok_or_else(|| wrong_value("RandomElement", "a finite set", v))?;
                let mut vals = Vec::with_capacity(dom.len());
                for _ in 0..dom.len() {
                    vals.push(random_element(r)?);
                }
                return Ok(make_fcn_sorted_domain(dom, vals));
            }
            LazySet::SetOfRcds(names, sets) => {
                let mut pairs: Vec<(IStr, &Value)> =
                    names.iter().cloned().zip(sets.iter()).collect();
                pairs.sort_by_key(|a| a.0);
                let mut fields = vec![];
                for (n, s) in pairs {
                    fields.push((n, random_element(s)?));
                }
                return Ok(Value::record(fields));
            }
            LazySet::SetOfTuples(sets) => {
                let mut vals = vec![];
                for s in sets {
                    vals.push(random_element(s)?);
                }
                return Ok(Value::tuple(vals));
            }
            _ => {}
        }
    }
    if let Value::Interval(lo, hi) = v {
        let sz = if hi < lo {
            0
        } else {
            (*hi as i64 - *lo as i64 + 1) as i32
        };
        let idx = with_rng(|r| (r.next_double() * sz as f64).floor() as i32);
        if idx >= 0 && idx < sz {
            return Ok(Value::Int(lo + idx));
        }
        return Err(gen_err(format!(
            "Attempted to retrieve out-of-bounds element from the interval value {}.",
            ppr(v)
        )));
    }
    let s = to_set_enum(v)?.ok_or_else(|| wrong_value("RandomElement", "a finite set", v))?;
    let idx = with_rng(|r| (r.next_double() * s.len() as f64).floor() as usize);
    s.get(idx).cloned().ok_or_else(|| {
        gen_err(format!(
            "Index {} out of bounds for length {}",
            idx,
            s.len()
        ))
    })
}

fn permute(idx: &mut Vec<usize>, k: usize, f: &mut dyn FnMut(&[usize])) {
    if k == idx.len() {
        f(idx);
        return;
    }
    for i in k..idx.len() {
        idx.swap(k, i);
        permute(idx, k + 1, f);
        idx.swap(k, i);
    }
}

/// Distributed TLC (`TLCServer`, `TLCWorker`) and the REPL: TLC's
/// registers and statistics are unavailable (no `IdThread`,
/// `TLCGlobals.mainChecker` and `TLCGlobals.simulator` are null).
pub static DISTRIBUTED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn distributed() -> bool {
    DISTRIBUTED.load(AtOrd::Relaxed)
}

/// `TLCGetSet.TLCSet`.
/// `TLCGetSet.<clinit>` has run (its strings are interned).
static TLCGETSET_INIT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The first call of `TLCGet`/`TLCSet` initializes the `TLCGetSet` class
/// (whose fields intern their names) unless the model checker's config
/// record already did.
#[inline]
fn tlcgetset_clinit() {
    if !TLCGETSET_INIT.load(AtOrd::Relaxed) {
        tlcgetset_clinit_slow();
    }
}

#[cold]
fn tlcgetset_clinit_slow() {
    tla_front::intern::intern_all(tla_front::intern_java::TLCGETSET);
    TLCGETSET_INIT.store(true, AtOrd::Relaxed);
}

fn tlc_set(k: &Value, v: &Value) -> VResult<Value> {
    tlcgetset_clinit();
    if distributed() {
        match k {
            // `TLCGlobals.simulator.setAllValues(idx, val)` with a null
            // simulator: MethodValue reports the NullPointerException.
            Value::Int(i) if *i >= 0 => {
                return Err(EvalError::code(
                    ec::TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE,
                    vec![
                        java_sig(Bi::TLCSet, false).unwrap_or_default(),
                        "Cannot invoke \"tlc2.tool.Simulator.setAllValues(int, tlc2.value.IValue)\" because \"tlc2.TLCGlobals.simulator\" is null".into(),
                    ],
                ))
            }
            // Neither a worker thread, nor a checker or simulator to stop.
            Value::Str(s) if s.as_str() == "exit" || s.as_str().starts_with("s:") => {
                return Ok(TRUE)
            }
            _ => {}
        }
    }
    match k {
        Value::Int(i) if *i >= 0 => {
            set_register(*i as usize, v);
            return Ok(TRUE);
        }
        Value::Str(s) => {
            let s = s.as_str();
            if s == "exit" {
                if matches!(v, Value::Bool(true)) {
                    EXIT_REQUESTED.store(true, AtOrd::SeqCst);
                }
                return Ok(TRUE);
            } else if s == "pause" {
                return Ok(TRUE);
            } else if s.starts_with("s:") {
                set_named_register(s, v.clone());
                return Ok(TRUE);
            } else if let Some(p) = s.strip_prefix("-D") {
                std::env::set_var(p, v.to_string());
                return Ok(TRUE);
            }
        }
        _ => {}
    }
    Err(arg_err("first", "TLCSet", "nonnegative integer", k))
}

/// `TLCGetSet.TLCGetEval` (the parts that do not need the checker).
/// Mode-specific `TLCGet(string)` values (simulation / DFID install a hook
/// for "stats", "config", "diameter", ...); `None` falls through.
type ElemBuilder = Box<dyn Fn(Vec<Value>) -> Value>;

pub type TlcGetHook = fn(&str) -> Option<VResult<Value>>;
pub static TLCGET_HOOK: std::sync::RwLock<Option<TlcGetHook>> = std::sync::RwLock::new(None);

thread_local! {
    static CONST_DEFN_EVAL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Run `f` like `SpecProcessor.evalConstantDefn`, which evaluates in
/// `TLCState.Empty` (`EvalControl.Clear`): `TLCGet("level")` is that empty
/// state's level, 1 (TLCGetSet ignores the missing main checker for it).
pub fn with_const_defn_eval<R>(f: impl FnOnce() -> R) -> R {
    let old = CONST_DEFN_EVAL.with(|c| c.replace(true));
    let r = f();
    CONST_DEFN_EVAL.with(|c| c.set(old));
    r
}

/// Standard JVM system properties that are always defined
/// (`System.getProperty`), for `TLCGet("-D...")`.
fn jvm_property(name: &str) -> Option<&'static str> {
    Some(match name {
        "file.separator" => std::path::MAIN_SEPARATOR_STR,
        "path.separator" => {
            if cfg!(windows) {
                ";"
            } else {
                ":"
            }
        }
        "line.separator" => {
            if cfg!(windows) {
                "\r\n"
            } else {
                "\n"
            }
        }
        _ => return None,
    })
}

fn tlc_get(k: &Value) -> VResult<Value> {
    tlcgetset_clinit();
    if let Value::Str(s) = k {
        let hook = *TLCGET_HOOK.read().unwrap();
        if let Some(h) = hook {
            if let Some(r) = h(s.as_str()) {
                return r;
            }
        }
    }
    if let Value::Str(s) = k {
        if s.as_str() == "level" && CONST_DEFN_EVAL.with(|c| c.get()) {
            return Ok(Value::Int(1));
        }
    }
    let r = runtime();
    use std::sync::atomic::Ordering::Relaxed;
    let undefined = |s: String| EvalError::code(ec::TLC_MODULE_TLCGET_UNDEFINED, vec![s]);
    if distributed() {
        // TLCGetEval without an IdThread, mainChecker or simulator.
        match k {
            Value::Int(i) if *i >= 0 => return Err(undefined(i.to_string())),
            Value::Str(s)
                if matches!(
                    s.as_str(),
                    "diameter"
                        | "generated"
                        | "distinct"
                        | "queue"
                        | "stats"
                        | "config"
                        | "all"
                        | "all:named"
                ) || s.as_str().starts_with("s:") =>
            {
                return Err(undefined(s.to_string()))
            }
            Value::Str(s) if s.as_str() == "level" => {
                return i32::try_from(r.level.load(Relaxed))
                    .map(Value::Int)
                    .map_err(|_| overflow(r.level.load(Relaxed).to_string()))
            }
            _ => {}
        }
    }
    let to_int = |n: i64| -> VResult<Value> {
        i32::try_from(n)
            .map(Value::Int)
            .map_err(|_| overflow(n.to_string()))
    };
    match k {
        Value::Int(i) if *i >= 0 => get_register(*i).ok_or_else(|| undefined(i.to_string())),
        Value::Str(s)
            if !r.checker.load(Relaxed)
                && matches!(
                    s.as_str(),
                    "diameter" | "distinct" | "generated" | "queue" | "config" | "level"
                ) =>
        {
            Err(undefined(s.to_string()))
        }
        Value::Str(s) => match s.as_str() {
            "level" => to_int(r.level.load(Relaxed)),
            // TLCTrace.getLevelForReporting: at least 1.
            "diameter" => to_int(r.diameter.load(Relaxed).max(1)),
            // AbstractChecker.getStatistics
            "stats" => Ok(Value::record(vec![
                (
                    crate::value::intern("queue"),
                    to_int(r.queue.load(Relaxed))?,
                ),
                (
                    crate::value::intern("distinct"),
                    to_int(r.distinct.load(Relaxed))?,
                ),
                (
                    crate::value::intern("initial"),
                    to_int(INITIAL_STATES.load(Relaxed))?,
                ),
                (
                    crate::value::intern("generated"),
                    to_int(r.generated.load(Relaxed))?,
                ),
                (
                    crate::value::intern("diameter"),
                    to_int(r.diameter.load(Relaxed).max(1))?,
                ),
                (
                    crate::value::intern("duration"),
                    to_int(r.start.elapsed().as_secs() as i64)?,
                ),
                (
                    crate::value::intern("worker"),
                    Value::Int(worker_id().unwrap_or(0) as i32),
                ),
            ])),
            "distinct" => to_int(r.distinct.load(Relaxed)),
            "generated" => to_int(r.generated.load(Relaxed)),
            "queue" => to_int(r.queue.load(Relaxed)),
            "duration" => to_int(r.start.elapsed().as_secs() as i64),
            "config" => r
                .config
                .lock()
                .unwrap()
                .clone()
                .ok_or_else(|| undefined("config".into())),
            "spec" => {
                let f = r.spec_info_fn.lock().unwrap().clone();
                match f {
                    Some(f) => Ok(f()),
                    None => r
                        .spec_info
                        .lock()
                        .unwrap()
                        .clone()
                        .ok_or_else(|| undefined("spec".into())),
                }
            }
            "revision" => Ok(revision_value()),
            "all:named" => all_named_registers(),
            "all" => all_registers(),
            x if x.starts_with("s:") => {
                get_named_register(x).ok_or_else(|| undefined(x.to_string()))
            }
            x if x.starts_with("-D") => Ok(Value::str(
                &std::env::var(&x[2..])
                    .ok()
                    .or_else(|| jvm_property(&x[2..]).map(str::to_string))
                    .unwrap_or_else(|| x.to_string()),
            )),
            x => Err(undefined(x.to_string())),
        },
        _ => Err(one_arg_err("TLCGet", "nonnegative integer", k)),
    }
}

// ------------------------------------------------- tlc2.overrides.AbstractGraphs

/// A field of a record value (`RecordValue.select`, `null` if missing).
fn rcd_field(r: &Value, f: &str) -> Option<Value> {
    match r {
        Value::Record(r) => r
            .names
            .iter()
            .position(|n| n.as_str() == f)
            .map(|i| r.values[i].clone()),
        _ => None,
    }
}

/// `AbstractGraphs.toGraph`: the argument as a record with set-valued `node`
/// and `edge` fields (`toSetEnum() != null`).
fn to_graph(op: &str, pos: &str, v: &Value) -> VResult<Value> {
    let err = |what: &str| arg_err(pos, op, &format!("graph {}", what), v);
    let r = match v.to_rcd()? {
        Some(r @ Value::Record(_)) => r,
        _ => return Err(err("record with a node and an edge field")),
    };
    for (f, what) in [
        ("node", "record whose node field is a set"),
        ("edge", "record whose edge field is a set"),
    ] {
        match rcd_field(&r, f) {
            Some(x) if x.is_set() && x.is_enumerable() => {}
            _ => return Err(err(what)),
        }
    }
    Ok(r)
}

/// `AbstractGraphs.nodes` / `edges`: the normalized field set.
fn graph_set(g: &Value, field: &str) -> VResult<VArc<Vec<Value>>> {
    rcd_field(g, field)
        .expect("checked by to_graph")
        .to_set_vec()
}

/// Position of `v` in `xs` (Java `equals`).
fn index_of(xs: &[Value], v: &Value) -> VResult<Option<usize>> {
    for (i, x) in xs.iter().enumerate() {
        if x.equals(v)? {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

type Adjacency = Vec<(Value, Vec<Value>)>;

/// `AbstractGraphs.adjacency` with `Endpoints` TUPLE: the successors of each
/// node, for the edges `<<a, b>>` (other edges are ignored) between nodes.
fn graph_adjacency(g: &Value, nodes: &[Value], transpose: bool) -> VResult<Adjacency> {
    let mut adj: Adjacency = vec![];
    for e in graph_set(g, "edge")?.iter() {
        let Ok(Some(t)) = e.as_seq() else { continue };
        if t.len() != 2 {
            continue;
        }
        let (mut a, mut b) = (t[0].clone(), t[1].clone());
        if index_of(nodes, &a)?.is_none() || index_of(nodes, &b)?.is_none() {
            continue;
        }
        if transpose {
            std::mem::swap(&mut a, &mut b);
        }
        let mut found = None;
        for (i, (x, _)) in adj.iter().enumerate() {
            if x.equals(&a)? {
                found = Some(i);
                break;
            }
        }
        match found {
            Some(i) => adj[i].1.push(b),
            None => adj.push((a, vec![b])),
        }
    }
    Ok(adj)
}

/// `AbstractGraphs.reachable`: the nodes reachable from `start` (incl. itself).
fn graph_reachable(start: &Value, adj: &Adjacency) -> VResult<Vec<Value>> {
    let mut seen = vec![start.clone()];
    let mut i = 0;
    while i < seen.len() {
        let cur = seen[i].clone();
        i += 1;
        for (x, succs) in adj {
            if x.equals(&cur)? {
                for s in succs {
                    if index_of(&seen, s)?.is_none() {
                        seen.push(s.clone());
                    }
                }
                break;
            }
        }
    }
    Ok(seen)
}

/// `TLCGet("revision")`: this port has no build manifest, like a
/// development build of TLC (`TLCGlobals.Version` falls back to the current
/// time and the tag "development").
/// Initial states generated (`TLCGet("stats").initial`, model checking).
pub static INITIAL_STATES: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(0);

fn revision_value() -> Value {
    let d = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default();
    let secs = d.as_secs() as i64;
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    // civil_from_days (Howard Hinnant)
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + (month <= 2) as i64;
    let (h, mi, se) = (rem / 3600, rem % 3600 / 60, rem % 60);
    let k = crate::value::intern;
    Value::record(vec![
        (k("count"), Value::Int(0)),
        (k("timestamp"), Value::Int(secs as i32)),
        (
            k("date"),
            Value::str(&format!(
                "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}.{}Z",
                year,
                month,
                day,
                h,
                mi,
                se,
                d.subsec_millis()
            )),
        ),
        (k("tag"), Value::str("development")),
        (
            k("calver"),
            Value::str(&format!(
                "{:04}.{:02}.{:02}.{:02}{:02}{:02}",
                year, month, day, h, mi, se
            )),
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::intern;

    /// `\cap` of a set read by `readExternal` (whose writer listed the strings
    /// in an order that is not sorted under this process's intern tokens)
    /// with a locally built set keeps every common element.
    #[test]
    fn cap_of_external_set_with_stale_order() {
        let lo = Value::Str(intern("mod_cap_stale_lo"));
        let mid = Value::Str(intern("mod_cap_stale_mid"));
        let hi = Value::Str(intern("mod_cap_stale_hi"));
        let bytes =
            crate::vos::tests::norm_string_set_bytes("mod_cap_stale_hi", "mod_cap_stale_lo");
        let read = crate::vos::ValueInputStream::from_bytes(bytes, false)
            .unwrap()
            .read_external()
            .unwrap();
        let local = Value::set_from(vec![lo.clone(), mid, hi.clone()]).unwrap();
        let want = Value::set_from(vec![lo, hi]).unwrap();
        for (a, b) in [(&read, &local), (&local, &read)] {
            let got = if is_reducible(a) {
                reducible_filter(a, b, true).unwrap()
            } else {
                reducible_filter(b, a, true).unwrap()
            };
            assert!(got.equals(&want).unwrap(), "\\cap gave {:?}", got);
        }
    }
}

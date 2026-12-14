//! Built-in operators: TLA+ keyword operators plus TLC's Java overrides of
//! standard-module definitions (tlc2.module.*).

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Bi {
    // Keyword-level operators
    Boolean,
    StringSet,
    Subset,
    Union,
    Domain,
    Cup,
    Cap,
    SetMinus,
    Subseteq,
    // Naturals / Integers / Reals
    Plus,
    Minus,
    Times,
    Lt,
    Gt,
    Le,
    Ge,
    Div,
    Mod,
    Exp,
    DotDot,
    Nat,
    Int,
    Neg,
    Real,
    RealDiv,
    Infinity,
    // Sequences
    Seq,
    Len,
    Concat,
    Append,
    Head,
    Tail,
    SubSeq,
    SelectSeq,
    // FiniteSets
    IsFiniteSet,
    Cardinality,
    // TLC
    Print,
    PrintT,
    Assert,
    JavaTime,
    TLCGet,
    TLCSet,
    ColonGt,
    AtAt,
    Permutations,
    SortSeq,
    RandomElement,
    Any,
    ToString,
    TLCEval,
    /// TLCEval evaluated inside an INSTANCE (non-empty context: no constant caching).
    TLCEvalCtx,
    // TLCExt
    AssertEq,
    AssertError,
    TLCModelValue,
    TLCNoOp,
    TLCFP,
    TLCGetOrDefault,
    /// TLCExt!Trace (@Evaluation, minLevel = 1).
    Trace,
    /// TLCExt!TLCDefer (@Evaluation; argument evaluated lazily, if at all).
    TLCDefer,
    /// TLCExt!PickSuccessor (@Evaluation, interactive).
    PickSuccessor,
    /// TLCExt!TLCEvalDefinition (@Evaluation).
    TLCEvalDefinition,
    // Json
    ToJson,
    ToJsonArray,
    ToJsonObject,
    JsonSerialize,
    JsonDeserialize,
    NdJsonSerialize,
    NdJsonDeserialize,
    // TransitiveClosure (legacy override of a user module of that name)
    Warshall,
    /// TLCExt!TLCCache (@Evaluation `tlcEval2`, lazy arguments).
    TLCCache,
    // Bags
    EmptyBag,
    BagToSet,
    SetToBag,
    BagIn,
    BagCup,
    BagDiff,
    BagUnion,
    SqSubseteq,
    SubBag,
    BagOfAll,
    BagCardinality,
    CopiesIn,
    IsABag,
    // Randomization
    RandomSubset,
    RandomSetOfSubsets,
    RandomSubsetSet,
    // FiniteSetsExt (CommunityModules: tlc2.overrides.FiniteSetsExt)
    KSubset,
    // Graphs (CommunityModules: tlc2.overrides.Graphs)
    AreConnectedIn,
    IsStronglyConnected,
    // Added for -dumpTrace/-loadTrace and TLCExt!CounterExample (kept at the
    // end: the discriminants of the operators above stay unchanged).
    /// TLCExt!CounterExample (@Evaluation, minLevel = 1): the counterexample
    /// bound while a POSTCONDITION is checked (`ce.rs`).
    CounterExample,
    /// TLCExt!ToTrace (`TLCExt.lassoOrdinal`).
    ToTrace,
    /// `_TLCTrace!_TLCTraceSerialize` / `_TLCTraceDeserialize`
    /// (`tlc2.module._TLCTrace#ioSerialize`, `#ioDeserialize`).
    TLCTraceSerialize,
    TLCTraceDeserialize,
    /// `_TLCTrace!_TLCState` / `_JsonTrace!_TLCState` (@Evaluation, minLevel
    /// = 1): the current state as a record.
    TLCTraceState,
    /// IOUtils!Serialize (CommunityModules `tlc2.overrides.IOUtils#textSerialize`;
    /// only the "TXT" format).
    IOSerialize,
    /// IOUtils!IODeserialize (CommunityModules
    /// `tlc2.overrides.IOUtils#ioDeserialize`: a `.vos` file).
    IODeserialize,
    /// SequencesExt!ReplaceFirstSubSeq (CommunityModules override).
    ReplaceFirstSubSeq,
    /// FiniteSetsExt!FoldSet (`foldSet`: the set's elements in TLC order).
    FoldSet,
    /// A user override of a definition with a value-level operator
    /// (`@TLAPlusOperator`, or a method of a class named like the module):
    /// applied to its evaluated arguments (`MethodValue`). See `overrides.rs`.
    UserOp(UserRef),
    /// A user `@Evaluation` override (`EvaluatingValue`): lazy arguments.
    UserEval(UserRef),
    /// A user `@TLAPlusCallable` override (`CallableValue`).
    UserCallable(UserRef),
}

/// A user override in `Spec::user_ops` (index), with the arity and the
/// `minLevel` of the overridden definition so that levels and operator
/// references need no spec lookup.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct UserRef {
    pub idx: u32,
    pub arity: u16,
    pub level: u8,
}

impl Bi {
    /// Arity of the operator.
    pub fn arity(self) -> usize {
        use Bi::*;
        match self {
            UserOp(r) | UserEval(r) | UserCallable(r) => r.arity as usize,
            Boolean | StringSet | Nat | Int | Real | Infinity | JavaTime | Any | EmptyBag
            | Trace | CounterExample => 0,
            Subset | Union | Domain | Neg | Seq | Len | Head | Tail | IsFiniteSet | Cardinality
            | PrintT | TLCGet | Permutations | RandomElement | ToString | TLCEval | TLCEvalCtx
            | TLCModelValue | TLCNoOp | TLCFP | BagToSet | SetToBag | SubBag | BagCardinality
            | IsABag | BagUnion | RandomSubsetSet | TLCDefer | PickSuccessor
            | TLCEvalDefinition | ToJson | ToJsonArray | ToJsonObject | JsonDeserialize
            | NdJsonDeserialize | Warshall | IsStronglyConnected | ToTrace
            | TLCTraceDeserialize | TLCTraceState | IOSerialize | ReplaceFirstSubSeq => 1,
            SubSeq | RandomSetOfSubsets | AreConnectedIn | FoldSet => 3,
            _ => 2,
        }
    }

    /// Builtins whose arguments are evaluated lazily (or not at all) by
    /// `eval::eval_builtin_ir` (one bit test for all other operators).
    #[inline]
    pub fn lazy_args(self) -> bool {
        use Bi::*;
        matches!(
            self,
            Assert
                | AssertError
                | TLCDefer
                | PickSuccessor
                | TLCEvalDefinition
                | TLCCache
                | TLCEval
                | IOSerialize
                | ReplaceFirstSubSeq
                | UserEval(_)
                | UserCallable(_)
        )
    }

    /// The `minLevel` of a user override (Java's `getLevelBound` takes the
    /// maximum of the arguments' levels and `minLevel`).
    #[inline]
    pub fn user_level(self) -> Option<u8> {
        match self {
            Bi::UserOp(r) | Bi::UserEval(r) | Bi::UserCallable(r) => Some(r.level),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        use Bi::*;
        match self {
            Boolean => "BOOLEAN",
            StringSet => "STRING",
            Subset => "SUBSET",
            Union => "UNION",
            Domain => "DOMAIN",
            Cup => "\\union",
            Cap => "\\intersect",
            SetMinus => "\\",
            Subseteq => "\\subseteq",
            Plus => "+",
            Minus => "-",
            Times => "*",
            Lt => "<",
            Gt => ">",
            Le => "\\leq",
            Ge => "\\geq",
            Div => "\\div",
            Mod => "%",
            Exp => "^",
            DotDot => "..",
            Nat => "Nat",
            Int => "Int",
            Neg => "-.",
            Real => "Real",
            RealDiv => "/",
            Infinity => "Infinity",
            Seq => "Seq",
            Len => "Len",
            Concat => "\\o",
            Append => "Append",
            Head => "Head",
            Tail => "Tail",
            SubSeq => "SubSeq",
            SelectSeq => "SelectSeq",
            IsFiniteSet => "IsFiniteSet",
            Cardinality => "Cardinality",
            Print => "Print",
            PrintT => "PrintT",
            Assert => "Assert",
            JavaTime => "JavaTime",
            TLCGet => "TLCGet",
            TLCSet => "TLCSet",
            ColonGt => ":>",
            AtAt => "@@",
            Permutations => "Permutations",
            SortSeq => "SortSeq",
            RandomElement => "RandomElement",
            Any => "Any",
            ToString => "ToString",
            TLCEval | TLCEvalCtx => "TLCEval",
            AssertEq => "AssertEq",
            AssertError => "AssertError",
            TLCModelValue => "TLCModelValue",
            TLCNoOp => "TLCNoOp",
            TLCFP => "TLCFP",
            TLCGetOrDefault => "TLCGetOrDefault",
            Trace => "Trace",
            TLCDefer => "TLCDefer",
            PickSuccessor => "PickSuccessor",
            TLCEvalDefinition => "TLCEvalDefinition",
            CounterExample => "CounterExample",
            ToTrace => "ToTrace",
            TLCTraceSerialize => "_TLCTraceSerialize",
            TLCTraceDeserialize => "_TLCTraceDeserialize",
            TLCTraceState => "_TLCState",
            IOSerialize => "Serialize",
            IODeserialize => "IODeserialize",
            ReplaceFirstSubSeq => "ReplaceFirstSubSeq",
            ToJson => "ToJson",
            ToJsonArray => "ToJsonArray",
            ToJsonObject => "ToJsonObject",
            JsonSerialize => "JsonSerialize",
            JsonDeserialize => "JsonDeserialize",
            NdJsonSerialize => "ndJsonSerialize",
            NdJsonDeserialize => "ndJsonDeserialize",
            Warshall => "Warshall",
            TLCCache => "TLCCache",
            EmptyBag => "EmptyBag",
            BagToSet => "BagToSet",
            SetToBag => "SetToBag",
            BagIn => "BagIn",
            BagCup => "(+)",
            BagDiff => "(-)",
            BagUnion => "BagUnion",
            SqSubseteq => "\\sqsubseteq",
            SubBag => "SubBag",
            BagOfAll => "BagOfAll",
            BagCardinality => "BagCardinality",
            CopiesIn => "CopiesIn",
            IsABag => "IsABag",
            RandomSubset => "RandomSubset",
            RandomSetOfSubsets => "RandomSetOfSubsets",
            RandomSubsetSet => "RandomSubsetSet",
            KSubset => "kSubset",
            FoldSet => "FoldSet",
            AreConnectedIn => "areConnectedIn",
            IsStronglyConnected => "isStronglyConnected",
            // The definition's name is in `Spec::user_ops`.
            UserOp(_) | UserEval(_) | UserCallable(_) => "<user override>",
        }
    }
}

/// Non-standard modules with Java overrides on TLC's (test) classpath, i.e.
/// the CommunityModules' `tlc2.overrides.*` that this port implements, and
/// `tlc2.module.TransitiveClosure` (loaded by module name for a user module
/// called `TransitiveClosure`).
pub fn has_community_overrides(module: &str) -> bool {
    module == "FiniteSetsExt"
        || module == "TransitiveClosure"
        || module == "Graphs"
        || module == "IOUtils"
}

/// CommunityModules overrides that return `null` when they do not apply
/// (TLC then evaluates the TLA+ definition): `IOUtils!Serialize` (format
/// "TXT" only, `textSerialize`) and `SequencesExt!ReplaceFirstSubSeq`
/// (strings only). They take the call of the definition as their argument.
pub fn fallback_override_for(module: &str, name: &str) -> Option<Bi> {
    match (module, name) {
        ("IOUtils", "Serialize") => Some(Bi::IOSerialize),
        ("SequencesExt", "ReplaceFirstSubSeq") => Some(Bi::ReplaceFirstSubSeq),
        _ => None,
    }
}

/// TLC overrides for definitions in standard modules (`tlc2.module.*`,
/// `TLCBuiltInOverrides`). Only definitions Java replaces are listed; all other
/// standard-module definitions are evaluated from their TLA+ text.
pub fn override_for(module: &str, name: &str) -> Option<Bi> {
    use Bi::*;
    Some(match (module, name) {
        ("Naturals", "+") | ("Integers", "+") => Plus,
        ("Naturals", "-") | ("Integers", "-") => Minus,
        ("Naturals", "*") | ("Integers", "*") => Times,
        ("Naturals", "<") | ("Integers", "<") => Lt,
        ("Naturals", ">") | ("Integers", ">") => Gt,
        ("Naturals", "<=") | ("Integers", "<=") => Le,
        ("Naturals", ">=") | ("Integers", ">=") => Ge,
        ("Naturals", "\\div") | ("Integers", "\\div") => Div,
        ("Naturals", "%") | ("Integers", "%") => Mod,
        ("Naturals", "^") | ("Integers", "^") => Exp,
        ("Naturals", "..") | ("Integers", "..") => DotDot,
        ("Naturals", "Nat") | ("Integers", "Nat") => Nat,
        ("Integers", "Int") => Int,
        ("Integers", "-.") => Neg,
        // Reals has no Java override: `Real == "Reals"`, `/` and `Infinity`
        // are evaluated from their TLA+ definitions (and fail like in Java).
        ("Sequences", "Seq") => Seq,
        ("Sequences", "Len") => Len,
        ("Sequences", "\\o") => Concat,
        ("Sequences", "Append") => Append,
        ("Sequences", "Head") => Head,
        ("Sequences", "Tail") => Tail,
        ("Sequences", "SubSeq") => SubSeq,
        ("Sequences", "SelectSeq") => SelectSeq,
        ("FiniteSets", "IsFiniteSet") => IsFiniteSet,
        ("FiniteSets", "Cardinality") => Cardinality,
        ("TLC", "Print") => Print,
        ("TLC", "PrintT") => PrintT,
        ("TLC", "Assert") => Assert,
        ("TLC", "JavaTime") => JavaTime,
        ("TLC", "TLCGet") => TLCGet,
        ("TLC", "TLCSet") => TLCSet,
        ("TLC", ":>") => ColonGt,
        ("TLC", "@@") => AtAt,
        ("TLC", "Permutations") => Permutations,
        ("TLC", "SortSeq") => SortSeq,
        ("TLC", "RandomElement") => RandomElement,
        ("TLC", "Any") => Any,
        ("TLC", "ToString") => ToString,
        ("TLC", "TLCEval") => TLCEval,
        // TLCExt!AssertEq has no Java override (evaluated from its TLA+ definition).
        ("TLCExt", "AssertError") => AssertError,
        ("TLCExt", "TLCModelValue") => TLCModelValue,
        ("TLCExt", "TLCNoOp") => TLCNoOp,
        ("TLCExt", "TLCFP") => TLCFP,
        ("TLCExt", "TLCGetOrDefault") => TLCGetOrDefault,
        ("TLCExt", "Trace") => Trace,
        ("TLCExt", "TLCDefer") => TLCDefer,
        ("TLCExt", "PickSuccessor") => PickSuccessor,
        ("TLCExt", "TLCEvalDefinition") => TLCEvalDefinition,
        ("TLCExt", "CounterExample") => CounterExample,
        ("TLCExt", "ToTrace") => ToTrace,
        ("_TLCTrace", "_TLCTraceSerialize") => TLCTraceSerialize,
        ("_TLCTrace", "_TLCTraceDeserialize") => TLCTraceDeserialize,
        ("_TLCTrace", "_TLCState") | ("_JsonTrace", "_TLCState") => TLCTraceState,
        ("Json", "ToJson") => ToJson,
        ("Json", "ToJsonArray") => ToJsonArray,
        ("Json", "ToJsonObject") => ToJsonObject,
        ("Json", "JsonSerialize") => JsonSerialize,
        ("Json", "JsonDeserialize") => JsonDeserialize,
        ("Json", "ndJsonSerialize") => NdJsonSerialize,
        ("Json", "ndJsonDeserialize") => NdJsonDeserialize,
        ("TransitiveClosure", "Warshall") => Warshall,
        ("TLCExt", "TLCCache") => TLCCache,
        ("Bags", "EmptyBag") => EmptyBag,
        ("Bags", "BagToSet") => BagToSet,
        ("Bags", "SetToBag") => SetToBag,
        ("Bags", "BagIn") => BagIn,
        ("Bags", "(+)") => BagCup,
        ("Bags", "(-)") => BagDiff,
        ("Bags", "BagUnion") => BagUnion,
        ("Bags", "\\sqsubseteq") => SqSubseteq,
        // Bags!SubBag has no Java override (Bags.java comments it out).
        ("Bags", "BagOfAll") => BagOfAll,
        ("Bags", "BagCardinality") => BagCardinality,
        ("Bags", "CopiesIn") => CopiesIn,
        ("Bags", "IsABag") => IsABag,
        ("Randomization", "RandomSubset") => RandomSubset,
        ("Randomization", "RandomSetOfSubsets") => RandomSetOfSubsets,
        ("Randomization", "RandomSubsetSet") => RandomSubsetSet,
        ("FiniteSetsExt", "kSubset") => KSubset,
        ("FiniteSetsExt", "FoldSet") => FoldSet,
        // Graphs!SimplePath is overridden too; its TLA+ definition gives the
        // same set.
        ("Graphs", "AreConnectedIn") => AreConnectedIn,
        ("Graphs", "IsStronglyConnected") => IsStronglyConnected,
        ("IOUtils", "IODeserialize") => IODeserialize,
        _ => return None,
    })
}

/// The built-in overrides that are `@Evaluation`s in Java
/// (`TLCBuiltInOverrides`), with their `minLevel` and `priority`: a user
/// `@Evaluation` of the same definition is combined with them into a
/// `PriorityEvaluatingValue`.
pub fn builtin_evaluation(b: Bi) -> Option<(u8, i32)> {
    use Bi::*;
    Some(match b {
        TLCGet | Trace | CounterExample | TLCTraceState => (1, 100),
        PickSuccessor => (2, 100),
        TLCDefer | TLCCache | TLCEvalDefinition | AssertError | TLCEval => (0, 100),
        _ => return None,
    })
}

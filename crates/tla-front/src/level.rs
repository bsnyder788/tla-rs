//! SANY's semantic graph and level checker.
//!
//! The graph mirrors the Java classes of `tla2sany.semantic` (`OpApplNode`,
//! `OpDefNode`, `SubstInNode`, `InstanceNode`, `ModuleNode`, ...) closely
//! enough that their `levelCheck` methods can be ported one to one: the
//! level data (`level`, `levelParams`, `levelConstraints`,
//! `argLevelConstraints`, `argLevelParams`, `allParams`, `nonLeibnizParams`)
//! is computed exactly as SANY does, including its memoization by
//! `levelChecked` and the handling of recursive definition sections, so the
//! level errors and their order match SANY's.
//!
//! The graph is built by `generator.rs` / `gen_expr.rs`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

pub(crate) type Id = usize;
pub(crate) type ModId = usize;

pub(crate) const CONSTANT_LEVEL: u8 = 0;
pub(crate) const VARIABLE_LEVEL: u8 = 1;
pub(crate) const ACTION_LEVEL: u8 = 2;
pub(crate) const TEMPORAL_LEVEL: u8 = 3;
const MIN_LEVEL: u8 = 0;
const MAX_LEVEL: u8 = 3;

/// `LevelNode`'s level fields.
#[derive(Clone, Default, Debug)]
pub(crate) struct LevelData {
    pub level: u8,
    pub level_params: BTreeSet<Id>,
    /// `SetOfLevelConstraints` (puts keep the minimum).
    pub level_constraints: BTreeMap<Id, u8>,
    /// `SetOfArgLevelConstraints` (puts keep the maximum).
    pub arg_level_constraints: BTreeMap<(Id, usize), u8>,
    /// `ArgLevelParam`s `(op, i, param)`.
    pub arg_level_params: BTreeSet<(Id, usize, Id)>,
    pub all_params: BTreeSet<Id>,
    pub non_leibniz_params: BTreeSet<Id>,
}

fn lc_put(m: &mut BTreeMap<Id, u8>, k: Id, v: u8) {
    let e = m.entry(k).or_insert(MAX_LEVEL);
    if v < *e {
        *e = v;
    }
}

fn lc_put_all(m: &mut BTreeMap<Id, u8>, s: &BTreeMap<Id, u8>) {
    for (k, v) in s {
        lc_put(m, *k, *v);
    }
}

fn alc_put(m: &mut BTreeMap<(Id, usize), u8>, k: (Id, usize), v: u8) {
    let e = m.entry(k).or_insert(MIN_LEVEL);
    if v > *e {
        *e = v;
    }
}

fn alc_put_all(m: &mut BTreeMap<(Id, usize), u8>, s: &BTreeMap<(Id, usize), u8>) {
    for (k, v) in s {
        alc_put(m, *k, *v);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum DeclKind {
    Constant,
    Variable,
    NewConstant,
    NewVariable,
    NewState,
    NewAction,
    NewTemporal,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum DefKind {
    UserDefined,
    ModuleInstance,
    BuiltIn,
    NumberedProofStep,
}

pub(crate) type Labels = Rc<HashMap<String, Id>>;

#[derive(Clone, Debug)]
pub(crate) struct OpDefData {
    pub kind: DefKind,
    pub params: Vec<Id>,
    pub body: Option<Id>,
    pub max_levels: Vec<u8>,
    pub weights: Vec<u8>,
    pub min_max_level: Option<Vec<Vec<u8>>>,
    pub op_level_cond: Option<Vec<Vec<Vec<bool>>>>,
    pub is_leibniz: bool,
    pub is_leibniz_arg: Vec<bool>,
    pub in_recursive: bool,
    pub in_recursive_section: bool,
    pub recursive_section: i32,
    pub step_node: Option<Id>,
    pub is_defined: bool,
    pub local: bool,
    pub labels: Option<Labels>,
    /// The definition this one was instantiated from (`getSource`).
    pub source: Option<Id>,
    pub let_in_level: i32,
    /// Module the definition was (originally) made in.
    pub module: Option<ModId>,
    /// A built-in operator whose levels are not defined (`.`, `\neg`:
    /// `BuiltInOperator.ArgMaxLevels == null`, tlaplus issue 1008).
    pub levels_undefined: bool,
}

impl OpDefData {
    pub fn new(kind: DefKind, params: Vec<Id>, body: Option<Id>) -> OpDefData {
        let n = params.len();
        OpDefData {
            kind,
            params,
            body,
            max_levels: vec![MAX_LEVEL; n],
            weights: vec![0; n],
            min_max_level: None,
            op_level_cond: None,
            is_leibniz: true,
            is_leibniz_arg: vec![true; n],
            in_recursive: false,
            in_recursive_section: false,
            recursive_section: -1,
            step_node: None,
            is_defined: true,
            local: false,
            labels: None,
            source: None,
            let_in_level: 0,
            module: None,
            levels_undefined: false,
        }
    }
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub(crate) struct ThmDefData {
    pub params: Vec<Id>,
    pub body: Option<Id>,
    pub max_levels: Vec<u8>,
    pub weights: Vec<u8>,
    pub min_max_level: Option<Vec<Vec<u8>>>,
    pub op_level_cond: Option<Vec<Vec<Vec<bool>>>>,
    pub is_leibniz: bool,
    pub is_leibniz_arg: Option<Vec<bool>>,
    pub labels: Option<Labels>,
    pub is_theorem: bool,
    pub suffices: bool,
    pub local: bool,
    pub source: Option<Id>,
    pub module: Option<ModId>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub(crate) struct OpApplData {
    pub op: Id,
    pub operands: Vec<Option<Id>>,
    pub ranges: Vec<Id>,
    pub unbounded: Vec<Id>,
    pub bounded: Vec<Vec<Id>>,
    pub tuples: Vec<bool>,
    /// The definition this is a subexpression of (selectors).
    pub sub_expression_of: Option<Id>,
}

#[derive(Clone, Debug)]
pub(crate) struct LabelData {
    pub params: Vec<Id>,
    pub body: Id,
    pub goal: Option<Id>,
    pub goal_clause: usize,
    pub is_ap: bool,
    pub labels: Option<Labels>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub(crate) struct APData {
    pub assumes: Vec<Id>,
    pub prove: Id,
    pub in_scope_of_decl: Vec<bool>,
    pub goal: Option<Id>,
    pub suffices: bool,
    pub in_proof: bool,
    pub boxed: bool,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub(crate) enum NK {
    /// Placeholder for erroneous expressions (`nullOAN` etc.).
    Null,
    Decl(DeclKind),
    FormalParam,
    OpDef(Box<OpDefData>),
    ThmDef(Box<ThmDefData>),
    OpAppl(Box<OpApplData>),
    OpArg {
        op: Id,
    },
    LetIn {
        defs: Vec<Id>,
        insts: Vec<Id>,
        body: Id,
        ctx: Rc<HashMap<String, Id>>,
    },
    Label(Box<LabelData>),
    /// `SubstInNode` (`ap == false`) or `APSubstInNode`.
    SubstIn {
        substs: Rc<Vec<(Id, Id)>>,
        body: Id,
        module: ModId,
        ap: bool,
    },
    At {
        except: Id,
        comp: Id,
    },
    Numeral,
    Str,
    Decimal,
    AssumeProve(Box<APData>),
    NewSymb {
        decl: Id,
        set: Option<Id>,
    },
    Theorem {
        def: Option<Id>,
        body: Id,
        proof: Option<Id>,
    },
    Assume {
        expr: Id,
        def: Option<Id>,
    },
    Instance {
        module: ModId,
        substs: Rc<Vec<(Id, Id)>>,
        params: Vec<Id>,
    },
    UseOrHide {
        facts: Vec<Id>,
    },
    DefStep {
        defs: Vec<Id>,
    },
    LeafProof {
        facts: Vec<Id>,
    },
    NonLeafProof {
        steps: Vec<Id>,
        insts: Vec<Id>,
    },
    ModuleRef(ModId),
}

#[derive(Clone, Debug)]
pub(crate) struct Node {
    pub kind: NK,
    pub name: Rc<str>,
    pub arity: i32,
    /// `getTreeNode().getLocation().toString()`.
    pub loc: Rc<str>,
    pub ld: LevelData,
    pub checked: i32,
    /// The shadowing `levelChecked` field of `TheoremNode` / `AssumeNode`.
    pub own_checked: i32,
    pub correct: bool,
    /// SANY's `SemanticNode.myUID` (creation order of the Java nodes; used
    /// by the XML exporter).
    pub uid: u32,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ModNode {
    pub name: String,
    pub constant_decls: Vec<Id>,
    pub variable_decls: Vec<Id>,
    /// `getOpDefs()`: context order, without built-ins and module instances.
    pub op_defs: Vec<Id>,
    pub thm_defs: Vec<Id>,
    pub top_level: Vec<Id>,
    pub inner: Vec<ModId>,
    pub rec_section: Vec<Id>,
    /// `theoremVec` (includes theorems of extended modules).
    pub theorems: Vec<Id>,
    pub ld: LevelData,
    pub checked: i32,
    pub correct: bool,
    /// `SemanticNode.myUID` of the `ModuleNode`.
    pub uid: u32,
    /// Location of the module (its syntax tree).
    pub loc: Rc<str>,
    /// The modules it EXTENDS (directly), in order.
    pub extends: Vec<ModId>,
    /// `getConstantDecls()` / `getVariableDecls()`: the declarations in its
    /// `Context` hashtable's order, reversed.
    pub java_consts: Vec<Id>,
    pub java_vars: Vec<Id>,
    /// `ModuleNode.isInstantiated()`: some module INSTANCEs it.
    pub instantiated: bool,
}

/// Literal values (for the XML exporter).
#[derive(Clone, Debug)]
pub(crate) enum Lit {
    /// `NumeralNode`: the literal as written.
    Num(String),
    /// `DecimalNode`: integral and fractional part as written.
    Dec(String, String),
    /// `StringNode`: the value.
    Str(String),
}

/// `UseOrHideNode` / `LeafProofNode` data the level checker does not need.
#[derive(Clone, Debug, Default)]
pub(crate) struct UohInfo {
    /// The DEF entries (`OpDefNode`s, `ThmOrAssumpDefNode`s, modules).
    pub defs: Vec<Id>,
    pub only: bool,
    pub hide: bool,
    pub omitted: bool,
}

/// Node data only the XML exporter uses (kept apart from the level data).
#[derive(Clone, Debug, Default)]
pub(crate) struct ExportInfo {
    pub lits: HashMap<Id, Lit>,
    pub uoh: HashMap<Id, UohInfo>,
    /// `NonLeafProofNode`: the proof level.
    pub proof_level: HashMap<Id, i32>,
    /// `TheoremNode`s of SUFFICES steps.
    pub suffices: std::collections::HashSet<Id>,
    /// LOCAL `InstanceNode`s.
    pub inst_local: std::collections::HashSet<Id>,
    /// `SubstInNode.instantiatingModule` (the module the INSTANCE is in).
    pub subst_from: HashMap<Id, ModId>,
}

/// One level-checking message.
pub(crate) struct LevelErr {
    pub code: u32,
    pub loc: Rc<str>,
    pub msg: String,
}

pub(crate) struct Graph {
    pub nodes: Vec<Node>,
    pub mods: Vec<ModNode>,
    pub builtins: HashMap<&'static str, Id>,
    pub errs: Vec<LevelErr>,
    pub null: Id,
    /// The next `SemanticNode.myUID` Java would assign.
    pub next_uid: u32,
    pub x: ExportInfo,
    /// Whether a `Generator` was created yet (its static
    /// `InAssumeDummyNode` takes a uid).
    pub generators: u32,
}

/// `BuiltInOperators.Properties` as in Java (name, arity), including the
/// operators the Rust graph does not create (`.`, `\neg`): the uids of the
/// built-in `OpDefNode`s and their phony `FormalParamNode`s.
pub(crate) const JAVA_BUILTINS: &[(&str, i32)] = &[
    ("STRING", 0),
    ("FALSE", 0),
    ("TRUE", 0),
    ("BOOLEAN", 0),
    ("=", 2),
    ("/=", 2),
    (".", 2),
    ("'", 1),
    ("\\lnot", 1),
    ("\\neg", 1),
    ("\\land", 2),
    ("\\lor", 2),
    ("\\equiv", 2),
    ("=>", 2),
    ("SUBSET", 1),
    ("UNION", 1),
    ("DOMAIN", 1),
    ("\\subseteq", 2),
    ("\\in", 2),
    ("\\notin", 2),
    ("\\", 2),
    ("\\intersect", 2),
    ("\\union", 2),
    ("\\times", 2),
    ("~>", 2),
    ("[]", 1),
    ("<>", 1),
    ("ENABLED", 1),
    ("UNCHANGED", 1),
    ("\\cdot", 2),
    ("-+->", 2),
    ("$AngleAct", 2),
    ("$BoundedChoose", -1),
    ("$BoundedExists", -1),
    ("$BoundedForall", -1),
    ("$CartesianProd", -1),
    ("$Case", -1),
    ("$ConjList", -1),
    ("$DisjList", -1),
    ("$Except", -1),
    ("$FcnApply", 2),
    ("$FcnConstructor", -1),
    ("$IfThenElse", 3),
    ("$NonRecursiveFcnSpec", 1),
    ("$Pair", 2),
    ("$RcdConstructor", -1),
    ("$RcdSelect", 2),
    ("$RecursiveFcnSpec", 1),
    ("$Seq", -1),
    ("$SetEnumerate", -1),
    ("$SetOfAll", -1),
    ("$SetOfFcns", -1),
    ("$SetOfRcds", -1),
    ("$SF", 2),
    ("$SquareAct", 2),
    ("$SubsetOf", 1),
    ("$TemporalExists", 1),
    ("$TemporalForall", 1),
    ("$TemporalWhile", 2),
    ("$Tuple", -1),
    ("$UnboundedChoose", 1),
    ("$UnboundedExists", 1),
    ("$UnboundedForall", 1),
    ("$WF", 2),
    ("$Nop", 1),
    ("$Qed", 0),
    ("$Pfcase", 1),
    ("$Have", 1),
    ("$Take", 1),
    ("$Pick", 1),
    ("$Witness", -1),
    ("$Suffices", 1),
];

/// The uid of the first built-in `OpDefNode` of the context SANY uses: uid 0
/// is `SemanticNode.nullSN`, then the static initialization of `Context`
/// creates the built-ins once and `SANY.frontEndInitialize`
/// (`Context.reInit`) a second time.
pub(crate) fn java_builtin_uids() -> (HashMap<&'static str, u32>, u32) {
    let per_set: u32 = JAVA_BUILTINS
        .iter()
        .map(|(_, a)| 1 + (*a).max(0) as u32)
        .sum();
    let mut uid = 1 + per_set;
    let mut m = HashMap::new();
    for (n, a) in JAVA_BUILTINS {
        m.insert(*n, uid);
        uid += 1 + (*a).max(0) as u32;
    }
    (m, uid)
}

/// The entries of `BuiltInOperators.Properties` without levels (`null`
/// `ArgMaxLevels` / `ArgWeights`): name, arity.
const UNLEVELED_BUILTINS: &[(&str, i32)] = &[(".", 2), ("\\neg", 1)];

/// `BuiltInOperators.Properties`: name, arity, level, max levels, weights.
const BUILTINS: &[(&str, i32, u8, &[u8], &[u8])] = &[
    ("STRING", 0, 0, &[], &[]),
    ("FALSE", 0, 0, &[], &[]),
    ("TRUE", 0, 0, &[], &[]),
    ("BOOLEAN", 0, 0, &[], &[]),
    ("=", 2, 0, &[2, 2], &[1, 1]),
    ("/=", 2, 0, &[2, 2], &[1, 1]),
    ("'", 1, 2, &[1], &[0]),
    ("\\lnot", 1, 0, &[3], &[1]),
    ("\\land", 2, 0, &[3, 3], &[1, 1]),
    ("\\lor", 2, 0, &[3, 3], &[1, 1]),
    ("\\equiv", 2, 0, &[3, 3], &[1, 1]),
    ("=>", 2, 0, &[3, 3], &[1, 1]),
    ("SUBSET", 1, 0, &[2], &[1]),
    ("UNION", 1, 0, &[2], &[1]),
    ("DOMAIN", 1, 0, &[2], &[1]),
    ("\\subseteq", 2, 0, &[2, 2], &[1, 1]),
    ("\\in", 2, 0, &[2, 2], &[1, 1]),
    ("\\notin", 2, 0, &[2, 2], &[1, 1]),
    ("\\", 2, 0, &[2, 2], &[1, 1]),
    ("\\intersect", 2, 0, &[2, 2], &[1, 1]),
    ("\\union", 2, 0, &[2, 2], &[1, 1]),
    ("\\times", 2, 0, &[2, 2], &[1, 1]),
    ("~>", 2, 3, &[3, 3], &[0, 0]),
    ("[]", 1, 3, &[3], &[0]),
    ("<>", 1, 3, &[3], &[0]),
    ("ENABLED", 1, 1, &[2], &[0]),
    ("UNCHANGED", 1, 2, &[1], &[0]),
    ("\\cdot", 2, 2, &[2, 2], &[0, 0]),
    ("-+->", 2, 3, &[3, 3], &[0, 0]),
    ("$AngleAct", 2, 2, &[2, 1], &[0, 0]),
    ("$BoundedChoose", -1, 0, &[2], &[1]),
    ("$BoundedExists", -1, 0, &[3], &[1]),
    ("$BoundedForall", -1, 0, &[3], &[1]),
    ("$CartesianProd", -1, 0, &[2], &[1]),
    ("$Case", -1, 0, &[3], &[1]),
    ("$ConjList", -1, 0, &[3], &[1]),
    ("$DisjList", -1, 0, &[3], &[1]),
    ("$Except", -1, 0, &[2], &[1]),
    ("$FcnApply", 2, 0, &[2, 2], &[1, 1]),
    ("$FcnConstructor", -1, 0, &[3], &[1]),
    ("$IfThenElse", 3, 0, &[3, 3, 3], &[1, 1, 1]),
    ("$NonRecursiveFcnSpec", 1, 0, &[3], &[1]),
    ("$Pair", 2, 0, &[3, 3], &[1, 1]),
    ("$RcdConstructor", -1, 0, &[3], &[1]),
    ("$RcdSelect", 2, 0, &[2, 0], &[1, 1]),
    ("$RecursiveFcnSpec", 1, 0, &[3], &[1]),
    ("$Seq", -1, 0, &[2], &[1]),
    ("$SetEnumerate", -1, 0, &[2], &[1]),
    ("$SetOfAll", -1, 0, &[2], &[1]),
    ("$SetOfFcns", -1, 0, &[2], &[1]),
    ("$SetOfRcds", -1, 0, &[2], &[1]),
    ("$SF", 2, 3, &[1, 2], &[0, 0]),
    ("$SquareAct", 2, 2, &[2, 1], &[0, 0]),
    ("$SubsetOf", 1, 0, &[2], &[1]),
    ("$TemporalExists", 1, 3, &[3], &[0]),
    ("$TemporalForall", 1, 3, &[3], &[0]),
    ("$TemporalWhile", 2, 3, &[3, 3], &[0, 0]),
    ("$Tuple", -1, 0, &[2], &[1]),
    ("$UnboundedChoose", 1, 0, &[2], &[1]),
    ("$UnboundedExists", 1, 0, &[3], &[1]),
    ("$UnboundedForall", 1, 0, &[3], &[1]),
    ("$WF", 2, 3, &[1, 2], &[0, 0]),
    ("$Nop", 1, 0, &[3], &[1]),
    ("$Qed", 0, 0, &[], &[]),
    ("$Pfcase", 1, 0, &[3], &[1]),
    ("$Have", 1, 0, &[3], &[1]),
    ("$Take", 1, 0, &[3], &[1]),
    ("$Pick", 1, 0, &[3], &[1]),
    ("$Witness", -1, 0, &[2], &[1]),
    ("$Suffices", 1, 0, &[3], &[1]),
];

pub(crate) const BUILTIN_LOC: &str = "--TLA+ BUILTINS--";

impl Graph {
    pub fn new() -> Graph {
        let mut g = Graph {
            nodes: vec![],
            mods: vec![],
            builtins: HashMap::new(),
            errs: vec![],
            null: 0,
            next_uid: 0,
            x: ExportInfo::default(),
            generators: 0,
        };
        let (uids, next) = java_builtin_uids();
        g.null = g.add(NK::Null, "", 0, "");
        g.nodes[g.null].uid = u32::MAX;
        for (name, arity, level, maxl, weights) in BUILTINS {
            let mut d = OpDefData::new(DefKind::BuiltIn, vec![], None);
            if *arity == -1 {
                if !maxl.is_empty() {
                    d.max_levels = vec![maxl[0]];
                    d.weights = vec![weights[0]];
                } else {
                    d.max_levels = vec![];
                    d.weights = vec![];
                }
            } else {
                d.max_levels = maxl.to_vec();
                d.weights = weights.to_vec();
            }
            d.is_leibniz = weights.iter().all(|w| *w > 0);
            d.is_leibniz_arg = weights.iter().map(|w| *w > 0).collect();
            let id = g.add(NK::OpDef(Box::new(d)), name, *arity, BUILTIN_LOC);
            g.nodes[id].ld.level = *level;
            g.nodes[id].checked = 99;
            g.nodes[id].uid = uids[name];
            g.builtins.insert(name, id);
        }
        // The built-ins whose levels are not defined: never referenced (the
        // parser has no `.` operator and spells `\neg` as `\lnot`), but part
        // of the built-in context.
        for (name, arity) in UNLEVELED_BUILTINS {
            let mut d = OpDefData::new(DefKind::BuiltIn, vec![], None);
            d.max_levels = vec![];
            d.weights = vec![];
            d.is_leibniz_arg = vec![];
            d.levels_undefined = true;
            let id = g.add(NK::OpDef(Box::new(d)), name, *arity, BUILTIN_LOC);
            g.nodes[id].checked = 99;
            g.nodes[id].uid = uids[name];
            g.builtins.insert(name, id);
        }
        g.next_uid = next;
        g
    }

    /// `Context.getGlobalContext()`: the built-in operators, in
    /// `BuiltInOperators.Properties` order.
    pub fn global_context(&self) -> Vec<Id> {
        JAVA_BUILTINS
            .iter()
            .filter_map(|(n, _)| self.builtins.get(n).copied())
            .collect()
    }

    /// Account for the nodes `new Generator(...)` creates (its static
    /// `InAssumeDummyNode` the first time, then `nullODN`, `nullOAN`,
    /// `nullOpArg`, `nullLabelNode`).
    pub fn start_generator(&mut self) {
        if self.generators == 0 {
            self.next_uid += 1;
        }
        self.generators += 1;
        self.next_uid += 4;
    }

    /// Take the next uid (a node Java creates at this point).
    pub fn take_uid(&mut self) -> u32 {
        let u = self.next_uid;
        self.next_uid += 1;
        u
    }

    /// Java creates `n` nodes here that the Rust graph does not keep.
    pub fn skip_uids(&mut self, n: u32) {
        self.next_uid += n;
    }

    pub fn add(&mut self, kind: NK, name: &str, arity: i32, loc: &str) -> Id {
        self.nodes.push(Node {
            kind,
            name: Rc::from(name),
            arity,
            loc: Rc::from(loc),
            ld: LevelData::default(),
            checked: 0,
            own_checked: 0,
            correct: true,
            uid: self.next_uid,
        });
        self.next_uid += 1;
        self.nodes.len() - 1
    }

    /// [`Self::add`] for a node whose uid was taken earlier (Java created
    /// it at that point and filled it in later).
    pub fn add_with_uid(&mut self, kind: NK, name: &str, arity: i32, loc: &str, uid: u32) -> Id {
        let id = self.add(kind, name, arity, loc);
        self.next_uid -= 1;
        self.nodes[id].uid = uid;
        id
    }

    /// [`Self::add`] for a node that has no Java counterpart of its own
    /// (takes no uid).
    pub fn add_no_uid(&mut self, kind: NK, name: &str, arity: i32, loc: &str) -> Id {
        let id = self.add(kind, name, arity, loc);
        self.next_uid -= 1;
        self.nodes[id].uid = u32::MAX;
        id
    }

    pub fn builtin(&self, name: &str) -> Id {
        self.builtins[name]
    }

    /// A declaration (`OpDeclNode`): constants are their own level
    /// parameters.
    pub fn add_decl(&mut self, kind: DeclKind, level: u8, name: &str, arity: i32, loc: &str) -> Id {
        let id = self.add(NK::Decl(kind), name, arity, loc);
        let n = &mut self.nodes[id];
        n.ld.level = level;
        if kind == DeclKind::Constant {
            n.ld.level_params.insert(id);
            n.ld.all_params.insert(id);
        }
        n.checked = 1;
        id
    }

    pub fn add_mod(&mut self, name: &str) -> ModId {
        let uid = self.take_uid();
        self.mods.push(ModNode {
            name: name.to_string(),
            correct: true,
            uid,
            ..Default::default()
        });
        self.mods.len() - 1
    }

    fn err(&mut self, code: u32, loc: &Rc<str>, msg: String) {
        self.errs.push(LevelErr {
            code,
            loc: loc.clone(),
            msg,
        });
    }

    // ------------------------------------------------------------ queries

    pub fn kind(&self, id: Id) -> &NK {
        &self.nodes[id].kind
    }

    pub fn name(&self, id: Id) -> Rc<str> {
        self.nodes[id].name.clone()
    }

    pub fn arity(&self, id: Id) -> i32 {
        self.nodes[id].arity
    }

    pub fn opdef(&self, id: Id) -> Option<&OpDefData> {
        match &self.nodes[id].kind {
            NK::OpDef(d) => Some(d),
            _ => None,
        }
    }

    pub fn opdef_mut(&mut self, id: Id) -> Option<&mut OpDefData> {
        match &mut self.nodes[id].kind {
            NK::OpDef(d) => Some(d),
            _ => None,
        }
    }

    pub fn thmdef(&self, id: Id) -> Option<&ThmDefData> {
        match &self.nodes[id].kind {
            NK::ThmDef(d) => Some(d),
            _ => None,
        }
    }

    pub fn opappl(&self, id: Id) -> Option<&OpApplData> {
        match &self.nodes[id].kind {
            NK::OpAppl(d) => Some(d),
            _ => None,
        }
    }

    /// `instanceof AnyDefNode` (OpDefNode or ThmOrAssumpDefNode).
    pub fn is_any_def(&self, id: Id) -> bool {
        matches!(self.nodes[id].kind, NK::OpDef(_) | NK::ThmDef(_))
    }

    /// `SymbolNode.isParam()`.
    pub fn is_param(&self, id: Id) -> bool {
        matches!(self.nodes[id].kind, NK::Decl(_) | NK::FormalParam)
    }

    pub fn is_const_decl(&self, id: Id) -> bool {
        matches!(self.nodes[id].kind, NK::Decl(DeclKind::Constant))
    }

    fn params_of(&self, id: Id) -> Vec<Id> {
        match &self.nodes[id].kind {
            NK::OpDef(d) => d.params.clone(),
            NK::ThmDef(d) => d.params.clone(),
            _ => vec![],
        }
    }

    pub fn level(&self, id: Id) -> u8 {
        match &self.nodes[id].kind {
            NK::Label(l) => self.level(l.body),
            NK::Assume { expr, .. } => self.level(*expr),
            NK::Instance { .. } => 0,
            _ => self.nodes[id].ld.level,
        }
    }

    /// The level data as returned by the `get...` methods.
    pub fn data(&self, id: Id) -> &LevelData {
        match &self.nodes[id].kind {
            NK::Label(l) => self.data(l.body),
            NK::Assume { expr, .. } => self.data(*expr),
            _ => &self.nodes[id].ld,
        }
    }

    fn max_level(&self, id: Id, i: usize) -> u8 {
        let ar = self.nodes[id].arity;
        let idx = if ar == -1 { 0 } else { i };
        match &self.nodes[id].kind {
            NK::OpDef(d) => d.max_levels.get(idx).copied().unwrap_or(MAX_LEVEL),
            NK::ThmDef(d) => d.max_levels.get(idx).copied().unwrap_or(MAX_LEVEL),
            _ => MAX_LEVEL,
        }
    }

    fn weight(&self, id: Id, i: usize) -> u8 {
        let ar = self.nodes[id].arity;
        let idx = if ar == -1 { 0 } else { i };
        match &self.nodes[id].kind {
            NK::OpDef(d) => d.weights.get(idx).copied().unwrap_or(0),
            NK::ThmDef(d) => d.weights.get(idx).copied().unwrap_or(0),
            _ => 0,
        }
    }

    fn min_max_level(&self, id: Id, i: usize, j: usize) -> u8 {
        let mml = match &self.nodes[id].kind {
            NK::OpDef(d) => &d.min_max_level,
            NK::ThmDef(d) => &d.min_max_level,
            _ => return CONSTANT_LEVEL,
        };
        match mml {
            None => CONSTANT_LEVEL,
            Some(m) => m
                .get(i)
                .and_then(|r| r.get(j))
                .copied()
                .unwrap_or(MIN_LEVEL),
        }
    }

    fn op_level_cond(&self, id: Id, i: usize, j: usize, k: usize) -> bool {
        let olc = match &self.nodes[id].kind {
            NK::OpDef(d) => &d.op_level_cond,
            NK::ThmDef(d) => &d.op_level_cond,
            _ => return false,
        };
        match olc {
            None => false,
            Some(m) => m
                .get(i)
                .and_then(|r| r.get(j))
                .and_then(|r| r.get(k))
                .copied()
                .unwrap_or(false),
        }
    }

    fn is_leibniz(&self, id: Id) -> bool {
        match &self.nodes[id].kind {
            NK::OpDef(d) => d.is_leibniz,
            NK::ThmDef(d) => d.is_leibniz,
            _ => true,
        }
    }

    fn is_leibniz_arg(&self, id: Id, i: usize) -> bool {
        match &self.nodes[id].kind {
            NK::OpDef(d) => d.is_leibniz_arg.get(i).copied().unwrap_or(true),
            NK::ThmDef(d) => d
                .is_leibniz_arg
                .as_ref()
                .and_then(|v| v.get(i).copied())
                .unwrap_or(true),
            _ => true,
        }
    }

    /// `OpApplNode.getArg(param)`.
    fn get_arg(&self, appl: &OpApplData, param: Id) -> Option<Id> {
        let formals = self.params_of(appl.op);
        for (i, o) in appl.operands.iter().enumerate() {
            if formals.get(i) == Some(&param) {
                return *o;
            }
        }
        None
    }

    fn oparg_op(&self, id: Id) -> Option<Id> {
        match &self.nodes[id].kind {
            NK::OpArg { op } => Some(*op),
            _ => None,
        }
    }

    // ------------------------------------------------------ level checking

    /// `levelCheck(itr, errors)`.
    pub fn level_check(&mut self, id: Id, itr: i32) -> bool {
        match &self.nodes[id].kind {
            NK::Null => {
                self.nodes[id].checked = itr;
                true
            }
            NK::Decl(_) => true,
            NK::FormalParam => {
                if self.nodes[id].checked == 0 {
                    let n = &mut self.nodes[id];
                    n.checked = itr;
                    n.ld.level_params.insert(id);
                    n.ld.all_params.insert(id);
                }
                true
            }
            NK::Numeral | NK::Str | NK::Decimal => {
                self.nodes[id].checked = itr;
                true
            }
            NK::ModuleRef(_) => true,
            NK::OpDef(_) => self.check_opdef(id, itr),
            NK::ThmDef(_) => self.check_thmdef(id, itr),
            NK::OpAppl(_) => self.check_opappl(id, itr),
            NK::OpArg { .. } => self.check_oparg(id, itr),
            NK::LetIn { .. } => self.check_letin(id, itr),
            NK::Label(_) => self.check_label(id, itr),
            NK::SubstIn { .. } => self.check_substin(id, itr),
            NK::At { .. } => self.check_at(id, itr),
            NK::AssumeProve(_) => self.check_ap(id, itr),
            NK::NewSymb { .. } => self.check_newsymb(id, itr),
            NK::Theorem { .. } => self.check_theorem(id, itr),
            NK::Assume { .. } => self.check_assume(id, itr),
            NK::Instance { .. } => self.check_instance(id, itr),
            NK::UseOrHide { facts } => {
                if self.nodes[id].checked >= itr {
                    return self.nodes[id].correct;
                }
                let facts = facts.clone();
                self.check_subnodes(id, itr, &facts)
            }
            NK::DefStep { defs } => {
                let defs = defs.clone();
                self.check_subnodes(id, itr, &defs)
            }
            NK::LeafProof { facts } => {
                if self.nodes[id].checked >= itr {
                    return self.nodes[id].correct;
                }
                let facts = facts.clone();
                self.check_subnodes(id, itr, &facts)
            }
            NK::NonLeafProof { steps, insts } => {
                if self.nodes[id].checked >= itr {
                    return self.nodes[id].correct;
                }
                let mut v = steps.clone();
                v.extend(insts.iter().copied());
                self.check_subnodes(id, itr, &v)
            }
        }
    }

    /// `LevelNode.levelCheckSubnodes`.
    fn check_subnodes(&mut self, id: Id, itr: i32, sub: &[Id]) -> bool {
        if self.nodes[id].checked >= itr {
            return self.nodes[id].correct;
        }
        self.nodes[id].checked = itr;
        let mut ld = std::mem::take(&mut self.nodes[id].ld);
        let mut correct = self.nodes[id].correct;
        for &s in sub {
            // Modules and module instances (ModuleInstanceKind) are skipped.
            match &self.nodes[s].kind {
                NK::ModuleRef(_) => continue,
                NK::OpDef(d) if d.kind == DefKind::ModuleInstance => continue,
                _ => {}
            }
            correct = self.level_check(s, itr) && correct;
            let l = self.level(s);
            if ld.level < l {
                ld.level = l;
            }
            let d = self.data(s);
            ld.level_params.extend(d.level_params.iter().copied());
            lc_put_all(&mut ld.level_constraints, &d.level_constraints);
            alc_put_all(&mut ld.arg_level_constraints, &d.arg_level_constraints);
            ld.arg_level_params
                .extend(d.arg_level_params.iter().copied());
            ld.all_params.extend(d.all_params.iter().copied());
            ld.non_leibniz_params
                .extend(d.non_leibniz_params.iter().copied());
        }
        let n = &mut self.nodes[id];
        n.ld = ld;
        n.correct = correct;
        correct
    }

    fn check_oparg(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return self.nodes[id].correct;
        }
        self.nodes[id].checked = itr;
        let op = self.oparg_op(id).unwrap();
        let correct = self.level_check(op, itr);
        let level = self.level(op);
        let d = self.data(op);
        let ld = LevelData {
            level,
            level_params: d.level_params.clone(),
            level_constraints: d.level_constraints.clone(),
            arg_level_constraints: d.arg_level_constraints.clone(),
            arg_level_params: d.arg_level_params.clone(),
            all_params: d.all_params.clone(),
            non_leibniz_params: BTreeSet::new(),
        };
        let n = &mut self.nodes[id];
        n.ld = ld;
        n.correct = correct;
        correct
    }

    fn check_opappl(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return self.nodes[id].correct;
        }
        self.nodes[id].checked = itr;
        let a = match &self.nodes[id].kind {
            NK::OpAppl(a) => (**a).clone(),
            _ => unreachable!(),
        };
        let loc = self.nodes[id].loc.clone();
        self.nodes[id].correct = true;
        let mut correct = true;
        for o in a.operands.iter().flatten() {
            if !self.level_check(*o, itr) {
                correct = false;
            }
        }
        for r in &a.ranges {
            if !self.level_check(*r, itr) {
                correct = false;
            }
        }
        let op = a.op;
        let mut ld = LevelData::default();
        if self.is_any_def(op) {
            let op_def_lc = self.level_check(op, itr);
            let op_name = self.name(op);
            for i in 0..a.operands.len() {
                let Some(opd) = a.operands[i] else { continue };
                if self.level(opd) > self.max_level(op, i) {
                    if op_def_lc && self.level_check(opd, itr) {
                        self.err(
                            4205,
                            &loc,
                            format!(
                                "Level error in applying operator {}:\nThe level of argument {} exceeds the maximum level allowed by the operator.",
                                op_name,
                                i + 1
                            ),
                        );
                    }
                    correct = false;
                }
                if let Some(opd_op) = self.oparg_op(opd) {
                    if self.is_any_def(opd_op) {
                        self.level_check(opd_op, itr);
                        let alen = self.arity(opd_op).max(0) as usize;
                        for j in 0..alen {
                            if self.max_level(opd_op, j) < self.min_max_level(op, i, j) {
                                if op_def_lc && self.level_check(opd, itr) {
                                    let mml = self.min_max_level(op, i, j);
                                    self.err(
                                        4272,
                                        &loc,
                                        format!(
                                            "Level error in applying operator {}:\nThe permitted level of argument {} of the operator argument {} \nmust be at least {}.",
                                            op_name,
                                            j + 1,
                                            i + 1,
                                            mml
                                        ),
                                    );
                                }
                                correct = false;
                            }
                        }
                        for j in 0..a.operands.len() {
                            for k in 0..alen {
                                let Some(oj) = a.operands[j] else { continue };
                                if self.op_level_cond(op, i, j, k)
                                    && self.level(oj) > self.max_level(opd_op, k)
                                {
                                    if self.level_check(opd, itr) && self.level_check(oj, itr) {
                                        self.err(
                                            4273,
                                            &loc,
                                            format!(
                                                "Level error in applying operator {}:\nThe level of argument {} exceeds the maximum level allowed by the operator.",
                                                op_name,
                                                j + 1
                                            ),
                                        );
                                    }
                                    correct = false;
                                }
                            }
                        }
                    }
                }
            }
            for (i, &r) in a.ranges.iter().enumerate() {
                let rlc = self.level_check(r, itr);
                if self.level(r) > ACTION_LEVEL {
                    if rlc {
                        let bv = a
                            .bounded
                            .get(i)
                            .and_then(|v| v.first())
                            .map(|b| self.nodes[*b].loc.to_string())
                            .unwrap_or_default();
                        self.err(
                            4315,
                            &loc,
                            format!(
                                "Level error in applying operator {}:\nThe level of the range for the bounded variable {} \nexceeds the maximum level allowed by the operator.",
                                op_name, bv
                            ),
                        );
                    }
                    correct = false;
                }
            }
            // Level
            ld.level = self.level(op);
            for (i, o) in a.operands.iter().enumerate() {
                if let Some(o) = o {
                    if self.weight(op, i) == 1 {
                        ld.level = ld.level.max(self.level(*o));
                    }
                }
            }
            for r in &a.ranges {
                ld.level = ld.level.max(self.level(*r));
            }
            {
                let d = self.data(op);
                ld.level_params.extend(d.level_params.iter().copied());
                ld.all_params.extend(d.all_params.iter().copied());
                ld.non_leibniz_params
                    .extend(d.non_leibniz_params.iter().copied());
            }
            let ar = self.arity(op);
            for (i, o) in a.operands.iter().enumerate() {
                if let Some(o) = o {
                    if self.weight(op, i) == 1 {
                        let d = self.data(*o);
                        ld.level_params.extend(d.level_params.iter().copied());
                    }
                    let d = self.data(*o);
                    ld.all_params.extend(d.all_params.iter().copied());
                    ld.non_leibniz_params
                        .extend(d.non_leibniz_params.iter().copied());
                }
                let ii = if ar == -1 { 0 } else { i };
                if !self.is_leibniz_arg(op, ii) {
                    if let Some(o) = o {
                        let d = self.data(*o);
                        ld.non_leibniz_params.extend(d.all_params.iter().copied());
                    }
                }
            }
            for r in &a.ranges {
                let d = self.data(*r);
                ld.level_params.extend(d.level_params.iter().copied());
                ld.all_params.extend(d.all_params.iter().copied());
                ld.non_leibniz_params
                    .extend(d.non_leibniz_params.iter().copied());
            }
            let mut all_bound: BTreeSet<Id> = a.unbounded.iter().copied().collect();
            for b in &a.bounded {
                all_bound.extend(b.iter().copied());
            }
            for b in &all_bound {
                ld.level_params.remove(b);
                ld.all_params.remove(b);
                ld.non_leibniz_params.remove(b);
            }
            // levelConstraints
            lc_put_all(
                &mut ld.level_constraints,
                &self.data(op).level_constraints.clone(),
            );
            for o in a.operands.iter().flatten() {
                let lcs = self.data(*o).level_constraints.clone();
                for (p, l) in lcs {
                    if all_bound.is_empty() || !all_bound.contains(&p) {
                        lc_put(&mut ld.level_constraints, p, l);
                    }
                }
            }
            for r in &a.ranges {
                let lcs = self.data(*r).level_constraints.clone();
                lc_put_all(&mut ld.level_constraints, &lcs);
            }
            for (i, o) in a.operands.iter().enumerate() {
                let mlevel = self.max_level(op, i);
                if let Some(o) = o {
                    let lps: Vec<Id> = self.data(*o).level_params.iter().copied().collect();
                    for p in lps {
                        lc_put(&mut ld.level_constraints, p, mlevel);
                    }
                }
            }
            for (i, o) in a.operands.iter().enumerate() {
                let Some(o) = o else { continue };
                let Some(arg_def) = self.oparg_op(*o) else {
                    continue;
                };
                if !self.is_any_def(arg_def) {
                    continue;
                }
                self.level_check(arg_def, itr);
                let alen = self.arity(arg_def).max(0) as usize;
                for j in 0..a.operands.len() {
                    for k in 0..alen {
                        if self.op_level_cond(op, i, j, k) {
                            let mlevel = self.max_level(arg_def, k);
                            if let Some(oj) = a.operands[j] {
                                let lps: Vec<Id> =
                                    self.data(oj).level_params.iter().copied().collect();
                                for p in lps {
                                    lc_put(&mut ld.level_constraints, p, mlevel);
                                }
                            }
                        }
                    }
                }
                if !self.is_leibniz(arg_def) {
                    for j in 0..a.operands.len() {
                        for k in 0..alen {
                            if self.op_level_cond(op, i, j, k) && !self.is_leibniz_arg(arg_def, k) {
                                if let Some(oj) = a.operands[j] {
                                    let aps: Vec<Id> =
                                        self.data(oj).all_params.iter().copied().collect();
                                    ld.non_leibniz_params.extend(aps);
                                }
                            }
                        }
                    }
                }
            }
            let alp_set: Vec<(Id, usize, Id)> =
                self.data(op).arg_level_params.iter().copied().collect();
            for &(alp_op, alp_i, alp_param) in &alp_set {
                if let Some(arg) = self.get_arg(&a, alp_op) {
                    if let Some(arg_def) = self.oparg_op(arg) {
                        if self.is_any_def(arg_def) {
                            self.level_check(arg_def, itr);
                            let mlevel = self.max_level(arg_def, alp_i);
                            lc_put(&mut ld.level_constraints, alp_param, mlevel);
                        }
                    }
                }
            }
            // argLevelConstraints
            alc_put_all(
                &mut ld.arg_level_constraints,
                &self.data(op).arg_level_constraints.clone(),
            );
            for o in a.operands.iter().flatten() {
                let s = self.data(*o).arg_level_constraints.clone();
                alc_put_all(&mut ld.arg_level_constraints, &s);
            }
            for r in &a.ranges {
                let s = self.data(*r).arg_level_constraints.clone();
                alc_put_all(&mut ld.arg_level_constraints, &s);
            }
            for (i, o) in a.operands.iter().enumerate() {
                let Some(o) = o else { continue };
                let Some(op_arg) = self.oparg_op(*o) else {
                    continue;
                };
                if !self.is_param(op_arg) {
                    continue;
                }
                let alen = self.arity(op_arg).max(0) as usize;
                for j in 0..alen {
                    let ml = self.min_max_level(op, i, j);
                    alc_put(&mut ld.arg_level_constraints, (op_arg, j), ml);
                }
                for j in 0..a.operands.len() {
                    for k in 0..alen {
                        if self.op_level_cond(op, i, j, k) {
                            if let Some(oj) = a.operands[j] {
                                let l = self.level(oj);
                                alc_put(&mut ld.arg_level_constraints, (op_arg, k), l);
                            }
                        }
                    }
                }
            }
            for &(alp_op, alp_i, _) in &alp_set {
                if let Some(arg) = self.get_arg(&a, alp_op) {
                    self.level_check(arg, itr);
                    let l = self.level(arg);
                    alc_put(&mut ld.arg_level_constraints, (alp_op, alp_i), l);
                }
            }
            // argLevelParams
            ld.arg_level_params = BTreeSet::new();
            for o in a.operands.iter().flatten() {
                let s: Vec<(Id, usize, Id)> =
                    self.data(*o).arg_level_params.iter().copied().collect();
                for alp in s {
                    if all_bound.is_empty() || !all_bound.contains(&alp.2) {
                        ld.arg_level_params.insert(alp);
                    }
                }
            }
            for r in &a.ranges {
                let s: Vec<(Id, usize, Id)> =
                    self.data(*r).arg_level_params.iter().copied().collect();
                ld.arg_level_params.extend(s);
            }
            for &(alp_op, alp_i, alp_param) in &alp_set {
                match self.get_arg(&a, alp_op) {
                    None => match self.get_arg(&a, alp_param) {
                        None => {
                            ld.arg_level_params.insert((alp_op, alp_i, alp_param));
                        }
                        Some(arg) => {
                            self.level_check(arg, itr);
                            let lps: Vec<Id> =
                                self.data(arg).level_params.iter().copied().collect();
                            for p in lps {
                                ld.arg_level_params.insert((alp_op, alp_i, p));
                            }
                        }
                    },
                    Some(arg) => {
                        if let Some(arg_op) = self.oparg_op(arg) {
                            if self.is_param(arg_op) {
                                ld.arg_level_params.insert((arg_op, alp_i, alp_param));
                            }
                        }
                    }
                }
            }
            for (i, o) in a.operands.iter().enumerate() {
                let Some(o) = o else { continue };
                let Some(op_arg) = self.oparg_op(*o) else {
                    continue;
                };
                if !self.is_param(op_arg) {
                    continue;
                }
                let alen = self.arity(op_arg).max(0) as usize;
                for j in 0..a.operands.len() {
                    for k in 0..alen {
                        if self.op_level_cond(op, i, j, k) {
                            if let Some(oj) = a.operands[j] {
                                let lps: Vec<Id> =
                                    self.data(oj).level_params.iter().copied().collect();
                                for p in lps {
                                    ld.arg_level_params.insert((op_arg, k, p));
                                }
                            }
                        }
                    }
                }
            }
        } else {
            // Application of a declared operator.
            self.level_check(op, itr);
            ld.level = self.level(op);
            for o in a.operands.iter().flatten() {
                self.level_check(*o, itr);
                ld.level = ld.level.max(self.level(*o));
            }
            ld.level_params.insert(op);
            ld.all_params.insert(op);
            for o in a.operands.iter().flatten() {
                let d = self.data(*o);
                ld.level_params.extend(d.level_params.iter().copied());
                ld.all_params.extend(d.all_params.iter().copied());
                ld.non_leibniz_params
                    .extend(d.non_leibniz_params.iter().copied());
            }
            for o in a.operands.iter().flatten() {
                let s = self.data(*o).level_constraints.clone();
                lc_put_all(&mut ld.level_constraints, &s);
            }
            for (i, o) in a.operands.iter().enumerate() {
                let Some(o) = o else { continue };
                let l = self.level(*o);
                alc_put(&mut ld.arg_level_constraints, (op, i), l);
                let s = self.data(*o).arg_level_constraints.clone();
                alc_put_all(&mut ld.arg_level_constraints, &s);
            }
            for (i, o) in a.operands.iter().enumerate() {
                let Some(o) = o else { continue };
                let d = self.data(*o);
                let lps: Vec<Id> = d.level_params.iter().copied().collect();
                let alps: Vec<(Id, usize, Id)> = d.arg_level_params.iter().copied().collect();
                for p in lps {
                    ld.arg_level_params.insert((op, i, p));
                }
                ld.arg_level_params.extend(alps);
            }
        }
        // Illegal uses of temporal operators.
        let op_name = self.name(op);
        let arg = |k: usize| a.operands.get(k).copied().flatten();
        match &*op_name {
            "[]" | "<>" => {
                if let Some(x) = arg(0) {
                    if self.level(x) == ACTION_LEVEL {
                        if let Some(xa) = self.opappl(x) {
                            let inner = self.name(xa.op);
                            if &*op_name == "[]" && &*inner != "$SquareAct" {
                                self.err(
                                    4310,
                                    &loc,
                                    "[] followed by action not of form [A]_v.".into(),
                                );
                                correct = false;
                            }
                            if &*op_name == "<>" && &*inner != "$AngleAct" {
                                self.err(
                                    4311,
                                    &loc,
                                    "<> followed by action not of form <<A>>_v.".into(),
                                );
                                correct = false;
                            }
                        }
                    }
                }
            }
            "~>" | "-+->" => {
                let l0 = arg(0).map(|x| self.level(x)).unwrap_or(0);
                let l1 = arg(1).map(|x| self.level(x)).unwrap_or(0);
                if l0 == ACTION_LEVEL || l1 == ACTION_LEVEL {
                    self.err(
                        4312,
                        &loc,
                        "Action used where only temporal formula or state predicate allowed."
                            .into(),
                    );
                    correct = false;
                }
            }
            "\\land" | "\\lor" | "=>" | "\\equiv" | "$ConjList" | "$DisjList" => {
                let mut has_t = false;
                let mut has_a = false;
                for x in a.operands.iter().flatten() {
                    let l = self.level(*x);
                    has_t = has_t || l == TEMPORAL_LEVEL;
                    has_a = has_a || l == ACTION_LEVEL;
                }
                if has_t && has_a {
                    let pop = match &*op_name {
                        "$ConjList" => "Conjunction list",
                        "$DisjList" => "Disjunction list",
                        s => s,
                    }
                    .to_string();
                    self.err(
                        4313,
                        &loc,
                        format!("{} has both temporal formula and action as arguments.", pop),
                    );
                    correct = false;
                }
            }
            _ => {}
        }
        if ld.level == TEMPORAL_LEVEL
            && (&*op_name == "$BoundedExists" || &*op_name == "$BoundedForall")
        {
            for r in &a.ranges {
                if self.level(*r) == ACTION_LEVEL {
                    let rl = self.nodes[*r].loc.clone();
                    self.err(
                        4314,
                        &rl,
                        "Action-level bound of quantified temporal formula.".into(),
                    );
                    correct = false;
                }
            }
        }
        let n = &mut self.nodes[id];
        n.ld = ld;
        n.correct = correct;
        correct
    }

    fn check_opdef(&mut self, id: Id, itr: i32) -> bool {
        let d = self.opdef(id).unwrap();
        let in_rec_section = d.in_recursive_section;
        let kind = d.kind;
        let n = &self.nodes[id];
        if n.checked >= itr || (!in_rec_section && n.checked > 0) {
            return n.correct;
        }
        self.nodes[id].checked = itr;
        if kind == DefKind::NumberedProofStep {
            let step = self.opdef(id).unwrap().step_node;
            let Some(step) = step else { return true };
            let c = self.level_check(step, itr);
            self.nodes[id].correct = c;
            // levelCheckSubnodes (guarded by the already-set levelChecked).
            return self.nodes[id].correct;
        }
        let d = self.opdef(id).unwrap().clone();
        let Some(body) = d.body else {
            return self.nodes[id].correct;
        };
        let correct = self.level_check(body, itr);
        self.nodes[id].correct = correct;
        let body_level = self.level(body);
        let bd = self.data(body).clone();
        let mut d = d;
        let mut ld = std::mem::take(&mut self.nodes[id].ld);
        ld.level = ld.level.max(body_level);
        for (i, p) in d.params.iter().enumerate() {
            if let Some(pl) = bd.level_constraints.get(p) {
                d.max_levels[i] = d.max_levels[i].min(*pl);
            }
        }
        for (i, p) in d.params.iter().enumerate() {
            if bd.level_params.contains(p) {
                d.weights[i] = d.weights[i].max(1);
            }
        }
        let np = d.params.len();
        let mut mml = vec![];
        for i in 0..np {
            let alen = self.arity(d.params[i]).max(0) as usize;
            let mut row = vec![];
            for j in 0..alen {
                row.push(
                    bd.arg_level_constraints
                        .get(&(d.params[i], j))
                        .copied()
                        .unwrap_or(MIN_LEVEL),
                );
            }
            mml.push(row);
        }
        d.min_max_level = Some(mml);
        let mut olc = vec![];
        for i in 0..np {
            let alen = self.arity(d.params[i]).max(0) as usize;
            let mut rowi = vec![];
            for j in 0..np {
                let mut rowj = vec![];
                for k in 0..alen {
                    rowj.push(bd.arg_level_params.contains(&(d.params[i], k, d.params[j])));
                }
                rowi.push(rowj);
            }
            olc.push(rowi);
        }
        d.op_level_cond = Some(olc);
        ld.level_params.extend(bd.level_params.iter().copied());
        ld.all_params.extend(bd.all_params.iter().copied());
        ld.non_leibniz_params
            .extend(bd.non_leibniz_params.iter().copied());
        for (i, p) in d.params.iter().enumerate() {
            ld.level_params.remove(p);
            ld.all_params.remove(p);
            if ld.non_leibniz_params.contains(p) {
                ld.non_leibniz_params.remove(p);
                d.is_leibniz_arg[i] = false;
                d.is_leibniz = false;
            }
        }
        ld.level_constraints = bd.level_constraints.clone();
        for p in &d.params {
            ld.level_constraints.remove(p);
        }
        ld.arg_level_constraints = bd.arg_level_constraints.clone();
        for p in &d.params {
            let alen = self.arity(*p).max(0) as usize;
            for j in 0..alen {
                ld.arg_level_constraints.remove(&(*p, j));
            }
        }
        for alp in &bd.arg_level_params {
            if !d.params.contains(&alp.0) || !d.params.contains(&alp.2) {
                ld.arg_level_params.insert(*alp);
            }
        }
        let n = &mut self.nodes[id];
        n.ld = ld;
        if let NK::OpDef(x) = &mut n.kind {
            **x = d;
        }
        n.correct
    }

    fn check_thmdef(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return self.nodes[id].correct;
        }
        self.nodes[id].checked = itr;
        let mut d = self.thmdef(id).unwrap().clone();
        let np = d.params.len();
        d.max_levels = vec![MAX_LEVEL; np];
        d.weights = vec![0; np];
        for i in 0..np {
            d.is_leibniz = true;
            let mut v = vec![false; np];
            v[i] = true;
            d.is_leibniz_arg = Some(v);
        }
        let Some(body) = d.body else {
            return true;
        };
        let correct = self.level_check(body, itr);
        let bd = self.data(body).clone();
        let mut ld = std::mem::take(&mut self.nodes[id].ld);
        ld.level = self.level(body);
        for (i, p) in d.params.iter().enumerate() {
            if let Some(pl) = bd.level_constraints.get(p) {
                d.max_levels[i] = *pl;
            }
        }
        let mut mml = vec![];
        for i in 0..np {
            let alen = self.arity(d.params[i]).max(0) as usize;
            let mut row = vec![];
            for j in 0..alen {
                row.push(
                    bd.arg_level_constraints
                        .get(&(d.params[i], j))
                        .copied()
                        .unwrap_or(MIN_LEVEL),
                );
            }
            mml.push(row);
        }
        d.min_max_level = Some(mml);
        let mut olc = vec![];
        for i in 0..np {
            let alen = self.arity(d.params[i]).max(0) as usize;
            let mut rowi = vec![];
            for j in 0..np {
                let mut rowj = vec![];
                for k in 0..alen {
                    rowj.push(bd.arg_level_params.contains(&(d.params[i], k, d.params[j])));
                }
                rowi.push(rowj);
            }
            olc.push(rowi);
        }
        d.op_level_cond = Some(olc);
        ld.level_params.extend(bd.level_params.iter().copied());
        ld.all_params.extend(bd.all_params.iter().copied());
        ld.non_leibniz_params
            .extend(bd.non_leibniz_params.iter().copied());
        for (i, p) in d.params.iter().enumerate() {
            ld.level_params.remove(p);
            ld.all_params.remove(p);
            if ld.non_leibniz_params.contains(p) {
                ld.non_leibniz_params.remove(p);
                if let Some(v) = d.is_leibniz_arg.as_mut() {
                    v[i] = false;
                }
                d.is_leibniz = false;
            }
        }
        ld.level_constraints = bd.level_constraints.clone();
        for p in &d.params {
            ld.level_constraints.remove(p);
        }
        ld.arg_level_constraints = bd.arg_level_constraints.clone();
        for p in &d.params {
            let alen = self.arity(*p).max(0) as usize;
            for j in 0..alen {
                ld.arg_level_constraints.remove(&(*p, j));
            }
        }
        for alp in &bd.arg_level_params {
            if !d.params.contains(&alp.0) || !d.params.contains(&alp.2) {
                ld.arg_level_params.insert(*alp);
            }
        }
        let n = &mut self.nodes[id];
        n.ld = ld;
        n.correct = correct;
        if let NK::ThmDef(x) = &mut n.kind {
            **x = d;
        }
        correct
    }

    fn check_letin(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return self.nodes[id].correct;
        }
        self.nodes[id].checked = itr;
        let (defs, insts, body) = match &self.nodes[id].kind {
            NK::LetIn {
                defs, insts, body, ..
            } => (defs.clone(), insts.clone(), *body),
            _ => unreachable!(),
        };
        let is_inst =
            |g: &Graph, d: Id| matches!(g.opdef(d).map(|x| x.kind), Some(DefKind::ModuleInstance));
        let mut correct = true;
        for &d in &defs {
            if !is_inst(self, d) && !self.level_check(d, itr) {
                correct = false;
            }
        }
        if !self.level_check(body, itr) {
            correct = false;
        }
        for &i in &insts {
            if !self.level_check(i, itr) {
                correct = false;
            }
        }
        let mut ld = std::mem::take(&mut self.nodes[id].ld);
        ld.level = self.level(body);
        let bd = self.data(body).clone();
        ld.level_params = bd.level_params.clone();
        ld.all_params = bd.all_params.clone();
        lc_put_all(&mut ld.level_constraints, &bd.level_constraints);
        for &d in &defs {
            if !is_inst(self, d) {
                let s = self.data(d).level_constraints.clone();
                lc_put_all(&mut ld.level_constraints, &s);
            }
        }
        alc_put_all(&mut ld.arg_level_constraints, &bd.arg_level_constraints);
        for &d in &defs {
            if !is_inst(self, d) {
                let s = self.data(d).arg_level_constraints.clone();
                alc_put_all(&mut ld.arg_level_constraints, &s);
            }
        }
        ld.arg_level_params
            .extend(bd.arg_level_params.iter().copied());
        for &d in &defs {
            if !is_inst(self, d) {
                let params = match &self.nodes[d].kind {
                    NK::OpDef(x) => x.params.clone(),
                    _ => vec![],
                };
                let s: Vec<(Id, usize, Id)> =
                    self.data(d).arg_level_params.iter().copied().collect();
                for alp in s {
                    if !params.contains(&alp.0) && !params.contains(&alp.2) {
                        ld.arg_level_params.insert(alp);
                    }
                }
            }
        }
        for &i in &insts {
            let s: Vec<(Id, usize, Id)> = self.data(i).arg_level_params.iter().copied().collect();
            ld.arg_level_params.extend(s);
        }
        let n = &mut self.nodes[id];
        n.ld = ld;
        n.correct = correct;
        correct
    }

    fn check_label(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return true;
        }
        self.nodes[id].checked = itr;
        let (params, body) = match &self.nodes[id].kind {
            NK::Label(l) => (l.params.clone(), l.body),
            _ => unreachable!(),
        };
        for p in params {
            self.level_check(p, itr);
        }
        self.level_check(body, itr)
    }

    fn get_sub(substs: &[(Id, Id)], param: Id) -> Option<Id> {
        substs.iter().find(|(d, _)| *d == param).map(|(_, e)| *e)
    }

    fn param_set(&self, param: Id, substs: &[(Id, Id)]) -> BTreeSet<Id> {
        match Self::get_sub(substs, param) {
            Some(e) => self.data(e).level_params.clone(),
            None => [param].into_iter().collect(),
        }
    }

    fn all_param_set(&self, param: Id, substs: &[(Id, Id)]) -> BTreeSet<Id> {
        match Self::get_sub(substs, param) {
            Some(e) => self.data(e).all_params.clone(),
            None => [param].into_iter().collect(),
        }
    }

    /// `Subst.getSubLCSet`.
    fn sub_lc_set(
        &mut self,
        body: &LevelData,
        substs: &[(Id, Id)],
        is_constant: bool,
        itr: i32,
    ) -> BTreeMap<Id, u8> {
        let mut res = BTreeMap::new();
        for (&param, &plevel) in &body.level_constraints {
            let mut plevel = plevel;
            if !is_constant {
                match self.nodes[param].kind {
                    NK::Decl(DeclKind::Constant) => plevel = CONSTANT_LEVEL,
                    NK::Decl(DeclKind::Variable) => plevel = VARIABLE_LEVEL,
                    _ => {}
                }
            }
            for p in self.param_set(param, substs) {
                lc_put(&mut res, p, plevel);
            }
        }
        for &(alp_op, alp_i, alp_param) in &body.arg_level_params {
            if let Some(sub) = Self::get_sub(substs, alp_op) {
                if let Some(sub_op) = self.oparg_op(sub) {
                    if matches!(self.nodes[sub_op].kind, NK::OpDef(_)) {
                        self.level_check(sub_op, itr);
                        let mlevel = self.max_level(sub_op, alp_i);
                        for p in self.param_set(alp_param, substs) {
                            lc_put(&mut res, p, mlevel);
                        }
                    }
                }
            }
        }
        res
    }

    /// `Subst.getSubALCSet`.
    fn sub_alc_set(
        &mut self,
        body: &LevelData,
        substs: &[(Id, Id)],
        itr: i32,
    ) -> BTreeMap<(Id, usize), u8> {
        let mut res = BTreeMap::new();
        for (&(param, pos), &plevel) in &body.arg_level_constraints {
            match Self::get_sub(substs, param) {
                None => alc_put(&mut res, (param, pos), plevel),
                Some(sub) => {
                    if let Some(sub_op) = self.oparg_op(sub) {
                        if self.is_param(sub_op) {
                            alc_put(&mut res, (sub_op, pos), plevel);
                        }
                    }
                }
            }
        }
        for &(alp_op, alp_i, alp_param) in &body.arg_level_params {
            if let Some(sub_param) = Self::get_sub(substs, alp_param) {
                let op = match Self::get_sub(substs, alp_op) {
                    None => Some(alp_op),
                    Some(s) => self.oparg_op(s),
                };
                if let Some(op) = op {
                    if self.is_param(op) {
                        self.level_check(sub_param, itr);
                        let l = self.level(sub_param);
                        alc_put(&mut res, (op, alp_i), l);
                    }
                }
            }
        }
        res
    }

    /// `Subst.getSubALPSet`.
    fn sub_alp_set(&self, body: &LevelData, substs: &[(Id, Id)]) -> BTreeSet<(Id, usize, Id)> {
        let mut res = BTreeSet::new();
        for &(alp_op, alp_i, alp_param) in &body.arg_level_params {
            match Self::get_sub(substs, alp_op) {
                None => {
                    res.insert((alp_op, alp_i, alp_param));
                }
                Some(sub) => {
                    if let Some(sub_op) = self.oparg_op(sub) {
                        if self.is_param(sub_op) {
                            for p in self.param_set(alp_param, substs) {
                                res.insert((sub_op, alp_i, p));
                            }
                        }
                    }
                }
            }
        }
        res
    }

    fn check_substin(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return self.nodes[id].correct;
        }
        self.nodes[id].checked = itr;
        let (substs, body, module, ap) = match &self.nodes[id].kind {
            NK::SubstIn {
                substs,
                body,
                module,
                ap,
            } => (substs.clone(), *body, *module, *ap),
            _ => unreachable!(),
        };
        let mut correct = true;
        if !self.level_check(body, itr) {
            correct = false;
        }
        for (_, e) in substs.iter() {
            if !self.level_check(*e, itr) {
                correct = false;
            }
        }
        let bd = self.data(body).clone();
        let mut ld = std::mem::take(&mut self.nodes[id].ld);
        ld.level = self.level(body);
        for (d, e) in substs.iter() {
            if bd.level_params.contains(d) {
                ld.level = ld.level.max(self.level(*e));
            }
        }
        for p in &bd.level_params {
            let s = self.param_set(*p, &substs);
            ld.level_params.extend(s);
        }
        if ap {
            for p in &bd.all_params {
                let s = self.all_param_set(*p, &substs);
                ld.all_params.extend(s);
            }
        } else {
            ld.all_params = bd.all_params.clone();
            ld.non_leibniz_params = bd.non_leibniz_params.clone();
            for (d, e) in substs.iter() {
                if ld.all_params.contains(d) {
                    ld.all_params.remove(d);
                    let ed = self.data(*e);
                    ld.all_params.extend(ed.all_params.iter().copied());
                    ld.non_leibniz_params
                        .extend(ed.non_leibniz_params.iter().copied());
                    if ld.non_leibniz_params.contains(d) {
                        ld.non_leibniz_params.remove(d);
                        let ed = self.data(*e);
                        ld.non_leibniz_params.extend(ed.all_params.iter().copied());
                    }
                }
            }
        }
        let is_constant = self.is_constant(module);
        ld.level_constraints = self.sub_lc_set(&bd, &substs, is_constant, itr);
        ld.arg_level_constraints = self.sub_alc_set(&bd, &substs, itr);
        ld.arg_level_params = self.sub_alp_set(&bd, &substs);
        let n = &mut self.nodes[id];
        n.ld = ld;
        n.correct = correct;
        correct
    }

    fn check_at(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return true;
        }
        self.nodes[id].checked = itr;
        let (except, comp) = match &self.nodes[id].kind {
            NK::At { except, comp } => (*except, *comp),
            _ => unreachable!(),
        };
        let args: Vec<Option<Id>> = self
            .opappl(except)
            .map(|a| a.operands.clone())
            .unwrap_or_default();
        let mut ld = LevelData::default();
        let mut considered = vec![];
        if let Some(Some(a0)) = args.first() {
            self.level_check(*a0, itr);
            ld.level = self.level(*a0);
            considered.push(*a0);
        }
        for a in args.iter().skip(1).flatten() {
            self.level_check(*a, itr);
            if *a == comp {
                break;
            }
            ld.level = ld.level.max(self.level(*a));
            considered.push(*a);
        }
        for c in considered {
            let d = self.data(c);
            ld.level_params.extend(d.level_params.iter().copied());
            ld.all_params.extend(d.all_params.iter().copied());
            lc_put_all(&mut ld.level_constraints, &d.level_constraints.clone());
            alc_put_all(
                &mut ld.arg_level_constraints,
                &d.arg_level_constraints.clone(),
            );
            let d = self.data(c);
            ld.arg_level_params
                .extend(d.arg_level_params.iter().copied());
        }
        self.nodes[id].ld = ld;
        true
    }

    fn check_ap(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return self.nodes[id].correct;
        }
        self.nodes[id].checked = itr;
        let (assumes, prove) = match &self.nodes[id].kind {
            NK::AssumeProve(a) => (a.assumes.clone(), a.prove),
            _ => unreachable!(),
        };
        let mut correct = true;
        for &a in &assumes {
            if !self.level_check(a, itr) {
                correct = false;
            }
        }
        self.level_check(prove, itr);
        let mut ld = std::mem::take(&mut self.nodes[id].ld);
        ld.level = self.level(prove);
        for &a in &assumes {
            self.level_check(a, itr);
            ld.level = ld.level.max(self.level(a));
        }
        let mut subs = vec![prove];
        subs.extend(assumes.iter().copied());
        for &s in &subs {
            let d = self.data(s);
            ld.level_params.extend(d.level_params.iter().copied());
            ld.all_params.extend(d.all_params.iter().copied());
        }
        for &s in &subs {
            let c = self.data(s).level_constraints.clone();
            lc_put_all(&mut ld.level_constraints, &c);
        }
        for &s in &subs {
            let c = self.data(s).arg_level_constraints.clone();
            alc_put_all(&mut ld.arg_level_constraints, &c);
        }
        for &s in &subs {
            let c: Vec<(Id, usize, Id)> = self.data(s).arg_level_params.iter().copied().collect();
            ld.arg_level_params.extend(c);
        }
        if correct {
            self.add_temporal_constraint_to_constants(&mut ld);
        }
        let n = &mut self.nodes[id];
        n.ld = ld;
        n.correct = correct;
        correct
    }

    fn add_temporal_constraint_to_constants(&self, ld: &mut LevelData) {
        let lps: Vec<Id> = ld.level_params.iter().copied().collect();
        for p in lps {
            if self.is_const_decl(p) {
                lc_put(&mut ld.level_constraints, p, ACTION_LEVEL);
            }
        }
    }

    fn check_newsymb(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return self.nodes[id].correct;
        }
        self.nodes[id].checked = itr;
        let (decl, set) = match &self.nodes[id].kind {
            NK::NewSymb { decl, set } => (*decl, *set),
            _ => unreachable!(),
        };
        let decl_lc = self.level_check(decl, itr);
        let mut level = self.level(decl);
        let mut correct = self.nodes[id].correct;
        if let Some(s) = set {
            correct = self.level_check(s, itr);
            level = level.max(self.level(s));
            if level == TEMPORAL_LEVEL {
                correct = false;
                let loc = self.nodes[id].loc.clone();
                self.err(
                    4356,
                    &loc,
                    "Level error:\nTemporal formula used as set.".into(),
                );
            }
        }
        correct = correct && decl_lc;
        let mut ld = LevelData {
            level,
            ..Default::default()
        };
        if let Some(s) = set {
            let d = self.data(s);
            ld.level_params = d.level_params.clone();
            ld.all_params = d.all_params.clone();
            ld.level_constraints = d.level_constraints.clone();
            ld.arg_level_constraints = d.arg_level_constraints.clone();
            ld.arg_level_params = d.arg_level_params.clone();
        }
        let n = &mut self.nodes[id];
        n.ld = ld;
        n.correct = correct;
        correct
    }

    fn check_theorem(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].own_checked >= itr {
            return true;
        }
        self.nodes[id].own_checked = itr;
        let (def, body, proof) = match &self.nodes[id].kind {
            NK::Theorem { def, body, proof } => (*def, *body, *proof),
            _ => unreachable!(),
        };
        let mut sub = vec![def.unwrap_or(body)];
        if let Some(p) = proof {
            sub.push(p);
        }
        let ret = self.check_subnodes(id, itr, &sub);
        if let Some(a) = self.opappl(body) {
            let a = a.clone();
            if &*self.name(a.op) == "$Pick" && self.nodes[body].ld.level == TEMPORAL_LEVEL {
                for r in &a.ranges {
                    if self.level(*r) != CONSTANT_LEVEL {
                        let rl = self.nodes[*r].loc.clone();
                        self.err(4354, &rl, "Non-constant bound of temporal PICK.".into());
                    }
                }
            }
        }
        if self.nodes[body].ld.level == TEMPORAL_LEVEL {
            self.level_check_temporal(proof);
        }
        ret
    }

    /// `TheoremNode.LevelCheckTemporal`.
    fn level_check_temporal(&mut self, pn: Option<Id>) {
        let Some(pn) = pn else { return };
        let steps = match &self.nodes[pn].kind {
            NK::NonLeafProof { steps, .. } => steps.clone(),
            _ => return,
        };
        for s in steps {
            let NK::Theorem { body, proof, .. } = &self.nodes[s].kind else {
                continue;
            };
            let (body, proof) = (*body, *proof);
            let Some(a) = self.opappl(body) else { continue };
            let name = self.name(a.op);
            match &*name {
                "$Take" | "$Witness" | "$Have" => {
                    if self.level(body) != CONSTANT_LEVEL {
                        let l = self.nodes[body].loc.clone();
                        self.err(
                            4352,
                            &l,
                            "Non-constant TAKE, WITNESS, or HAVE for temporal goal.".into(),
                        );
                    }
                }
                "$Pfcase" => {
                    if self.level(body) != CONSTANT_LEVEL {
                        let l = self.nodes[body].loc.clone();
                        self.err(4353, &l, "Non-constant CASE for temporal goal.".into());
                    }
                    self.level_check_temporal(proof);
                }
                "$Qed" => self.level_check_temporal(proof),
                _ => {}
            }
        }
    }

    fn check_assume(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].own_checked >= itr {
            return true;
        }
        self.nodes[id].own_checked = itr;
        let (expr, def) = match &self.nodes[id].kind {
            NK::Assume { expr, def } => (*expr, *def),
            _ => unreachable!(),
        };
        let mut res = self.level_check(expr, itr);
        if let Some(d) = def {
            res = self.level_check(d, itr) && res;
        }
        if self.level(expr) != CONSTANT_LEVEL {
            let loc = self.nodes[id].loc.clone();
            let l = self.level(expr);
            self.err(
                4206,
                &loc,
                format!(
                    "Level error: assumptions must be level 0 (Constant), \nbut this one has level {}.",
                    l
                ),
            );
        }
        res
    }

    fn check_instance(&mut self, id: Id, itr: i32) -> bool {
        if self.nodes[id].checked >= itr {
            return self.nodes[id].correct;
        }
        self.nodes[id].checked = itr;
        let (module, substs, params) = match &self.nodes[id].kind {
            NK::Instance {
                module,
                substs,
                params,
            } => (*module, substs.clone(), params.clone()),
            _ => unreachable!(),
        };
        let loc = self.nodes[id].loc.clone();
        let mod_name = self.mods[module].name.clone();
        let mut ld = LevelData::default();
        let mut correct = true;
        if !self.check_module(module, itr) {
            correct = false;
        }
        for (_, e) in substs.iter() {
            if !self.level_check(*e, itr) {
                correct = false;
            }
        }
        for &(mparam, mexp) in substs.iter() {
            self.level_check(mexp, itr);
            if !self.is_constant(module) && self.level(mexp) > self.level(mparam) {
                if self.level_check(mexp, itr) {
                    let pl = self.level(mparam);
                    let pn = self.name(mparam);
                    self.err(
                        4245,
                        &loc,
                        format!(
                            "Level error in instantiating module '{}':\nThe level of the expression or operator substituted for '{}' \nmust be at most {}.",
                            mod_name, pn, pl
                        ),
                    );
                }
                correct = false;
            }
            if let Some(op) = self.oparg_op(mexp) {
                if let Some(d) = self.opdef(op) {
                    if matches!(d.kind, DefKind::UserDefined | DefKind::BuiltIn) && !d.is_leibniz {
                        let pn = self.name(mparam);
                        self.err(
                            4244,
                            &loc,
                            format!(
                                "Error in instantiating module '{}':\n A non-Leibniz operator substituted for '{}'.",
                                mod_name, pn
                            ),
                        );
                    }
                }
            }
        }
        let mld = self.mods[module].ld.clone();
        for &(mparam, mexp) in substs.iter() {
            if let Some(&plevel) = mld.level_constraints.get(&mparam) {
                if self.level(mexp) > plevel {
                    if self.level_check(mexp, itr) {
                        let pn = self.name(mparam);
                        self.err(
                            4245,
                            &loc,
                            format!(
                                "Level error in instantiating module '{}':\nThe level of the expression or operator substituted for '{}' \nmust be at most {}.",
                                mod_name, pn, plevel
                            ),
                        );
                    }
                    correct = false;
                }
            }
            let alen = self.arity(mparam).max(0) as usize;
            if alen > 0 {
                if let Some(op_def) = self.oparg_op(mexp) {
                    if matches!(self.nodes[op_def].kind, NK::OpDef(_)) {
                        for j in 0..alen {
                            let alevel = mld.arg_level_constraints.get(&(mparam, j)).copied();
                            let op_def_lc = self.level_check(op_def, itr);
                            if let Some(alevel) = alevel {
                                if self.max_level(op_def, j) < alevel {
                                    if op_def_lc {
                                        let on = self.name(op_def);
                                        self.err(
                                            4246,
                                            &loc,
                                            format!(
                                                "Level error in instantiating module '{}':\nThe level of the argument {} of the operator {} \nmust be at least {}.",
                                                mod_name,
                                                j + 1,
                                                on,
                                                alevel
                                            ),
                                        );
                                    }
                                    correct = false;
                                }
                            }
                        }
                    }
                }
            }
        }
        for &(alp_op, alp_i, alp_param) in &mld.arg_level_params {
            for &(pi, ei) in substs.iter() {
                for &(pj, ej) in substs.iter() {
                    if alp_op == pi && alp_param == pj {
                        let Some(op) = self.oparg_op(ei) else {
                            continue;
                        };
                        let op_lc = self.level_check(op, itr);
                        if matches!(self.nodes[op].kind, NK::OpDef(_))
                            && self.level(ej) > self.max_level(op, alp_i)
                        {
                            if op_lc && self.level_check(ej, itr) {
                                let pn = self.name(pi);
                                let ml = self.max_level(op, alp_i);
                                self.err(
                                    4247,
                                    &loc,
                                    format!(
                                        "Level error when instantiating module '{}':\nThe level of the argument {} of the operator {}' \nmust be at most {}.",
                                        mod_name, alp_i, pn, ml
                                    ),
                                );
                            }
                            correct = false;
                        }
                    }
                }
            }
        }
        let is_constant = self.is_constant(module);
        let lc_set = self.sub_lc_set(&mld, &substs, is_constant, itr);
        for (p, l) in lc_set {
            if !params.contains(&p) {
                lc_put(&mut ld.level_constraints, p, l);
            }
        }
        for (_, e) in substs.iter() {
            let s = self.data(*e).level_constraints.clone();
            for (p, l) in s {
                if !params.contains(&p) {
                    lc_put(&mut ld.level_constraints, p, l);
                }
            }
        }
        let alc_set = self.sub_alc_set(&mld, &substs, itr);
        for (k, l) in alc_set {
            if !params.contains(&k.0) {
                alc_put(&mut ld.arg_level_constraints, k, l);
            }
        }
        for (_, e) in substs.iter() {
            let s = self.data(*e).arg_level_constraints.clone();
            for (k, l) in s {
                if !params.contains(&k.0) {
                    alc_put(&mut ld.arg_level_constraints, k, l);
                }
            }
        }
        let alp_set = self.sub_alp_set(&mld, &substs);
        for alp in alp_set {
            if !params.contains(&alp.0) && !params.contains(&alp.2) {
                ld.arg_level_params.insert(alp);
            }
        }
        for (_, e) in substs.iter() {
            let s: Vec<(Id, usize, Id)> = self.data(*e).arg_level_params.iter().copied().collect();
            for alp in s {
                if !params.contains(&alp.0) && !params.contains(&alp.2) {
                    ld.arg_level_params.insert(alp);
                }
            }
        }
        let n = &mut self.nodes[id];
        n.ld = ld;
        n.correct = correct;
        correct
    }

    // --------------------------------------------------------------- modules

    /// `ModuleNode.levelCheck(itr)`.
    pub fn check_module(&mut self, m: ModId, itr: i32) -> bool {
        if self.mods[m].checked >= itr {
            return self.mods[m].correct;
        }
        self.mods[m].checked = itr;
        let rec = self.mods[m].rec_section.clone();
        let mut first = 0;
        while first < rec.len() {
            let mut cur_idx = first;
            let cur_section = self.opdef(rec[cur_idx]).unwrap().recursive_section;
            loop {
                let cur = rec[cur_idx];
                let in_rec = self.opdef(cur).unwrap().in_recursive;
                if in_rec {
                    self.nodes[cur].checked = 1;
                    let ar = self.arity(cur).max(0) as usize;
                    let d = self.opdef_mut(cur).unwrap();
                    for i in 0..ar {
                        if i < d.max_levels.len() {
                            d.max_levels[i] = ACTION_LEVEL;
                            d.weights[i] = 1;
                        }
                    }
                } else {
                    self.nodes[cur].checked = 0;
                }
                cur_idx += 1;
                if cur_idx < rec.len() {
                    if self.opdef(rec[cur_idx]).unwrap().recursive_section != cur_section {
                        break;
                    }
                } else {
                    break;
                }
            }
            let mut max_rec_level = CONSTANT_LEVEL;
            let mut rec_lp = BTreeSet::new();
            let mut rec_ap = BTreeSet::new();
            for &cur in &rec[first..cur_idx] {
                let in_rec = self.opdef(cur).unwrap().in_recursive;
                if in_rec {
                    self.nodes[cur].checked = 0;
                }
                self.level_check(cur, 1);
                if in_rec {
                    let ar = self.arity(cur).max(0) as usize;
                    for j in 0..ar {
                        let ml = self.opdef(cur).unwrap().max_levels.get(j).copied();
                        if ml.map(|x| x < ACTION_LEVEL).unwrap_or(false) {
                            let loc = self.nodes[cur].loc.clone();
                            let name = self.name(cur);
                            self.err(
                                4290,
                                &loc,
                                format!(
                                    "Argument {} of recursive operator {} is primed",
                                    j + 1,
                                    name
                                ),
                            );
                        }
                    }
                    max_rec_level = max_rec_level.max(self.nodes[cur].ld.level);
                    rec_lp.extend(self.nodes[cur].ld.level_params.iter().copied());
                    rec_ap.extend(self.nodes[cur].ld.all_params.iter().copied());
                }
            }
            for &cur in &rec[first..cur_idx] {
                if self.opdef(cur).unwrap().in_recursive {
                    self.nodes[cur].checked = 2;
                }
                let n = &mut self.nodes[cur];
                n.ld.level = n.ld.level.max(max_rec_level);
                n.ld.level_params.extend(rec_lp.iter().copied());
                n.ld.all_params.extend(rec_ap.iter().copied());
            }
            for &cur in &rec[first..cur_idx] {
                if self.opdef(cur).unwrap().in_recursive {
                    self.nodes[cur].checked = 1;
                }
                self.level_check(cur, 2);
            }
            first = cur_idx;
        }
        let mut correct = true;
        let inner = self.mods[m].inner.clone();
        for i in inner {
            if !self.check_module(i, 1) {
                correct = false;
            }
        }
        let op_defs = self.mods[m].op_defs.clone();
        for &d in &op_defs {
            if !self.level_check(d, 1) {
                correct = false;
            }
        }
        let thm_defs = self.mods[m].thm_defs.clone();
        for &d in &thm_defs {
            if !self.level_check(d, 1) {
                correct = false;
            }
        }
        let top = self.mods[m].top_level.clone();
        for &t in &top {
            if !self.level_check(t, 1) {
                correct = false;
            }
        }
        let mut ld = std::mem::take(&mut self.mods[m].ld);
        let decls = self.mods[m].constant_decls.clone();
        for &d in &decls {
            ld.level_params.insert(d);
            ld.all_params.insert(d);
        }
        self.mods[m].correct = correct;
        self.mods[m].ld = ld;
        let constant = self.is_constant(m);
        let mut ld = std::mem::take(&mut self.mods[m].ld);
        if !constant {
            for &d in &decls {
                lc_put(&mut ld.level_constraints, d, CONSTANT_LEVEL);
            }
        }
        for &d in &op_defs {
            let dd = self.data(d).clone();
            lc_put_all(&mut ld.level_constraints, &dd.level_constraints);
            alc_put_all(&mut ld.arg_level_constraints, &dd.arg_level_constraints);
            let params = self.params_of(d);
            for alp in dd.arg_level_params {
                if !params.contains(&alp.0) && !params.contains(&alp.2) {
                    ld.arg_level_params.insert(alp);
                }
            }
        }
        for &t in &top {
            let td = self.data(t).clone();
            lc_put_all(&mut ld.level_constraints, &td.level_constraints);
            alc_put_all(&mut ld.arg_level_constraints, &td.arg_level_constraints);
            ld.arg_level_params.extend(td.arg_level_params);
        }
        self.mods[m].ld = ld;
        correct
    }

    /// `ModuleNode.isConstant()`.
    pub fn is_constant(&mut self, m: ModId) -> bool {
        if !self.mods[m].variable_decls.is_empty() {
            return false;
        }
        self.check_module(m, 1);
        let op_defs = self.mods[m].op_defs.clone();
        for d in op_defs {
            if let Some(od) = self.opdef(d) {
                if od.kind == DefKind::ModuleInstance {
                    continue;
                }
                if let Some(b) = od.body {
                    if self.level(b) != CONSTANT_LEVEL {
                        return false;
                    }
                }
            }
        }
        let thms = self.mods[m].theorems.clone();
        for t in thms {
            if self.nodes[t].ld.level != CONSTANT_LEVEL {
                return false;
            }
        }
        true
    }
}

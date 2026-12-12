//! Opt-in semantic analysis: a partial port of SANY's `tla2sany/semantic`
//! (`Generator`, `SymbolTable`, `Context`, level checking in `OpApplNode` /
//! `LevelNode`) and of the module-loading errors of `modanalyzer`.
//!
//! The analysis reports SANY's error codes (`ErrorCode.java`) and message
//! texts for the checks it implements:
//!
//! * name resolution (4200 unknown operator, 4203 incomplete operator name),
//! * redefinition (4201, 4202 built-in), EXTENDS unification (4224 / 4800),
//!   INSTANCE unification (4801), module redefinition (4223),
//! * arities of operator applications (4204), higher-order arguments
//!   (4270, 4271, 4275), function applications (4260),
//! * INSTANCE substitutions (4240, 4241, 4242, 4243),
//! * `@` outside EXCEPT (4261), duplicate record fields (4262) and the
//!   linter's record-field/definition clash warning (4802),
//! * RECURSIVE declarations (4291, 4292),
//! * module loading: missing module (4220), file/module name mismatch (4221),
//!   circular dependencies (4222),
//! * a simplified level checker: 4205 (argument level exceeds the
//!   operator's maximum), 4206 (non-constant ASSUME), 4290 (primed parameter
//!   of a recursive operator), 4310/4311 (`[]A` / `<>A` with an action not of
//!   the form `[A]_v` / `<<A>>_v`), 4312 (`~>`/`-+->` with an action), 4313
//!   (mixed action/temporal arguments of a logical operator), 4314/4315
//!   (quantifier bound levels).
//!
//! Levels are computed with a simplification of SANY's algorithm: the level
//! of an application of a user-defined operator is the maximum of the level
//! of its body (parameters taken as constants) and of the arguments for the
//! parameters that occur in the body.
//!
//! Not implemented (see `docs/SANY_STATUS.md`): labels and positional
//! subexpression selectors (4330-4337 and resolution of `Op!1` / `Op!lab`),
//! proof-specific checks (4350-4357), level parameters / Leibniz checks of
//! INSTANCE (4244-4247, 4272-4274), RECURSIVE inside LET (4293, 4294 and
//! LET-level 4291/4292 because the AST does not keep LET-level RECURSIVE
//! declarations), and PlusCal checksum warnings (4803-4805).

use crate::ast::*;
use crate::ModuleSet;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

// ------------------------------------------------------------------ errors

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorLevel {
    Warning,
    Error,
}

/// SANY error codes (`tla2sany.semantic.ErrorCode`, standard values).
pub mod code {
    pub const INTERNAL_ERROR: u32 = 4003;
    pub const SYMBOL_UNDEFINED: u32 = 4200;
    pub const SYMBOL_REDEFINED: u32 = 4201;
    pub const BUILT_IN_SYMBOL_REDEFINED: u32 = 4202;
    pub const OPERATOR_NAME_INCOMPLETE: u32 = 4203;
    pub const OPERATOR_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS: u32 = 4204;
    pub const OPERATOR_LEVEL_CONSTRAINTS_EXCEEDED: u32 = 4205;
    pub const ASSUMPTION_IS_NOT_CONSTANT: u32 = 4206;
    pub const MODULE_FILE_CANNOT_BE_FOUND: u32 = 4220;
    pub const MODULE_NAME_DIFFERENT_FROM_FILE_NAME: u32 = 4221;
    pub const MODULE_DEPENDENCIES_ARE_CIRCULAR: u32 = 4222;
    pub const MODULE_REDEFINED: u32 = 4223;
    pub const EXTENDED_MODULES_SYMBOL_UNIFICATION_CONFLICT: u32 = 4224;
    pub const INSTANCE_SUBSTITUTION_MISSING_SYMBOL: u32 = 4240;
    pub const INSTANCE_SUBSTITUTION_SYMBOL_REDEFINED_MULTIPLE_TIMES: u32 = 4241;
    pub const INSTANCE_SUBSTITUTION_ILLEGAL_SYMBOL_REDEFINITION: u32 = 4242;
    pub const INSTANCE_SUBSTITUTION_OPERATOR_CONSTANT_INCORRECT_ARITY: u32 = 4243;
    pub const INSTANCE_SUBSTITUTION_LEVEL_CONSTRAINTS_EXCEEDED: u32 = 4245;
    pub const FUNCTION_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS: u32 = 4260;
    pub const FUNCTION_EXCEPT_AT_USED_WHERE_UNDEFINED: u32 = 4261;
    pub const RECORD_CONSTRUCTOR_FIELD_REDEFINITION: u32 = 4262;
    pub const HIGHER_ORDER_OPERATOR_REQUIRED_BUT_EXPRESSION_GIVEN: u32 = 4270;
    pub const HIGHER_ORDER_OPERATOR_ARGUMENT_HAS_INCORRECT_ARITY: u32 = 4271;
    pub const LAMBDA_GIVEN_WHERE_EXPRESSION_REQUIRED: u32 = 4275;
    pub const RECURSIVE_OPERATOR_PRIMES_PARAMETER: u32 = 4290;
    pub const RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED: u32 = 4291;
    pub const RECURSIVE_OPERATOR_DECLARATION_DEFINITION_ARITY_MISMATCH: u32 = 4292;
    pub const RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION: u32 = 4294;
    pub const LABEL_NOT_IN_DEFINITION_OR_PROOF_STEP: u32 = 4333;
    pub const LABEL_REDEFINITION: u32 = 4336;
    pub const LAMBDA_OPERATOR_ARGUMENT_HAS_INCORRECT_ARITY: u32 = 4274;
    pub const ASSUME_PROVE_USED_WHERE_EXPRESSION_REQUIRED: u32 = 4355;
    pub const TEMPORAL_PROOF_GOAL_WITH_NON_CONSTANT_TAKE_WITNESS_HAVE: u32 = 4352;
    pub const TEMPORAL_PROOF_GOAL_WITH_NON_CONSTANT_CASE: u32 = 4353;
    pub const USE_OR_HIDE_FACT_NOT_VALID: u32 = 4357;
    pub const ALWAYS_PROPERTY_SENSITIVE_TO_STUTTERING: u32 = 4310;
    pub const EVENTUALLY_PROPERTY_SENSITIVE_TO_STUTTERING: u32 = 4311;
    pub const BINARY_TEMPORAL_OPERATOR_WITH_ACTION_LEVEL_PARAMETER: u32 = 4312;
    pub const LOGICAL_OPERATOR_WITH_MIXED_ACTION_TEMPORAL_PARAMETERS: u32 = 4313;
    pub const QUANTIFIED_TEMPORAL_FORMULA_WITH_ACTION_LEVEL_BOUND: u32 = 4314;
    pub const QUANTIFICATION_WITH_TEMPORAL_LEVEL_BOUND: u32 = 4315;
    pub const EXTENDED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY: u32 = 4800;
    pub const INSTANCED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY: u32 = 4801;
    pub const RECORD_CONSTRUCTOR_FIELD_NAME_CLASH: u32 = 4802;
    pub const SUSPECTED_UNREACHABLE_CHECK: u32 = 4004;
    pub const UNSUPPORTED_LANGUAGE_FEATURE: u32 = 4005;
    pub const INSTANCE_SUBSTITUTION_NON_LEIBNIZ_OPERATOR: u32 = 4244;
    pub const INSTANCE_SUBSTITUTION_LEVEL_CONSTRAINT_NOT_MET: u32 = 4246;
    pub const INSTANCE_SUBSTITUTION_COPARAMETER_LEVEL_CONSTRAINTS_EXCEEDED: u32 = 4247;
    pub const HIGHER_ORDER_OPERATOR_PARAMETER_LEVEL_CONSTRAINT_NOT_MET: u32 = 4272;
    pub const HIGHER_ORDER_OPERATOR_COPARAMETER_LEVEL_CONSTRAINTS_EXCEEDED: u32 = 4273;
    pub const RECURSIVE_OPERATOR_DEFINED_IN_WRONG_LET_IN_LEVEL: u32 = 4293;
    pub const LABEL_PARAMETER_REPETITION: u32 = 4330;
    pub const LABEL_PARAMETER_MISSING: u32 = 4331;
    pub const LABEL_PARAMETER_UNNECESSARY: u32 = 4332;
    pub const LABEL_NOT_ALLOWED_IN_NESTED_ASSUME_PROVE_WITH_NEW: u32 = 4334;
    pub const LABEL_NOT_ALLOWED_IN_FUNCTION_EXCEPT: u32 = 4335;
    pub const LABEL_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS: u32 = 4337;
    pub const PROOF_STEP_WITH_IMPLICIT_LEVEL_CANNOT_HAVE_NAME: u32 = 4350;
    pub const PROOF_STEP_NON_EXPRESSION_USED_AS_EXPRESSION: u32 = 4351;
    pub const QUANTIFIED_TEMPORAL_PICK_FORMULA_WITH_NON_CONSTANT_BOUND: u32 = 4354;
    pub const ASSUME_PROVE_NEW_CONSTANT_HAS_TEMPORAL_LEVEL_BOUND: u32 = 4356;
    pub const PLUSCAL_ALGORITHM_AND_TRANSLATION_CHANGED_SINCE_LAST_TRANSLATION: u32 = 4803;
    pub const PLUSCAL_ALGORITHM_CHANGED_SINCE_LAST_TRANSLATION: u32 = 4804;
    pub const PLUSCAL_TRANSLATION_CHANGED_SINCE_LAST_TRANSLATION: u32 = 4805;
}

/// The standard values of `tla2sany.semantic.ErrorCode`
/// (`ErrorCode.isStandardValue`).
pub const STANDARD_VALUES: &[u32] = &[
    4003, 4004, 4005, 4200, 4201, 4202, 4203, 4204, 4205, 4206, 4220, 4221, 4222, 4223, 4224, 4240,
    4241, 4242, 4243, 4244, 4245, 4246, 4247, 4260, 4261, 4262, 4270, 4271, 4272, 4273, 4274, 4275,
    4290, 4291, 4292, 4293, 4294, 4310, 4311, 4312, 4313, 4314, 4315, 4330, 4331, 4332, 4333, 4334,
    4335, 4336, 4337, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4800, 4801, 4802, 4803, 4804,
    4805,
];

/// `ErrorCode.fromStandardValue(code).name()`: the names of SANY's message
/// codes (`GENERAL` is TLC's `EC.GENERAL`).
pub fn error_code_name(c: u32) -> Option<&'static str> {
    const NAMES: &[(u32, &str)] = &[
        (1000, "GENERAL"),
        (4003, "INTERNAL_ERROR"),
        (4004, "SUSPECTED_UNREACHABLE_CHECK"),
        (4005, "UNSUPPORTED_LANGUAGE_FEATURE"),
        (4200, "SYMBOL_UNDEFINED"),
        (4201, "SYMBOL_REDEFINED"),
        (4202, "BUILT_IN_SYMBOL_REDEFINED"),
        (4203, "OPERATOR_NAME_INCOMPLETE"),
        (4204, "OPERATOR_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS"),
        (4205, "OPERATOR_LEVEL_CONSTRAINTS_EXCEEDED"),
        (4206, "ASSUMPTION_IS_NOT_CONSTANT"),
        (4220, "MODULE_FILE_CANNOT_BE_FOUND"),
        (4221, "MODULE_NAME_DIFFERENT_FROM_FILE_NAME"),
        (4222, "MODULE_DEPENDENCIES_ARE_CIRCULAR"),
        (4223, "MODULE_REDEFINED"),
        (4224, "EXTENDED_MODULES_SYMBOL_UNIFICATION_CONFLICT"),
        (4240, "INSTANCE_SUBSTITUTION_MISSING_SYMBOL"),
        (
            4241,
            "INSTANCE_SUBSTITUTION_SYMBOL_REDEFINED_MULTIPLE_TIMES",
        ),
        (4242, "INSTANCE_SUBSTITUTION_ILLEGAL_SYMBOL_REDEFINITION"),
        (
            4243,
            "INSTANCE_SUBSTITUTION_OPERATOR_CONSTANT_INCORRECT_ARITY",
        ),
        (4244, "INSTANCE_SUBSTITUTION_NON_LEIBNIZ_OPERATOR"),
        (4245, "INSTANCE_SUBSTITUTION_LEVEL_CONSTRAINTS_EXCEEDED"),
        (4246, "INSTANCE_SUBSTITUTION_LEVEL_CONSTRAINT_NOT_MET"),
        (
            4247,
            "INSTANCE_SUBSTITUTION_COPARAMETER_LEVEL_CONSTRAINTS_EXCEEDED",
        ),
        (4260, "FUNCTION_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS"),
        (4261, "FUNCTION_EXCEPT_AT_USED_WHERE_UNDEFINED"),
        (4262, "RECORD_CONSTRUCTOR_FIELD_REDEFINITION"),
        (4270, "HIGHER_ORDER_OPERATOR_REQUIRED_BUT_EXPRESSION_GIVEN"),
        (4271, "HIGHER_ORDER_OPERATOR_ARGUMENT_HAS_INCORRECT_ARITY"),
        (
            4272,
            "HIGHER_ORDER_OPERATOR_PARAMETER_LEVEL_CONSTRAINT_NOT_MET",
        ),
        (
            4273,
            "HIGHER_ORDER_OPERATOR_COPARAMETER_LEVEL_CONSTRAINTS_EXCEEDED",
        ),
        (4274, "LAMBDA_OPERATOR_ARGUMENT_HAS_INCORRECT_ARITY"),
        (4275, "LAMBDA_GIVEN_WHERE_EXPRESSION_REQUIRED"),
        (4290, "RECURSIVE_OPERATOR_PRIMES_PARAMETER"),
        (4291, "RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED"),
        (
            4292,
            "RECURSIVE_OPERATOR_DECLARATION_DEFINITION_ARITY_MISMATCH",
        ),
        (4293, "RECURSIVE_OPERATOR_DEFINED_IN_WRONG_LET_IN_LEVEL"),
        (4294, "RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION"),
        (4310, "ALWAYS_PROPERTY_SENSITIVE_TO_STUTTERING"),
        (4311, "EVENTUALLY_PROPERTY_SENSITIVE_TO_STUTTERING"),
        (4312, "BINARY_TEMPORAL_OPERATOR_WITH_ACTION_LEVEL_PARAMETER"),
        (
            4313,
            "LOGICAL_OPERATOR_WITH_MIXED_ACTION_TEMPORAL_PARAMETERS",
        ),
        (4314, "QUANTIFIED_TEMPORAL_FORMULA_WITH_ACTION_LEVEL_BOUND"),
        (4315, "QUANTIFICATION_WITH_TEMPORAL_LEVEL_BOUND"),
        (4330, "LABEL_PARAMETER_REPETITION"),
        (4331, "LABEL_PARAMETER_MISSING"),
        (4332, "LABEL_PARAMETER_UNNECESSARY"),
        (4333, "LABEL_NOT_IN_DEFINITION_OR_PROOF_STEP"),
        (4334, "LABEL_NOT_ALLOWED_IN_NESTED_ASSUME_PROVE_WITH_NEW"),
        (4335, "LABEL_NOT_ALLOWED_IN_FUNCTION_EXCEPT"),
        (4336, "LABEL_REDEFINITION"),
        (4337, "LABEL_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS"),
        (4350, "PROOF_STEP_WITH_IMPLICIT_LEVEL_CANNOT_HAVE_NAME"),
        (4351, "PROOF_STEP_NON_EXPRESSION_USED_AS_EXPRESSION"),
        (
            4352,
            "TEMPORAL_PROOF_GOAL_WITH_NON_CONSTANT_TAKE_WITNESS_HAVE",
        ),
        (4353, "TEMPORAL_PROOF_GOAL_WITH_NON_CONSTANT_CASE"),
        (
            4354,
            "QUANTIFIED_TEMPORAL_PICK_FORMULA_WITH_NON_CONSTANT_BOUND",
        ),
        (4355, "ASSUME_PROVE_USED_WHERE_EXPRESSION_REQUIRED"),
        (4356, "ASSUME_PROVE_NEW_CONSTANT_HAS_TEMPORAL_LEVEL_BOUND"),
        (4357, "USE_OR_HIDE_FACT_NOT_VALID"),
        (4800, "EXTENDED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY"),
        (4801, "INSTANCED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY"),
        (4802, "RECORD_CONSTRUCTOR_FIELD_NAME_CLASH"),
        (
            4803,
            "PLUSCAL_ALGORITHM_AND_TRANSLATION_CHANGED_SINCE_LAST_TRANSLATION",
        ),
        (4804, "PLUSCAL_ALGORITHM_CHANGED_SINCE_LAST_TRANSLATION"),
        (4805, "PLUSCAL_TRANSLATION_CHANGED_SINCE_LAST_TRANSLATION"),
    ];
    NAMES.iter().find(|(v, _)| *v == c).map(|(_, n)| *n)
}

/// `ErrorCode.isStandardValue(code)`.
pub fn is_standard_value(c: u32) -> bool {
    STANDARD_VALUES.contains(&c)
}

/// `SanySettings.suppressedCodes` / `messagesAsErrorCodes` (TLC's
/// `-suppressMessages` / `-messagesAsErrors` for SANY codes).
#[derive(Clone, Debug, Default)]
pub struct MessageControls {
    pub suppressed: HashSet<u32>,
    pub as_errors: HashSet<u32>,
}

impl MessageControls {
    /// `SANY.reportMessages` of the visible (`filterVisibleMessages`)
    /// `messages`: the non-elevated ones first, then the elevated ones
    /// ("Warning treated as error"). Returns whether any was elevated.
    pub fn report(&self, out: &mut Vec<Logged>, messages: &[&ErrorDetails]) -> bool {
        let mut elevated = false;
        for m in messages {
            if !self.as_errors.contains(&m.code) {
                out.push(Logged::warning(format!("{}\n\n\n", m)));
            }
        }
        for m in messages {
            if self.as_errors.contains(&m.code) {
                out.push(Logged::error(format!(
                    "Warning treated as error: {}\n\n\n",
                    m
                )));
                elevated = true;
            }
        }
        elevated
    }
    /// `SANY.filterVisibleMessages`
    pub fn visible<'a>(&self, messages: Vec<&'a ErrorDetails>) -> Vec<&'a ErrorDetails> {
        messages
            .into_iter()
            .filter(|m| !self.suppressed.contains(&m.code))
            .collect()
    }
}

/// One message SANY logs (`SanyOutput.log`): at ERROR level or else at
/// WARNING level, `text` without the line terminator `println` adds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Logged {
    pub error: bool,
    pub text: String,
}

impl Logged {
    pub fn warning(text: String) -> Logged {
        Logged { error: false, text }
    }
    pub fn error(text: String) -> Logged {
        Logged { error: true, text }
    }
}

/// The logged messages as printed (`println` each).
pub fn render(logged: &[Logged]) -> String {
    let mut s = String::new();
    for l in logged {
        s.push_str(&l.text);
        s.push('\n');
    }
    s
}

pub fn severity(c: u32) -> ErrorLevel {
    if c >= 4800 {
        ErrorLevel::Warning
    } else {
        ErrorLevel::Error
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErrorDetails {
    pub code: u32,
    /// `Location.toString()`, e.g. `line 3, col 1 to line 3, col 4 of module M`.
    pub location: String,
    pub message: String,
}

impl std::fmt::Display for ErrorDetails {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}\n\n{}", self.location, self.message)
    }
}

/// Port of `tla2sany.semantic.Errors`.
#[derive(Clone, Debug, Default)]
pub struct Errors {
    messages: Vec<ErrorDetails>,
}

pub const NULL_LOC: &str = "Unknown location";

impl Errors {
    pub fn new() -> Self {
        Errors::default()
    }
    /// Adds a message unless an identical one is already present.
    pub fn add(&mut self, code: u32, location: Option<&str>, message: impl Into<String>) {
        let d = ErrorDetails {
            code,
            location: location.unwrap_or(NULL_LOC).to_string(),
            message: message.into(),
        };
        if !self.messages.contains(&d) {
            self.messages.push(d);
        }
    }
    /// `addMessage(code, location, format, parameters...)`: the message is
    /// recorded verbatim when there are no parameters, otherwise the
    /// parameters are interpolated into `format` (Java's `String.format`),
    /// which does not scan them for format specifiers.
    pub fn add_message(
        &mut self,
        code: u32,
        location: Option<&str>,
        format: &str,
        parameters: &[&dyn std::fmt::Display],
    ) {
        let message = if parameters.is_empty() {
            format.to_string()
        } else {
            crate::sany::java_format(format, parameters)
        };
        self.add(code, location, message);
    }
    pub fn messages(&self) -> &[ErrorDetails] {
        &self.messages
    }
    pub fn error_details(&self) -> Vec<&ErrorDetails> {
        self.messages
            .iter()
            .filter(|m| severity(m.code) == ErrorLevel::Error)
            .collect()
    }
    pub fn warning_details(&self) -> Vec<&ErrorDetails> {
        self.messages
            .iter()
            .filter(|m| severity(m.code) == ErrorLevel::Warning)
            .collect()
    }
    pub fn errors(&self) -> Vec<String> {
        self.error_details().iter().map(|d| d.to_string()).collect()
    }
    pub fn warnings(&self) -> Vec<String> {
        self.warning_details()
            .iter()
            .map(|d| d.to_string())
            .collect()
    }
    pub fn is_success(&self) -> bool {
        self.error_details().is_empty()
    }
    pub fn is_failure(&self) -> bool {
        !self.is_success()
    }
    pub fn num_errors(&self) -> usize {
        self.error_details().len()
    }
    pub fn num_messages(&self) -> usize {
        self.messages.len()
    }
    pub fn has_code(&self, c: u32) -> bool {
        self.messages.iter().any(|m| m.code == c)
    }
}

impl std::fmt::Display for Errors {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let errs = self.error_details();
        if !errs.is_empty() {
            write!(f, "*** Errors: {}\n\n", errs.len())?;
        }
        for e in errs {
            write!(f, "{}\n\n\n", e)?;
        }
        let ws = self.warning_details();
        if !ws.is_empty() {
            write!(f, "*** Warnings: {}\n\n", ws.len())?;
        }
        for e in ws {
            write!(f, "{}\n\n\n", e)?;
        }
        Ok(())
    }
}

// ----------------------------------------------------------------- symbols

const CONSTANT_LEVEL: u8 = 0;
const VARIABLE_LEVEL: u8 = 1;
const ACTION_LEVEL: u8 = 2;
const TEMPORAL_LEVEL: u8 = 3;

#[derive(Clone, Debug, PartialEq)]
enum Kind {
    BuiltIn,
    Constant,
    Variable,
    Def,
    /// Function definition with this many bound variables.
    FunDef(usize),
    /// `M(p) == INSTANCE N`
    ModDef(String),
    Theorem,
    /// A theorem/step whose statement is an ASSUME/PROVE.
    TheoremAP,
    Recursive {
        defined: bool,
    },
    Param,
    Bound,
}

impl Kind {
    /// The Java class of the symbol node (for unification checks).
    fn class(&self) -> u8 {
        match self {
            Kind::Constant | Kind::Variable => 1,
            Kind::Param | Kind::Bound => 2,
            Kind::Theorem | Kind::TheoremAP => 3,
            _ => 0,
        }
    }
}

/// Instance parameters and their `WITH` substitutions.
type InstSubst = (Vec<String>, Vec<(String, Expr)>);

#[derive(Clone, Debug)]
struct Sym {
    kind: Kind,
    arity: usize,
    /// Arities of the parameters (for higher-order checks).
    param_arities: Vec<usize>,
    /// Level of the body with parameters at constant level.
    level: u8,
    /// Which parameters occur in the body (they propagate argument levels).
    used_params: Vec<bool>,
    loc: String,
    /// Identity of the original definition (module + location).
    origin: String,
    local: bool,
    /// Linter: the definition is (transitively) built from declarations.
    decl_built: bool,
    /// Maximum level allowed for each parameter (SANY's level constraints).
    param_max: Vec<u8>,
    /// Maximum level allowed for each name occurring in the body.
    occ_max: Option<Rc<HashMap<String, u8>>>,
    /// For `I(p) == INSTANCE M WITH s <- e`: parameter names and substitutions.
    inst: Option<Rc<InstSubst>>,
}

impl Sym {
    fn simple(kind: Kind, arity: usize, level: u8, loc: String, origin: String) -> Sym {
        Sym {
            kind,
            arity,
            param_arities: vec![0; arity],
            level,
            used_params: vec![true; arity],
            loc,
            origin,
            local: false,
            decl_built: false,
            param_max: vec![3; arity],
            occ_max: None,
            inst: None,
        }
    }
}

/// What a module provides to modules that EXTEND or INSTANCE it.
#[derive(Clone, Debug, Default)]
struct ModInfo {
    /// Non-LOCAL top-level symbols (definitions, declarations, theorems,
    /// module definitions), including inherited ones.
    exports: Vec<(String, Sym)>,
    /// All CONSTANT/VARIABLE declarations (including those of extended modules).
    decls: Vec<(String, Sym)>,
    /// Maximum level of a substitution for a declaration (from the module's
    /// assumptions and theorems).
    subst_max: HashMap<String, u8>,
}

impl ModInfo {
    fn get(&self, n: &str) -> Option<&Sym> {
        self.exports
            .iter()
            .rev()
            .find(|(k, _)| k == n)
            .map(|(_, s)| s)
    }
}

const BUILTINS: &[(&str, usize)] = &[
    ("STRING", 0),
    ("FALSE", 0),
    ("TRUE", 0),
    ("BOOLEAN", 0),
    ("=", 2),
    ("/=", 2),
    ("'", 1),
    ("~", 1),
    ("/\\", 2),
    ("\\/", 2),
    ("<=>", 2),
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
    ("\\X", 2),
    ("~>", 2),
    ("[]", 1),
    ("<>", 1),
    ("ENABLED", 1),
    ("UNCHANGED", 1),
    ("\\cdot", 2),
    ("-+->", 2),
];

fn builtin_scope() -> HashMap<String, Sym> {
    BUILTINS
        .iter()
        .map(|(n, a)| {
            (
                n.to_string(),
                Sym::simple(
                    Kind::BuiltIn,
                    *a,
                    0,
                    "--TLA+ BUILTINS--".into(),
                    format!("builtin:{}", n),
                ),
            )
        })
        .collect()
}

fn is_selector(name: &str) -> bool {
    name.is_empty()
        || name.as_bytes()[0].is_ascii_digit()
        || matches!(name, "<<" | ">>" | ":" | "@" | "()")
        || name.starts_with('<')
}

// ---------------------------------------------------------------- analyzer

struct Scope {
    module: String,
    /// Module name used in locations (outermost module of the file).
    file_mod: String,
    syms: HashMap<String, Sym>,
    locals: Vec<(String, Sym)>,
    except_depth: usize,
    /// Parameters of the RECURSIVE operator being defined (for 4290).
    recursive_params: Vec<String>,
    /// Inside a definition or proof step (labels allowed).
    in_def: bool,
    /// Location to report INSTANCE level errors at (the whole definition).
    inst_def_span: Option<Span>,
    /// Inside a proof (`@` may refer to the previous step).
    in_proof: bool,
    /// Level of the goal of the proof being checked.
    goal_level: u8,
    /// Names of definitions of enclosing LETs (possibly RECURSIVE).
    let_pending: Vec<String>,
    /// Linter: record domains with a component built from declarations,
    /// and pending field-name clash warnings (domain, location, message).
    /// Records of the module, in SANY's `addRecord` order (for the linter).
    records: Vec<RecordInfo>,
    /// Records are linted only in file (non-nested) modules.
    file_level: bool,
    /// Source file of the module (to locate field names).
    file: Rc<str>,
    /// Label names per nesting level (for 4336).
    labels: Vec<HashSet<String>>,
}

impl Scope {
    fn lookup(&self, n: &str) -> Option<&Sym> {
        if let Some((_, s)) = self.locals.iter().rev().find(|(k, _)| k == n) {
            return Some(s);
        }
        self.syms.get(n)
    }
    fn loc(&self, s: Span) -> String {
        format!(
            "line {}, col {} to line {}, col {} of module {}",
            s.line,
            s.col,
            s.end_line,
            s.end_col.saturating_sub(1),
            self.file_mod
        )
    }
}

struct RecordInfo {
    fields: Vec<String>,
    field_locs: Vec<String>,
    /// Per field: is its value built from a declaration?
    built: Vec<bool>,
    /// Per field: how the Linter's walk of its value ends (see [`LintWalk`]).
    walk: Vec<Option<LintWalk>>,
}

/// How `Linter.isBuiltFromDeclarations` ends its walk of an expression, for
/// the strings it interns: on reaching an application of an operator defined
/// in a module, it interns "Integers" (and stops there for `Int`), then
/// "Naturals" (and stops there for `Nat`), then "Reals". `None`: the walk
/// reached no declaration and no such operator.
#[derive(Clone, Copy, PartialEq, Debug)]
enum LintWalk {
    /// Found a declaration (or `BOOLEAN`) after interning the first `n` of
    /// "Integers", "Naturals".
    Found(u8),
    /// Reached another operator defined in a module: all three interned.
    Reals,
}

impl LintWalk {
    fn intern(w: Option<LintWalk>) {
        let n = match w {
            None | Some(LintWalk::Found(0)) => return,
            Some(LintWalk::Found(n)) => n as usize,
            Some(LintWalk::Reals) => 3,
        };
        for s in &["Integers", "Naturals", "Reals"][..n] {
            crate::intern::intern(s);
        }
    }
}

/// The Linter's walk of `e` (SANY's preorder: an application, then its
/// arguments), see [`LintWalk`]. `bound`: names bound in `e` around the
/// current subexpression (their occurrences are `FormalParamNode`s); `lets`:
/// LET-defined names (operators defined in the module).
fn lint_walk(
    sc: &Scope,
    e: &Expr,
    bound: &mut Vec<String>,
    lets: &mut Vec<String>,
) -> Option<LintWalk> {
    use ExprKind::*;
    let name_kind =
        |n: &str, appl: bool, bound: &Vec<String>, lets: &Vec<String>| -> Option<LintWalk> {
            if bound.iter().any(|b| b == n) {
                return Some(LintWalk::Found(0));
            }
            if lets.iter().any(|b| b == n) {
                return Some(LintWalk::Reals);
            }
            match sc.lookup(n).map(|s| &s.kind) {
                Some(Kind::Constant | Kind::Variable | Kind::Param | Kind::Bound) => {
                    Some(LintWalk::Found(0))
                }
                Some(Kind::BuiltIn) => (n == "BOOLEAN").then_some(LintWalk::Found(0)),
                Some(_) => Some(match n {
                    "Int" => LintWalk::Found(1),
                    "Nat" => LintWalk::Found(2),
                    _ => LintWalk::Reals,
                }),
                // An identifier bound in an enclosing scope that is gone.
                None if appl => Some(LintWalk::Found(0)),
                None => None,
            }
        };
    let here = match &e.kind {
        OpApp { path, .. } if !path.is_empty() => Some(LintWalk::Reals),
        OpApp { name, .. } => name_kind(name, true, bound, lets),
        Op { name, .. } => name_kind(name, false, bound, lets),
        _ => None,
    };
    if here.is_some() {
        return here;
    }
    let (nb, nl) = (bound.len(), lets.len());
    match &e.kind {
        Forall(bs, _) | Exists(bs, _) | SetMap(_, bs) | FunDef(bs, _) => {
            bs.iter().for_each(|b| bound.extend(b.names()))
        }
        Choose(bd, _) | SetFilter(bd, _) => bound.extend(bd.names()),
        Lambda(ps, _) => bound.extend(ps.iter().cloned()),
        Let(ds, _) => lets.extend(ds.iter().map(|d| d.name.clone())),
        _ => {}
    }
    let mut out = None;
    for_children(e, &mut |c| {
        if out.is_none() {
            out = lint_walk(sc, c, bound, lets);
        }
    });
    bound.truncate(nb);
    lets.truncate(nl);
    out
}

struct ModLint {
    records: Vec<RecordInfo>,
    /// Final module-level symbols (name -> location).
    syms: HashMap<String, String>,
    extends: Vec<String>,
}

pub struct Analyzer<'a> {
    ms: &'a ModuleSet,
    pub errors: Errors,
    /// File module in which each message (by index) was reported.
    msg_module: Vec<String>,
    cur_file: Vec<String>,
    /// File modules in the order their analysis completed.
    file_order: Vec<String>,
    lint: HashMap<String, ModLint>,
    tokens: HashMap<String, Vec<crate::lexer::Token>>,
    infos: HashMap<String, Rc<ModInfo>>,
    in_progress: Vec<String>,
    /// Nested modules: name -> outer file module name.
    nested_file: HashMap<String, String>,
}

/// Run semantic analysis on the root module of a loaded module set.
pub fn analyze(ms: &ModuleSet) -> Errors {
    sany_report(ms).errors
}

/// Load `path` (like `crate::load`) and analyze it, reporting module loading
/// problems (4220, 4221) as SANY does, and parse errors as code 4000 with the
/// parser's message.
pub fn analyze_file(path: &Path, extra_paths: &[PathBuf]) -> Errors {
    let mut errors = Errors::new();
    let ms = match crate::load(path, extra_paths) {
        Ok(ms) => ms,
        Err(e) => {
            if e.msg.starts_with("File name '") {
                errors.add(
                    code::MODULE_NAME_DIFFERENT_FROM_FILE_NAME,
                    None,
                    e.msg.clone(),
                );
            } else if e.msg.starts_with("Circular dependency among .tla files") {
                // SpecObj.nonCircularityTest (the loader detects it).
                errors.add(code::MODULE_DEPENDENCIES_ARE_CIRCULAR, None, e.msg.clone());
            } else if let Some(name) = e.msg.strip_prefix("Cannot find source file for module ") {
                errors.add(
                    code::MODULE_FILE_CANNOT_BE_FOUND,
                    None,
                    format!("Cannot find source file for module {}", name),
                );
            } else {
                errors.add(code::INTERNAL_ERROR, None, e.to_string());
            }
            return errors;
        }
    };
    if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
        if stem != ms.root {
            errors.add(
                code::MODULE_NAME_DIFFERENT_FROM_FILE_NAME,
                None,
                format!("File name '{}' does not match the name '{}' of the top level module it contains.", stem, ms.root),
            );
            return errors;
        }
    }
    let rep = sany_report(&ms);
    for m in rep.errors.messages() {
        errors.add(m.code, Some(&m.location), m.message.clone());
    }
    errors
}

impl<'a> Analyzer<'a> {
    fn new(ms: &'a ModuleSet) -> Self {
        Analyzer {
            ms,
            errors: Errors::new(),
            msg_module: vec![],
            cur_file: vec![],
            file_order: vec![],
            lint: HashMap::new(),
            tokens: HashMap::new(),
            infos: HashMap::new(),
            in_progress: vec![],
            nested_file: HashMap::new(),
        }
    }

    fn err(&mut self, c: u32, loc: &str, msg: impl Into<String>) {
        let before = self.errors.num_messages();
        self.errors.add(c, Some(loc), msg);
        if self.errors.num_messages() > before {
            self.msg_module
                .push(self.cur_file.last().cloned().unwrap_or_default());
        }
    }

    /// Location of the field name `name` of a record constructor (the last
    /// such identifier before the field's value).
    fn field_loc(&mut self, sc: &Scope, rec: Span, val: Span, name: &str) -> String {
        let file = sc.file.to_string();
        let toks = self.tokens.entry(file.clone()).or_insert_with(|| {
            let src = std::fs::read_to_string(&file).ok().or_else(|| {
                crate::STANDARD_MODULES
                    .iter()
                    .find(|(n, _)| format!("{}.tla", n) == file)
                    .map(|(_, s)| s.to_string())
            });
            src.and_then(|s| crate::lexer::tokenize(&s).ok())
                .unwrap_or_default()
        });
        let before = |t: &crate::lexer::Token, l: u32, c: u32| (t.line, t.col) < (l, c);
        let mut found = None;
        for t in toks.iter() {
            if before(t, rec.line, rec.col) {
                continue;
            }
            if !before(t, val.line, val.col) {
                break;
            }
            if t.image == name {
                found = Some(Span {
                    line: t.line,
                    col: t.col,
                    end_line: t.end_line,
                    end_col: t.end_col,
                });
            }
        }
        sc.loc(found.unwrap_or(val))
    }

    /// The location of the first `n` names of the compound name starting
    /// the expression at `span` (`A(x)!B` of `A(x)!B!C(y)`: the names, the
    /// `!`s and the arguments in between), SANY's `curNameLoc`.
    fn names_loc(&mut self, sc: &Scope, span: Span, n: usize) -> String {
        let file = sc.file.to_string();
        let toks = self.tokens.entry(file.clone()).or_insert_with(|| {
            let src = std::fs::read_to_string(&file).ok().or_else(|| {
                crate::STANDARD_MODULES
                    .iter()
                    .find(|(n, _)| format!("{}.tla", n) == file)
                    .map(|(_, s)| s.to_string())
            });
            src.and_then(|s| crate::lexer::tokenize(&s).ok())
                .unwrap_or_default()
        });
        let Some(mut i) = toks
            .iter()
            .position(|t| (t.line, t.col) == (span.line, span.col))
        else {
            return sc.loc(span);
        };
        let mut end = None;
        let mut count = 0;
        while i < toks.len() {
            end = Some((toks[i].end_line, toks[i].end_col));
            count += 1;
            i += 1;
            if i < toks.len() && toks[i].image == "(" {
                let mut depth = 0;
                while i < toks.len() {
                    match toks[i].image.as_str() {
                        "(" => depth += 1,
                        ")" => depth -= 1,
                        _ => {}
                    }
                    i += 1;
                    if depth == 0 {
                        break;
                    }
                }
            }
            if count == n || i >= toks.len() || toks[i].image != "!" {
                break;
            }
            i += 1;
        }
        match end {
            Some((end_line, end_col)) if count == n => sc.loc(Span {
                line: span.line,
                col: span.col,
                end_line,
                end_col,
            }),
            _ => sc.loc(span),
        }
    }

    /// The analyzed info of module `name` (loading it as a file module if
    /// it was not seen as a nested module).
    fn info_for(&mut self, name: &str, loc: &str) -> Option<Rc<ModInfo>> {
        if let Some(i) = self.infos.get(name) {
            return Some(i.clone());
        }
        if self.in_progress.iter().any(|n| n == name) {
            let mut path = self.in_progress.clone();
            path.push(name.to_string());
            self.errors.add(
                code::MODULE_DEPENDENCIES_ARE_CIRCULAR,
                None,
                format!(
                    "Circular dependency among .tla files; dependency cycle is:\n\n  {}",
                    path.join(" -> ")
                ),
            );
            return None;
        }
        let m = match self.ms.get_parsed(name) {
            Some(m) => m.clone(),
            None => {
                self.err(
                    code::MODULE_FILE_CANNOT_BE_FOUND,
                    loc,
                    format!("Cannot find source file for module {}", name),
                );
                return None;
            }
        };
        let file_mod = self
            .nested_file
            .get(name)
            .cloned()
            .unwrap_or_else(|| name.to_string());
        Some(self.module(&m, None, &file_mod))
    }

    fn module(
        &mut self,
        m: &Module,
        outer: Option<HashMap<String, Sym>>,
        file_mod: &str,
    ) -> Rc<ModInfo> {
        if let Some(i) = self.infos.get(&m.name) {
            return i.clone();
        }
        let outer_is_none = outer.is_none();
        if outer_is_none {
            self.cur_file.push(m.name.clone());
        }
        self.in_progress.push(m.name.clone());
        let mut sc = Scope {
            module: m.name.clone(),
            file_mod: file_mod.to_string(),
            syms: outer.unwrap_or_else(builtin_scope),
            locals: vec![],
            except_depth: 0,
            recursive_params: vec![],
            in_def: false,
            inst_def_span: None,
            in_proof: false,
            goal_level: 0,
            let_pending: vec![],
            records: vec![],
            file_level: outer_is_none,
            file: m.file.clone(),
            labels: vec![HashSet::new()],
        };
        let mut info = ModInfo::default();
        let mloc = sc.loc(m.span);
        // EXTENDS
        for e in &m.extends {
            let Some(ei) = self.info_for(e, &mloc) else {
                continue;
            };
            for (n, s) in &ei.exports {
                self.merge_extend(&mut sc, n, s);
                info.exports.push((n.clone(), s.clone()));
            }
            info.decls.extend(ei.decls.iter().cloned());
        }
        let mut nested_names: HashSet<String> = HashSet::new();
        for u in &m.units {
            let section = match u {
                Unit::Variables(vs) => vs.first().map(|(_, s)| ("A VARIABLE declaration", *s)),
                Unit::Constants(cs) => cs.first().map(|d| ("A declaration", d.span)),
                Unit::Module(inner) => Some(("A MODULE ", inner.span)),
                Unit::TheoremFull(t) => Some((
                    if t.proof.is_some() {
                        "A proof"
                    } else {
                        "A THEOREM"
                    },
                    t.span,
                )),
                Unit::Assume(_, e, _) => Some(("An ASSUME", e.span)),
                Unit::UseOrHide(uh) => Some(("A USE or HIDE", uh.span)),
                _ => None,
            };
            if let Some((what, span)) = section {
                let prefix = format!("{}@", m.name);
                if sc.syms.values().any(|s| {
                    s.kind == (Kind::Recursive { defined: false }) && s.origin.starts_with(&prefix)
                }) {
                    let loc = sc.loc(span);
                    self.err(
                        code::RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION,
                        &loc,
                        format!(
                            "{} may not appear within a recursive definition section.",
                            what
                        ),
                    );
                }
            }
            match u {
                Unit::Variables(vs) => {
                    for (n, s) in vs {
                        let loc = sc.loc(*s);
                        let sym = Sym::simple(
                            Kind::Variable,
                            0,
                            VARIABLE_LEVEL,
                            loc.clone(),
                            format!("{}@{}", m.name, loc),
                        );
                        if self.add_symbol(&mut sc, n, sym.clone()) {
                            info.exports.push((n.clone(), sym.clone()));
                            info.decls.push((n.clone(), sym));
                        }
                    }
                }
                Unit::Constants(cs) => {
                    for d in cs {
                        let loc = sc.loc(d.span);
                        let sym = Sym::simple(
                            Kind::Constant,
                            d.arity,
                            CONSTANT_LEVEL,
                            loc.clone(),
                            format!("{}@{}", m.name, loc),
                        );
                        if self.add_symbol(&mut sc, &d.name, sym.clone()) {
                            info.exports.push((d.name.clone(), sym.clone()));
                            info.decls.push((d.name.clone(), sym));
                        }
                    }
                }
                Unit::Recursive(ds) => {
                    for d in ds {
                        let loc = sc.loc(d.span);
                        let sym = Sym::simple(
                            Kind::Recursive { defined: false },
                            d.arity,
                            0,
                            loc.clone(),
                            format!("{}@{}", m.name, loc),
                        );
                        self.add_symbol(&mut sc, &d.name, sym);
                    }
                }
                Unit::Def(d) => {
                    if let Some(sym) = self.definition(&mut sc, d, true) {
                        if !d.local {
                            info.exports.push((d.name.clone(), sym));
                        }
                    }
                }
                Unit::Instance(i) => {
                    if let Some(ti) = self.instance(&mut sc, i, &[]) {
                        let decl_names: HashSet<&String> =
                            ti.decls.iter().map(|(n, _)| n).collect();
                        for (n, s) in &ti.exports {
                            if decl_names.contains(n) || s.local {
                                continue;
                            }
                            let mut s = s.clone();
                            s.local = i.local;
                            let iloc = sc.loc(i.span);
                            self.add_instance_symbol(&mut sc, n, s.clone(), &iloc);
                            if !i.local {
                                info.exports.push((n.clone(), s));
                            }
                        }
                    }
                }
                Unit::Assume(name, e, _) => {
                    let saved_def = std::mem::replace(&mut sc.in_def, name.is_some());
                    let lvl = self.expr(&mut sc, e);
                    sc.in_def = saved_def;
                    if lvl > CONSTANT_LEVEL {
                        let loc = sc.loc(e.span);
                        self.err(
                            code::ASSUMPTION_IS_NOT_CONSTANT,
                            &loc,
                            format!("Level error: assumptions must be level 0 (Constant), \nbut this one has level {}.", lvl),
                        );
                    }
                    if let Some(n) = name {
                        let loc = sc.loc(e.span);
                        let sym = Sym::simple(
                            Kind::Theorem,
                            0,
                            lvl,
                            loc.clone(),
                            format!("{}@{}", m.name, loc),
                        );
                        if self.add_definition(&mut sc, n, sym.clone(), e.span) {
                            info.exports.push((n.clone(), sym));
                        }
                    }
                }
                Unit::Theorem(name, e) => {
                    let lvl = self.expr(&mut sc, e);
                    if let Some(n) = name {
                        let loc = sc.loc(e.span);
                        let sym = Sym::simple(
                            Kind::Theorem,
                            0,
                            lvl,
                            loc.clone(),
                            format!("{}@{}", m.name, loc),
                        );
                        if self.add_definition(&mut sc, n, sym.clone(), e.span) {
                            info.exports.push((n.clone(), sym));
                        }
                    }
                }
                Unit::TheoremFull(t) => {
                    let base = sc.locals.len();
                    // Labels are allowed in the statement of a named theorem.
                    let saved_def = std::mem::replace(&mut sc.in_def, t.name.is_some());
                    let lvl = self.statement(&mut sc, &t.stmt);
                    sc.in_def = saved_def;
                    // The theorem's name is visible in its own proof.
                    let mut named = None;
                    if let Some(n) = &t.name {
                        let loc = sc.loc(t.span);
                        let k = if matches!(t.stmt, Statement::AssumeProve(_)) {
                            Kind::TheoremAP
                        } else {
                            Kind::Theorem
                        };
                        let mut sym =
                            Sym::simple(k, 0, lvl, loc.clone(), format!("{}@{}", m.name, loc));
                        if let Statement::Expr(e) = &t.stmt {
                            sym.occ_max = Some(Rc::new(occ_max(e)));
                        }
                        if self.add_definition(&mut sc, n, sym.clone(), t.span) {
                            named = Some((n.clone(), sym));
                        }
                    }
                    if let Some(p) = &t.proof {
                        sc.goal_level = lvl;
                        self.proof(&mut sc, p);
                        sc.goal_level = 0;
                    }
                    sc.locals.truncate(base);
                    if let Some(x) = named {
                        info.exports.push(x);
                    }
                }
                Unit::UseOrHide(u) => self.use_or_hide(&mut sc, u),
                Unit::Module(inner) => {
                    let iloc = sc.loc(inner.span);
                    if m.extends.contains(&inner.name) || nested_names.contains(&inner.name) {
                        let other = self
                            .ms
                            .get_parsed(&inner.name)
                            .map(|o| sc.loc(o.span))
                            .unwrap_or_else(|| NULL_LOC.into());
                        self.err(
                            code::MODULE_REDEFINED,
                            &iloc,
                            format!(
                                "Multiply-defined module '{}': this definition or declaration conflicts \nwith the one at {}.",
                                inner.name, other
                            ),
                        );
                    }
                    nested_names.insert(inner.name.clone());
                    self.nested_file
                        .insert(inner.name.clone(), file_mod.to_string());
                    let syms = sc.syms.clone();
                    self.module(inner, Some(syms), file_mod);
                }
                Unit::Separator => {}
            }
        }
        // RECURSIVE declared but not defined.
        let mut undefined: Vec<(String, String)> = sc
            .syms
            .iter()
            .filter(|(_, s)| {
                s.kind == Kind::Recursive { defined: false }
                    && s.origin.starts_with(&format!("{}@", m.name))
            })
            .map(|(n, s)| (n.clone(), s.loc.clone()))
            .collect();
        undefined.sort();
        for (n, loc) in undefined {
            self.err(
                code::RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED,
                &loc,
                format!(
                    "Symbol {} declared in RECURSIVE statement but not defined.",
                    n
                ),
            );
        }
        {
            let mut sm: HashMap<String, u8> = HashMap::new();
            let mut merge = |o: HashMap<String, u8>| {
                for (k, v) in o {
                    let e = sm.entry(k).or_insert(3);
                    if v < *e {
                        *e = v;
                    }
                }
            };
            for u in &m.units {
                match u {
                    Unit::Assume(_, e, _) => merge(occ_max_at(e, 3)),
                    Unit::TheoremFull(t) => match &t.stmt {
                        Statement::Expr(e) => merge(occ_max_at(e, 3)),
                        Statement::AssumeProve(ap) => {
                            for a in &ap.assumptions {
                                if let Assumption::Expr(e) = a {
                                    merge(occ_max_at(e, if ap.boxed { 3 } else { 2 }));
                                }
                            }
                            merge(occ_max_at(&ap.prove, 3));
                        }
                    },
                    _ => {}
                }
            }
            let decl_names: HashSet<&String> = info.decls.iter().map(|(n, _)| n).collect();
            sm.retain(|k, v| decl_names.contains(k) && *v < 3);
            info.subst_max = sm;
        }
        if outer_is_none {
            let syms = sc
                .syms
                .iter()
                .filter(|(_, s)| s.kind != Kind::BuiltIn)
                .map(|(n, s)| (n.clone(), s.loc.clone()))
                .collect();
            self.lint.insert(
                m.name.clone(),
                ModLint {
                    records: std::mem::take(&mut sc.records),
                    syms,
                    extends: m.extends.clone(),
                },
            );
            self.file_order.push(m.name.clone());
            self.cur_file.pop();
        }
        self.in_progress.pop();
        let info = Rc::new(info);
        self.infos.insert(m.name.clone(), info.clone());
        info
    }

    /// `Context.mergeExtendContext`.
    fn merge_extend(&mut self, sc: &mut Scope, n: &str, s: &Sym) {
        match sc.syms.get(n) {
            None => {
                sc.syms.insert(n.to_string(), s.clone());
            }
            Some(old) => {
                if old.origin == s.origin {
                    return;
                }
                let kind_of = |s: &Sym| {
                    if s.kind.class() == 1 {
                        "declaration"
                    } else {
                        "definition"
                    }
                };
                if old.kind.class() == s.kind.class() {
                    let (k, l) = (kind_of(old), old.loc.clone());
                    let loc = s.loc.clone();
                    self.err(
                        code::EXTENDED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY,
                        &loc,
                        format!(
                            "Warning: the {} of '{}' conflicts with \nits {} at {}.",
                            k, n, k, l
                        ),
                    );
                } else {
                    let (k1, k2, l) = (kind_of(s), kind_of(old), old.loc.clone());
                    let loc = s.loc.clone();
                    self.err(
                        code::EXTENDED_MODULES_SYMBOL_UNIFICATION_CONFLICT,
                        &loc,
                        format!(
                            "The {} of '{}' conflicts with \nits {} at {}.",
                            k1, n, k2, l
                        ),
                    );
                }
            }
        }
    }

    /// `SymbolTable.addSymbol` (declarations, parameters, bound symbols).
    fn add_symbol(&mut self, sc: &mut Scope, n: &str, s: Sym) -> bool {
        let cur = sc.lookup(n).cloned();
        match cur {
            None => {
                if matches!(s.kind, Kind::Param | Kind::Bound) {
                    sc.locals.push((n.to_string(), s));
                } else {
                    sc.syms.insert(n.to_string(), s);
                }
                true
            }
            Some(c) => {
                if c.origin == s.origin {
                    return true;
                }
                if c.kind == Kind::BuiltIn {
                    let loc = s.loc.clone();
                    self.err(
                        code::BUILT_IN_SYMBOL_REDEFINED,
                        &loc,
                        format!(
                            "Symbol {} is a built-in operator, and cannot be redefined.",
                            n
                        ),
                    );
                    return false;
                }
                let loc = s.loc.clone();
                self.err(
                    code::SYMBOL_REDEFINED,
                    &loc,
                    format!(
                        "Multiply-defined symbol '{}': this definition or declaration conflicts \nwith the one at {}.",
                        n, c.loc
                    ),
                );
                false
            }
        }
    }

    /// Symbols imported by an unnamed INSTANCE (`SymbolTable.addSymbol`).
    fn add_instance_symbol(&mut self, sc: &mut Scope, n: &str, s: Sym, loc: &str) {
        match sc.syms.get(n).cloned() {
            None => {
                sc.syms.insert(n.to_string(), s);
            }
            Some(c) => {
                if c.origin == s.origin {
                    return;
                }
                if c.kind == Kind::BuiltIn {
                    self.err(
                        code::BUILT_IN_SYMBOL_REDEFINED,
                        loc,
                        format!(
                            "Symbol {} is a built-in operator, and cannot be redefined.",
                            n
                        ),
                    );
                } else if c.kind.class() != s.kind.class() || c.arity != s.arity {
                    self.err(
                        code::SYMBOL_REDEFINED,
                        loc,
                        format!(
                            "Multiply-defined symbol '{}': this definition or declaration conflicts \nwith the one at {}.",
                            n, c.loc
                        ),
                    );
                } else {
                    self.err(
                        code::INSTANCED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY,
                        loc,
                        format!("Multiple declarations or definitions for symbol {}.  \nThis duplicates the one at {}.", n, c.loc),
                    );
                }
            }
        }
    }

    /// Adding an operator/function/theorem definition (Generator: "Operator
    /// %s already defined or declared.", RECURSIVE handling).
    fn add_definition(&mut self, sc: &mut Scope, n: &str, s: Sym, span: Span) -> bool {
        let loc = sc.loc(span);
        match sc.lookup(n).cloned() {
            None => {
                sc.syms.insert(n.to_string(), s);
                true
            }
            Some(c) if c.kind == Kind::BuiltIn => {
                self.err(
                    code::BUILT_IN_SYMBOL_REDEFINED,
                    &loc,
                    format!(
                        "Symbol {} is a built-in operator, and cannot be redefined.",
                        n
                    ),
                );
                false
            }
            Some(c) if c.kind == (Kind::Recursive { defined: false }) => {
                // (An arity mismatch was reported by `definition`.)
                let mut s = s;
                s.origin = c.origin.clone();
                sc.syms.insert(n.to_string(), s);
                true
            }
            Some(_) => {
                self.err(
                    code::SYMBOL_REDEFINED,
                    &loc,
                    format!("Operator {} already defined or declared.", n),
                );
                false
            }
        }
    }

    /// Check a definition and add it to the scope (module level when
    /// `top`, else as a local, e.g. in LET). Returns the symbol.
    fn definition(&mut self, sc: &mut Scope, d: &OpDef, top: bool) -> Option<Sym> {
        let loc = sc.loc(d.span);
        let origin = format!("{}@{}", sc.module, loc);
        let sym = match &d.kind {
            DefKind::Op { params, body } => {
                let base = sc.locals.len();
                let is_rec = matches!(
                    sc.lookup(&d.name).map(|s| &s.kind),
                    Some(Kind::Recursive { defined: false })
                );
                if is_rec {
                    // Generator.processOperator checks the arity before the body.
                    let ra = sc.lookup(&d.name).map(|s| s.arity).unwrap_or(0);
                    let ok =
                        ra == params.len() && params.last().map(|p| p.arity() == 0).unwrap_or(true);
                    if !ok {
                        self.err(
                            code::RECURSIVE_OPERATOR_DECLARATION_DEFINITION_ARITY_MISMATCH,
                            &loc,
                            format!(
                                "Definition of {} has different arity than its RECURSIVE declaration.",
                                d.name
                            ),
                        );
                    }
                }
                for (pi, p) in params.iter().enumerate() {
                    let ps = Sym::simple(
                        Kind::Param,
                        p.arity(),
                        0,
                        loc.clone(),
                        format!("{}#{}#{}", origin, pi, p.name()),
                    );
                    self.add_symbol(sc, p.name(), ps);
                }
                let saved_rec = std::mem::take(&mut sc.recursive_params);
                if is_rec {
                    sc.recursive_params = params.iter().map(|p| p.name().to_string()).collect();
                    sc.recursive_params.insert(0, d.name.clone());
                }
                let saved_def = std::mem::replace(&mut sc.in_def, true);
                sc.labels.push(HashSet::new());
                let lvl = self.expr(sc, body);
                sc.labels.pop();
                sc.in_def = saved_def;
                sc.recursive_params = saved_rec;
                let decl_built = built_from_declarations(sc, body);
                sc.locals.truncate(base);
                let used = params.iter().map(|p| occurs(body, p.name())).collect();
                let occ = occ_max(body);
                let param_max = params
                    .iter()
                    .map(|p| occ.get(p.name()).copied().unwrap_or(3))
                    .collect();
                Sym {
                    kind: Kind::Def,
                    arity: params.len(),
                    param_arities: params.iter().map(|p| p.arity()).collect(),
                    level: lvl,
                    used_params: used,
                    loc: loc.clone(),
                    origin,
                    local: d.local,
                    decl_built,
                    param_max,
                    occ_max: Some(Rc::new(occ)),
                    inst: None,
                }
            }
            DefKind::Fun { bounds, body } => {
                // A tuple pattern `<<k, l>> \in S` is one parameter.
                let nvars: usize = bounds
                    .iter()
                    .map(|b| match &b.pat {
                        BoundPat::Names(v) => v.len(),
                        BoundPat::Tuple(_) => 1,
                    })
                    .sum();
                let sym = Sym {
                    local: d.local,
                    ..Sym::simple(Kind::FunDef(nvars), 0, 0, loc.clone(), origin)
                };
                // A function definition is visible in its own body.
                let added = if top {
                    self.add_definition(sc, &d.name, sym.clone(), d.span)
                } else {
                    self.add_local_def(sc, &d.name, sym.clone(), d.span)
                };
                let base = sc.locals.len();
                let mut lvl = self.bounds(sc, bounds);
                let saved_def = std::mem::replace(&mut sc.in_def, true);
                sc.labels.push(HashSet::new());
                lvl = lvl.max(self.expr(sc, body));
                sc.labels.pop();
                sc.in_def = saved_def;
                let decl_built = built_from_declarations(sc, body);
                sc.locals.truncate(base);
                let sym = Sym {
                    level: lvl,
                    decl_built,
                    ..sym
                };
                if added {
                    if top {
                        sc.syms.insert(d.name.clone(), sym.clone());
                    } else if let Some(slot) =
                        sc.locals.iter_mut().rev().find(|(k, _)| *k == d.name)
                    {
                        slot.1 = sym.clone();
                    }
                    return Some(sym);
                }
                return None;
            }
            DefKind::Inst { params, inst } => {
                let base = sc.locals.len();
                for p in params {
                    let ps = Sym::simple(
                        Kind::Param,
                        p.arity(),
                        0,
                        loc.clone(),
                        format!("{}#{}", origin, p.name()),
                    );
                    self.add_symbol(sc, p.name(), ps);
                }
                let pnames: Vec<String> = params.iter().map(|p| p.name().to_string()).collect();
                sc.inst_def_span = Some(d.span);
                self.instance(sc, inst, &pnames);
                sc.locals.truncate(base);
                Sym {
                    local: d.local,
                    param_arities: params.iter().map(|p| p.arity()).collect(),
                    inst: Some(Rc::new((
                        params.iter().map(|p| p.name().to_string()).collect(),
                        inst.subst.clone(),
                    ))),
                    ..Sym::simple(
                        Kind::ModDef(inst.module.clone()),
                        params.len(),
                        0,
                        loc.clone(),
                        origin,
                    )
                }
            }
        };
        let ok = if top {
            self.add_definition(sc, &d.name, sym.clone(), d.span)
        } else {
            self.add_local_def(sc, &d.name, sym.clone(), d.span)
        };
        if ok {
            Some(sym)
        } else {
            None
        }
    }

    fn add_local_def(&mut self, sc: &mut Scope, n: &str, s: Sym, span: Span) -> bool {
        let loc = sc.loc(span);
        match sc.lookup(n).cloned() {
            None => {
                sc.locals.push((n.to_string(), s));
                true
            }
            Some(c) if c.kind == Kind::BuiltIn => {
                self.err(
                    code::BUILT_IN_SYMBOL_REDEFINED,
                    &loc,
                    format!(
                        "Symbol {} is a built-in operator, and cannot be redefined.",
                        n
                    ),
                );
                false
            }
            Some(_) => {
                self.err(
                    code::SYMBOL_REDEFINED,
                    &loc,
                    format!("Operator {} already defined or declared.", n),
                );
                false
            }
        }
    }

    /// Check an INSTANCE and its substitutions; returns the target's info.
    fn instance(
        &mut self,
        sc: &mut Scope,
        i: &Instance,
        _params: &[String],
    ) -> Option<Rc<ModInfo>> {
        let def_span = sc.inst_def_span.take().unwrap_or(i.span);
        let iloc = sc.loc(i.span);
        let ti = self.info_for(&i.module, &iloc)?;
        let mut seen: HashSet<&str> = HashSet::new();
        for (n, e) in &i.subst {
            if !seen.insert(n.as_str()) {
                self.err(
                    code::INSTANCE_SUBSTITUTION_SYMBOL_REDEFINED_MULTIPLE_TIMES,
                    &iloc,
                    format!("Multiple substitutions for symbol '{}' in substitution.", n),
                );
            }
            let decl = ti
                .decls
                .iter()
                .rev()
                .find(|(k, _)| k == n)
                .map(|(_, s)| s.clone());
            match decl {
                None => {
                    self.err(
                        code::INSTANCE_SUBSTITUTION_ILLEGAL_SYMBOL_REDEFINITION,
                        &iloc,
                        format!(
                            "Identifier '{}' is not a legal target of a substitution. \nA legal target must be a declared CONSTANT or VARIABLE in the module being instantiated. \n(Also, check the spelling of the identifier.)",
                            n
                        ),
                    );
                    self.expr(sc, e);
                }
                Some(d) => {
                    let l = if d.arity > 0 {
                        self.op_arg(sc, e, d.arity, n, 0, true)
                    } else {
                        self.expr(sc, e)
                    };
                    if let Some(&m) = ti.subst_max.get(n) {
                        if l > m {
                            let loc = sc.loc(def_span);
                            self.err(
                                code::INSTANCE_SUBSTITUTION_LEVEL_CONSTRAINTS_EXCEEDED,
                                &loc,
                                format!(
                                    "Level error in instantiating module '{}':\nThe level of the expression or operator substituted for '{}' \nmust be at most {}.",
                                    i.module, n, m
                                ),
                            );
                        }
                    }
                }
            }
        }
        for (n, d) in &ti.decls {
            if i.subst.iter().any(|(k, _)| k == n) {
                continue;
            }
            match sc.lookup(n) {
                None => {
                    self.err(
                        code::INSTANCE_SUBSTITUTION_MISSING_SYMBOL,
                        &iloc,
                        format!("Substitution missing for symbol {} declared at {} \nand instantiated in module {}.", n, d.loc, sc.module),
                    );
                }
                Some(s) => {
                    if s.arity != d.arity {
                        self.err(
                            code::INSTANCE_SUBSTITUTION_OPERATOR_CONSTANT_INCORRECT_ARITY,
                            &iloc,
                            format!("An operator must be substituted for symbol '{}', and it must have arity {}.", n, d.arity),
                        );
                    }
                }
            }
        }
        Some(ti)
    }

    // ------------------------------------------------------------ proofs

    fn statement(&mut self, sc: &mut Scope, st: &Statement) -> u8 {
        match st {
            Statement::Expr(e) => self.expr(sc, e),
            Statement::AssumeProve(ap) => self.assume_prove(sc, ap),
        }
    }

    /// Declarations of an ASSUME/PROVE stay in scope for the proof; the
    /// caller truncates `sc.locals`.
    fn assume_prove(&mut self, sc: &mut Scope, ap: &AssumeProve) -> u8 {
        let saved_def = std::mem::replace(&mut sc.in_def, true);
        let l = self.assume_prove_inner(sc, ap);
        sc.in_def = saved_def;
        l
    }

    fn assume_prove_inner(&mut self, sc: &mut Scope, ap: &AssumeProve) -> u8 {
        let mut lvl = 0;
        for a in &ap.assumptions {
            match a {
                Assumption::Expr(e) => lvl = lvl.max(self.expr(sc, e)),
                Assumption::New(ns) => {
                    if let Some(s) = &ns.set {
                        self.expr(sc, s);
                    }
                    let level = match ns.kind {
                        NewKind::Constant => 0,
                        NewKind::Variable | NewKind::State => 1,
                        NewKind::Action => 2,
                        NewKind::Temporal => 3,
                    };
                    let loc = sc.loc(ns.span);
                    let s = Sym {
                        kind: Kind::Bound,
                        ..Sym::simple(
                            Kind::Bound,
                            ns.decl.arity,
                            level,
                            loc.clone(),
                            format!("new@{}", loc),
                        )
                    };
                    self.add_symbol(sc, &ns.decl.name, s);
                }
                Assumption::AssumeProve(inner) => {
                    let base = sc.locals.len();
                    lvl = lvl.max(self.assume_prove(sc, inner));
                    sc.locals.truncate(base);
                }
            }
        }
        lvl.max(self.expr(sc, &ap.prove))
    }

    /// From the step's keyword (after the step name and one space) to `end`.
    fn step_kw_span(s: &ProofStep, end: Span) -> Span {
        let col = s.span.col + s.name.chars().count() as u32 + 1;
        Span {
            line: s.span.line,
            col,
            end_line: end.end_line,
            end_col: end.end_col,
        }
    }

    fn proof(&mut self, sc: &mut Scope, p: &Proof) {
        match &p.kind {
            ProofKind::Obvious | ProofKind::Omitted => {}
            ProofKind::By(u) => self.use_or_hide(sc, u),
            ProofKind::Steps { steps, .. } => {
                let base = sc.locals.len();
                let saved_def = std::mem::replace(&mut sc.in_def, true);
                let saved_proof = std::mem::replace(&mut sc.in_proof, true);
                for s in steps {
                    match &s.kind {
                        StepKind::UseOrHide(u) => self.use_or_hide(sc, u),
                        StepKind::Instance(i) => {
                            if let Some(ti) = self.instance(sc, i, &[]) {
                                let decl_names: HashSet<&String> =
                                    ti.decls.iter().map(|(n, _)| n).collect();
                                for (n, s) in &ti.exports {
                                    if !decl_names.contains(n) && sc.lookup(n).is_none() {
                                        sc.locals.push((n.clone(), s.clone()));
                                    }
                                }
                            }
                        }
                        StepKind::Define(defs) => {
                            for d in defs {
                                self.definition(sc, d, false);
                            }
                        }
                        StepKind::Have(e) | StepKind::Case(e) => {
                            let l = self.expr(sc, e);
                            if sc.goal_level == TEMPORAL_LEVEL && l > CONSTANT_LEVEL {
                                let loc = sc.loc(Self::step_kw_span(s, e.span));
                                if matches!(s.kind, StepKind::Case(_)) {
                                    self.err(
                                        code::TEMPORAL_PROOF_GOAL_WITH_NON_CONSTANT_CASE,
                                        &loc,
                                        "Non-constant CASE for temporal goal.",
                                    );
                                } else {
                                    self.err(
                                        code::TEMPORAL_PROOF_GOAL_WITH_NON_CONSTANT_TAKE_WITNESS_HAVE,
                                        &loc,
                                        "Non-constant TAKE, WITNESS, or HAVE for temporal goal.",
                                    );
                                }
                            }
                        }
                        StepKind::Witness(es) => {
                            let mut l = 0;
                            for e in es {
                                l = l.max(self.expr(sc, e));
                            }
                            if sc.goal_level == TEMPORAL_LEVEL && l > CONSTANT_LEVEL {
                                let loc = sc.loc(Self::step_kw_span(s, es.last().unwrap().span));
                                self.err(
                                    code::TEMPORAL_PROOF_GOAL_WITH_NON_CONSTANT_TAKE_WITNESS_HAVE,
                                    &loc,
                                    "Non-constant TAKE, WITNESS, or HAVE for temporal goal.",
                                );
                            }
                        }
                        StepKind::Take(bs) => {
                            let l = self.bounds(sc, bs);
                            if sc.goal_level == TEMPORAL_LEVEL && l > CONSTANT_LEVEL {
                                let loc = sc.loc(Self::step_kw_span(s, s.span));
                                self.err(
                                    code::TEMPORAL_PROOF_GOAL_WITH_NON_CONSTANT_TAKE_WITNESS_HAVE,
                                    &loc,
                                    "Non-constant TAKE, WITNESS, or HAVE for temporal goal.",
                                );
                            }
                        }
                        StepKind::Pick(bs, e) => {
                            // The picked names are visible in the formula and
                            // in later steps, but not in the step's own proof.
                            let b = sc.locals.len();
                            self.bounds(sc, bs);
                            self.expr(sc, e);
                            let names: Vec<_> = sc.locals.drain(b..).collect();
                            if let Some(pf) = &s.proof {
                                self.proof(sc, pf);
                            }
                            sc.locals.extend(names);
                            continue;
                        }
                        StepKind::Assert { stmt, suffices } => {
                            let b = sc.locals.len();
                            let gl = self.statement(sc, stmt);
                            let saved_goal = std::mem::replace(&mut sc.goal_level, gl);
                            if *suffices {
                                // The declarations of a SUFFICES are visible in
                                // the rest of the proof but not in its own proof.
                                let names: Vec<_> = sc.locals.drain(b..).collect();
                                if let Some(pf) = &s.proof {
                                    self.proof(sc, pf);
                                }
                                sc.locals.extend(names);
                            } else {
                                if let Some(pf) = &s.proof {
                                    self.proof(sc, pf);
                                }
                                sc.locals.truncate(b);
                            }
                            sc.goal_level = saved_goal;
                            continue;
                        }
                        StepKind::Qed => {}
                    }
                    if let Some(pf) = &s.proof {
                        self.proof(sc, pf);
                    }
                }
                sc.in_def = saved_def;
                sc.in_proof = saved_proof;
                sc.locals.truncate(base);
            }
        }
    }

    fn use_or_hide(&mut self, sc: &mut Scope, u: &UseOrHide) {
        if u.kind == UseKind::Hide {
            for f in &u.facts {
                if let Fact::Expr(e) = f {
                    let ok = match &e.kind {
                        ExprKind::OpApp { path, name, .. } if path.is_empty() => {
                            name.starts_with('<')
                                || matches!(
                                    sc.lookup(name).map(|s| &s.kind),
                                    Some(Kind::Theorem | Kind::TheoremAP) | None
                                )
                        }
                        ExprKind::OpApp { .. } => true,
                        _ => false,
                    };
                    if !ok {
                        let loc = sc.loc(e.span);
                        self.err(
                            code::USE_OR_HIDE_FACT_NOT_VALID,
                            &loc,
                            "The only expression allowed as a fact in a HIDE is \nthe name of a theorem, assumption, or step.",
                        );
                    }
                }
            }
        }
        for f in u.facts.iter().chain(u.defs.iter()) {
            if let Fact::Expr(e) = f {
                match &e.kind {
                    // A bare name: only its existence is checked.
                    ExprKind::OpApp { path, name, args } if path.is_empty() && args.is_empty() => {
                        if !is_selector(name) && sc.lookup(name).is_none() {
                            let loc = sc.loc(e.span);
                            self.err(
                                code::SYMBOL_UNDEFINED,
                                &loc,
                                format!("Unknown operator: `{}'.", name),
                            );
                        }
                    }
                    _ => {
                        self.expr(sc, e);
                    }
                }
            }
        }
    }

    // ------------------------------------------------------- expressions

    /// Bind bounds (sets checked outside the scope of the bound names).
    /// Returns the maximum level of the sets.
    fn bounds(&mut self, sc: &mut Scope, bs: &[Bound]) -> u8 {
        let mut lvl = 0;
        let mut names = vec![];
        for b in bs {
            if let Some(s) = &b.set {
                lvl = lvl.max(self.expr(sc, s));
            }
            names.extend(b.names());
        }
        for n in names {
            self.bind(sc, &n, None);
        }
        lvl
    }

    fn bind(&mut self, sc: &mut Scope, n: &str, span: Option<Span>) {
        let loc = span.map(|s| sc.loc(s)).unwrap_or_else(|| NULL_LOC.into());
        let s = Sym::simple(
            Kind::Bound,
            0,
            0,
            loc.clone(),
            format!("bound@{}@{}#{}", loc, sc.locals.len(), n),
        );
        self.add_symbol(sc, n, s);
    }

    fn level_check(&mut self, sc: &Scope, op: &str, args: &[u8], max: &[u8], span: Span) {
        for (i, (a, m)) in args.iter().zip(max).enumerate() {
            if a > m {
                let loc = sc.loc(span);
                self.err(
                    code::OPERATOR_LEVEL_CONSTRAINTS_EXCEEDED,
                    &loc,
                    format!(
                        "Level error in applying operator {}:\nThe level of argument {} exceeds the maximum level allowed by the operator.",
                        op,
                        i + 1
                    ),
                );
                return;
            }
        }
    }

    fn logical(&mut self, sc: &Scope, op: &str, levels: &[u8], span: Span) -> u8 {
        let has_t = levels.contains(&TEMPORAL_LEVEL);
        let has_a = levels.contains(&ACTION_LEVEL);
        if has_t && has_a {
            let loc = sc.loc(span);
            self.err(
                code::LOGICAL_OPERATOR_WITH_MIXED_ACTION_TEMPORAL_PARAMETERS,
                &loc,
                format!("{} has both temporal formula and action as arguments.", op),
            );
        }
        levels.iter().copied().max().unwrap_or(0)
    }

    fn exprs(&mut self, sc: &mut Scope, es: &[Expr]) -> Vec<u8> {
        es.iter().map(|e| self.expr(sc, e)).collect()
    }

    /// Check an expression; returns its level.
    fn expr(&mut self, sc: &mut Scope, e: &Expr) -> u8 {
        let span = e.span;
        match &e.kind {
            ExprKind::Num(_) | ExprKind::Decimal(..) | ExprKind::Str(_) | ExprKind::Bool(_) => 0,
            ExprKind::OpApp { path, name, args } => self.op_app(sc, path, name, args, span),
            ExprKind::Op { name, args } => self.builtin_or_user_op(sc, name, args, span),
            ExprKind::And(v) => {
                let l = self.exprs(sc, v);
                self.logical(sc, "\\land", &l, span)
            }
            ExprKind::Or(v) => {
                let l = self.exprs(sc, v);
                self.logical(sc, "\\lor", &l, span)
            }
            ExprKind::Not(a) => self.expr(sc, a),
            ExprKind::Implies(a, b) => {
                let l = self.exprs(sc, &[a.clone(), b.clone()]);
                self.logical(sc, "=>", &l, span)
            }
            ExprKind::Equiv(a, b) => {
                let l = self.exprs(sc, &[a.clone(), b.clone()]);
                self.logical(sc, "\\equiv", &l, span)
            }
            ExprKind::If(c, a, b) => {
                let l = self.exprs(sc, &[c.clone(), a.clone(), b.clone()]);
                l.into_iter().max().unwrap()
            }
            ExprKind::Case(arms, other) => {
                let mut l = 0;
                for (c, v) in arms {
                    l = l.max(self.expr(sc, c)).max(self.expr(sc, v));
                }
                if let Some(o) = other {
                    l = l.max(self.expr(sc, o));
                }
                l
            }
            ExprKind::Let(defs, body) => {
                let base = sc.locals.len();
                // The AST does not keep LET-level RECURSIVE declarations:
                // references to LET definitions not yet defined are assumed
                // to be RECURSIVE (not reported).
                let pend = sc.let_pending.len();
                sc.let_pending.extend(defs.iter().map(|d| d.name.clone()));
                for d in defs {
                    self.definition(sc, d, false);
                }
                sc.let_pending.truncate(pend);
                let l = self.expr(sc, body);
                sc.locals.truncate(base);
                l
            }
            ExprKind::Forall(bs, body) | ExprKind::Exists(bs, body) => {
                let base = sc.locals.len();
                let mut set_levels = vec![];
                for b in bs {
                    if let Some(s) = &b.set {
                        set_levels.push((self.expr(sc, s), s.span));
                    }
                }
                for b in bs {
                    for n in b.names() {
                        self.bind(sc, &n, Some(span));
                    }
                }
                let bl = self.expr(sc, body);
                sc.locals.truncate(base);
                let op = if matches!(e.kind, ExprKind::Forall(..)) {
                    "$BoundedForall"
                } else {
                    "$BoundedExists"
                };
                let mut l = bl;
                for (sl, ss) in &set_levels {
                    if *sl == TEMPORAL_LEVEL {
                        let loc = sc.loc(span);
                        let v = bs.iter().flat_map(|b| b.names()).next().unwrap_or_default();
                        self.err(
                            code::QUANTIFICATION_WITH_TEMPORAL_LEVEL_BOUND,
                            &loc,
                            format!(
                                "Level error in applying operator {}:\nThe level of the range for the bounded variable {} \nexceeds the maximum level allowed by the operator.",
                                op, v
                            ),
                        );
                    }
                    if bl == TEMPORAL_LEVEL && *sl == ACTION_LEVEL {
                        let loc = sc.loc(*ss);
                        self.err(
                            code::QUANTIFIED_TEMPORAL_FORMULA_WITH_ACTION_LEVEL_BOUND,
                            &loc,
                            "Action-level bound of quantified temporal formula.",
                        );
                    }
                    l = l.max(*sl);
                }
                l
            }
            ExprKind::TemporalForall(ids, body) | ExprKind::TemporalExists(ids, body) => {
                let base = sc.locals.len();
                for n in ids {
                    self.bind(sc, n, Some(span));
                }
                // Temporal quantifier variables are variable-level.
                for (_, s) in sc.locals[base..].iter_mut() {
                    s.level = VARIABLE_LEVEL;
                }
                self.expr(sc, body);
                sc.locals.truncate(base);
                TEMPORAL_LEVEL
            }
            ExprKind::Choose(b, body) => {
                let base = sc.locals.len();
                let mut l = 0;
                if let Some(s) = &b.set {
                    l = self.expr(sc, s);
                }
                for n in b.names() {
                    self.bind(sc, &n, Some(span));
                }
                l = l.max(self.expr(sc, body));
                sc.locals.truncate(base);
                l
            }
            ExprKind::SetEnum(v) | ExprKind::Tuple(v) | ExprKind::Times(v) => {
                self.exprs(sc, v).into_iter().max().unwrap_or(0)
            }
            ExprKind::SetFilter(b, p) => {
                let base = sc.locals.len();
                let l = self.bounds(sc, std::slice::from_ref(b));
                let l = l.max(self.expr(sc, p));
                sc.locals.truncate(base);
                l
            }
            ExprKind::SetMap(body, bs) | ExprKind::FunDef(bs, body) => {
                let base = sc.locals.len();
                let l = self.bounds(sc, bs);
                let l = l.max(self.expr(sc, body));
                sc.locals.truncate(base);
                l
            }
            ExprKind::FunSet(a, b) => self.expr(sc, a).max(self.expr(sc, b)),
            ExprKind::FunApp(f, args) => {
                if args.len() >= 2 {
                    if let ExprKind::OpApp {
                        path,
                        name,
                        args: fa,
                    } = &f.kind
                    {
                        if path.is_empty() && fa.is_empty() {
                            if let Some(Sym {
                                kind: Kind::FunDef(n),
                                ..
                            }) = sc.lookup(name)
                            {
                                let n = *n;
                                if n != args.len() {
                                    let loc = sc.loc(span);
                                    self.err(
                                        code::FUNCTION_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS,
                                        &loc,
                                        format!(
                                            "Function '{}' is defined with {} parameters, but is applied to {} arguments.",
                                            name,
                                            n,
                                            args.len()
                                        ),
                                    );
                                }
                            }
                        }
                    }
                }
                let l = self.expr(sc, f);
                self.exprs(sc, args).into_iter().fold(l, u8::max)
            }
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => {
                let mut l = 0;
                let floc: Vec<String> = fs
                    .iter()
                    .map(|(n, v)| self.field_loc(sc, span, v.span, n))
                    .collect();
                for (i, (n, v)) in fs.iter().enumerate() {
                    if fs[..i].iter().any(|(m, _)| m == n) {
                        self.err(
                            code::RECORD_CONSTRUCTOR_FIELD_REDEFINITION,
                            &floc[i],
                            "Non-unique fields in constructor.",
                        );
                    }
                    l = l.max(self.expr(sc, v));
                }
                if sc.file_level {
                    // Linter.lintRecords (evaluated when the module is done).
                    let built: Vec<bool> = fs
                        .iter()
                        .map(|(_, v)| built_from_declarations(sc, v))
                        .collect();
                    let walk = fs
                        .iter()
                        .map(|(_, v)| lint_walk(sc, v, &mut vec![], &mut vec![]))
                        .collect();
                    sc.records.push(RecordInfo {
                        fields: fs.iter().map(|(n, _)| n.clone()).collect(),
                        field_locs: floc,
                        built,
                        walk,
                    });
                }
                l
            }
            ExprKind::Field(r, _) => self.expr(sc, r),
            ExprKind::Except(f, upds) => {
                let mut l = self.expr(sc, f);
                for (path, v) in upds {
                    for p in path {
                        if let ExceptPathElem::Index(ix) = p {
                            l = self.exprs(sc, ix).into_iter().fold(l, u8::max);
                        }
                    }
                    sc.except_depth += 1;
                    l = l.max(self.expr(sc, v));
                    sc.except_depth -= 1;
                }
                l
            }
            ExprKind::At => {
                if sc.except_depth == 0 && !sc.in_proof {
                    let loc = sc.loc(span);
                    self.err(
                        code::FUNCTION_EXCEPT_AT_USED_WHERE_UNDEFINED,
                        &loc,
                        "@ used where its meaning is not defined.",
                    );
                }
                0
            }
            ExprKind::Prime(a) => {
                if let ExprKind::OpApp { path, name, args } = &a.kind {
                    if path.is_empty()
                        && args.is_empty()
                        && sc.recursive_params.iter().skip(1).any(|p| p == name)
                    {
                        let j = sc
                            .recursive_params
                            .iter()
                            .skip(1)
                            .position(|p| p == name)
                            .unwrap();
                        let loc = sc.loc(span);
                        let op = sc.recursive_params[0].clone();
                        self.err(
                            code::RECURSIVE_OPERATOR_PRIMES_PARAMETER,
                            &loc,
                            format!("Argument {} of recursive operator {} is primed", j + 1, op),
                        );
                    }
                }
                let l = self.expr(sc, a);
                self.level_check(sc, "'", &[l], &[1], span);
                ACTION_LEVEL
            }
            ExprKind::Unchanged(a) => {
                let l = self.expr(sc, a);
                self.level_check(sc, "UNCHANGED", &[l], &[1], span);
                ACTION_LEVEL
            }
            ExprKind::Enabled(a) => {
                let l = self.expr(sc, a);
                self.level_check(sc, "ENABLED", &[l], &[2], span);
                VARIABLE_LEVEL
            }
            ExprKind::BoxAction(a, v) | ExprKind::AngleAction(a, v) => {
                let la = self.expr(sc, a);
                let lv = self.expr(sc, v);
                let op = if matches!(e.kind, ExprKind::BoxAction(..)) {
                    "$SquareAct"
                } else {
                    "$AngleAct"
                };
                self.level_check(sc, op, &[la, lv], &[2, 1], span);
                ACTION_LEVEL
            }
            ExprKind::Always(a) | ExprKind::Eventually(a) => {
                let l = self.expr(sc, a);
                let always = matches!(e.kind, ExprKind::Always(_));
                let ok_form = if always {
                    matches!(a.kind, ExprKind::BoxAction(..))
                } else {
                    matches!(a.kind, ExprKind::AngleAction(..))
                };
                if l == ACTION_LEVEL && !ok_form && is_appl(a) {
                    let loc = sc.loc(span);
                    if always {
                        self.err(
                            code::ALWAYS_PROPERTY_SENSITIVE_TO_STUTTERING,
                            &loc,
                            "[] followed by action not of form [A]_v.",
                        );
                    } else {
                        self.err(
                            code::EVENTUALLY_PROPERTY_SENSITIVE_TO_STUTTERING,
                            &loc,
                            "<> followed by action not of form <<A>>_v.",
                        );
                    }
                }
                TEMPORAL_LEVEL
            }
            ExprKind::LeadsTo(a, b) | ExprKind::WhilePlus(a, b) => {
                let (la, lb) = (self.expr(sc, a), self.expr(sc, b));
                if la == ACTION_LEVEL || lb == ACTION_LEVEL {
                    let loc = sc.loc(span);
                    self.err(
                        code::BINARY_TEMPORAL_OPERATOR_WITH_ACTION_LEVEL_PARAMETER,
                        &loc,
                        "Action used where only temporal formula or state predicate allowed.",
                    );
                }
                TEMPORAL_LEVEL
            }
            ExprKind::WF(v, a) | ExprKind::SF(v, a) => {
                let (lv, la) = (self.expr(sc, v), self.expr(sc, a));
                let op = if matches!(e.kind, ExprKind::WF(..)) {
                    "$WF"
                } else {
                    "$SF"
                };
                self.level_check(sc, op, &[lv, la], &[1, 2], span);
                TEMPORAL_LEVEL
            }
            ExprKind::Cdot(a, b) => {
                let (la, lb) = (self.expr(sc, a), self.expr(sc, b));
                self.level_check(sc, "\\cdot", &[la, lb], &[2, 2], span);
                ACTION_LEVEL
            }
            ExprKind::Lambda(ps, body) => {
                let base = sc.locals.len();
                for p in ps {
                    self.bind(sc, p, Some(span));
                }
                let l = self.expr(sc, body);
                sc.locals.truncate(base);
                l
            }
            ExprKind::Label(name, body) => {
                let loc = sc.loc(span);
                if !sc.in_def {
                    self.err(
                        code::LABEL_NOT_IN_DEFINITION_OR_PROOF_STEP,
                        &loc,
                        "Label not in definition or proof step.",
                    );
                } else if !name.is_empty() {
                    let base = name.split('(').next().unwrap_or(name).to_string();
                    let dup = !sc.labels.last_mut().unwrap().insert(base.clone());
                    if dup {
                        self.err(
                            code::LABEL_REDEFINITION,
                            &loc,
                            format!("Duplicate label `{}'.", base),
                        );
                    }
                }
                sc.labels.push(HashSet::new());
                let l = self.expr(sc, body);
                sc.labels.pop();
                l
            }
        }
    }

    /// Built-in operators with level constraints, or user-defined operator
    /// symbols (`+`, `\prec`, ...).
    fn builtin_or_user_op(&mut self, sc: &mut Scope, name: &str, args: &[Expr], span: Span) -> u8 {
        let builtin = matches!(
            sc.lookup(name),
            Some(Sym {
                kind: Kind::BuiltIn,
                ..
            })
        );
        if builtin {
            let ls = self.exprs(sc, args);
            let max: u8 = 2;
            self.level_check(
                sc,
                crate::parser::sany_canonical(name),
                &ls,
                &vec![max; ls.len()],
                span,
            );
            return ls.into_iter().max().unwrap_or(0);
        }
        if sc.lookup(name).is_none() && !sc.let_pending.iter().any(|n| n == name) {
            // Unresolved infix/prefix/postfix operator: reported by the
            // generator (`generator.rs`); SANY does not analyze the operands.
            return 0;
        }
        self.op_app(sc, &[], name, args, span)
    }

    /// An argument in a position where an operator of arity `k` is expected
    /// (`k > 0`), or an expression (`k == 0`).
    fn op_arg(
        &mut self,
        sc: &mut Scope,
        a: &Expr,
        k: usize,
        op: &str,
        pos: usize,
        subst: bool,
    ) -> u8 {
        if k == 0 {
            if let ExprKind::Lambda(..) = a.kind {
                let loc = sc.loc(a.span);
                self.err(
                    code::LAMBDA_GIVEN_WHERE_EXPRESSION_REQUIRED,
                    &loc,
                    "LAMBDA expression used where an expression is required.",
                );
                return 0;
            }
            return self.expr(sc, a);
        }
        match &a.kind {
            ExprKind::Lambda(ps, _) => {
                if ps.len() != k {
                    let loc = sc.loc(a.span);
                    self.err(
                        code::LAMBDA_OPERATOR_ARGUMENT_HAS_INCORRECT_ARITY,
                        &loc,
                        format!(
                            "Lambda expression with arity {} used as argument {} of operator `{}', \nbut an operator of arity {} is required.",
                            ps.len(),
                            pos + 1,
                            op,
                            k
                        ),
                    );
                }
                self.expr(sc, a)
            }
            ExprKind::OpApp { path, name, args } if args.is_empty() => {
                let found_sym = if path.is_empty() {
                    sc.lookup(name).cloned()
                } else {
                    self.resolve_path(sc, path, name, a.span, true)
                };
                let higher = found_sym
                    .as_ref()
                    .map(|s| s.param_arities.iter().any(|&x| x > 0))
                    .unwrap_or(false);
                let found = found_sym.map(|s| {
                    (
                        if higher && !subst {
                            usize::MAX
                        } else {
                            s.arity
                        },
                        s.level,
                    )
                });
                match found {
                    None => {
                        if path.is_empty() {
                            let loc = sc.loc(a.span);
                            self.err(
                                code::SYMBOL_UNDEFINED,
                                &loc,
                                format!("Unknown operator: `{}'.", name),
                            );
                        }
                        0
                    }
                    Some((ar, lvl)) => {
                        if ar != k {
                            let loc = sc.loc(a.span);
                            if subst {
                                self.err(
                                    code::INSTANCE_SUBSTITUTION_OPERATOR_CONSTANT_INCORRECT_ARITY,
                                    &loc,
                                    format!("An operator must be substituted for symbol '{}', and it must have arity {}.", op, k),
                                );
                            } else {
                                self.err(
                                    code::HIGHER_ORDER_OPERATOR_ARGUMENT_HAS_INCORRECT_ARITY,
                                    &loc,
                                    format!("Argument number {} to operator '{}' \nshould be a {}-parameter operator.", pos + 1, op, k),
                                );
                            }
                        }
                        lvl
                    }
                }
            }
            _ => {
                let loc = sc.loc(a.span);
                if subst {
                    self.err(
                        code::INSTANCE_SUBSTITUTION_OPERATOR_CONSTANT_INCORRECT_ARITY,
                        &loc,
                        format!("An operator must be substituted for symbol '{}', and it must have arity {}.", op, k),
                    );
                } else {
                    self.err(
                        code::HIGHER_ORDER_OPERATOR_REQUIRED_BUT_EXPRESSION_GIVEN,
                        &loc,
                        format!(
                            "An expression appears as argument number {} (counting from 1) to operator '{}', in a position an operator is required.",
                            pos + 1,
                            op
                        ),
                    );
                }
                self.expr(sc, a)
            }
        }
    }

    /// Resolve `M(..)!N(..)!name` through module definitions.
    fn resolve_path(
        &mut self,
        sc: &mut Scope,
        path: &[(String, Vec<Expr>)],
        name: &str,
        span: Span,
        oparg: bool,
    ) -> Option<Sym> {
        let full = format!(
            "{}!{}",
            path.iter()
                .map(|(n, _)| n.as_str())
                .collect::<Vec<_>>()
                .join("!"),
            name
        );
        let first = &path[0].0;
        let s0 = match sc.lookup(first).cloned() {
            Some(s) => s,
            None => {
                let loc = sc.loc(span);
                self.err(
                    code::SYMBOL_UNDEFINED,
                    &loc,
                    format!("Unknown operator: `{}'.", full),
                );
                return None;
            }
        };
        let mut module = match &s0.kind {
            Kind::ModDef(m) => m.clone(),
            // `Op!lab`, `Thm!1`, ...: subexpression references (not checked).
            _ => return None,
        };
        // An operator argument `I!Op` takes the instance's parameters too.
        let mut extra = if oparg { s0.arity } else { 0 };
        if !oparg && s0.arity != path[0].1.len() {
            let loc = sc.loc(span);
            self.err(
                code::OPERATOR_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS,
                &loc,
                format!("The operator {} requires {} arguments.", first, s0.arity),
            );
        }
        for (n, _) in &path[1..] {
            let info = self.info_for(&module, &sc.loc(span))?;
            match info.get(n).map(|s| (s.kind.clone(), s.arity)) {
                Some((Kind::ModDef(m), a)) => {
                    module = m;
                    if oparg {
                        extra += a;
                    }
                }
                Some(_) => return None,
                None => {
                    let loc = sc.loc(span);
                    self.err(
                        code::SYMBOL_UNDEFINED,
                        &loc,
                        format!("Unknown operator: `{}'.", full),
                    );
                    return None;
                }
            }
        }
        if is_selector(name) {
            return None;
        }
        let info = self.info_for(&module, &sc.loc(span))?;
        match info.get(name) {
            Some(s) if !s.local => {
                let mut s = s.clone();
                s.arity += extra;
                Some(s)
            }
            _ => {
                let loc = sc.loc(span);
                self.err(
                    code::SYMBOL_UNDEFINED,
                    &loc,
                    format!("Unknown operator: `{}'.", full),
                );
                None
            }
        }
    }

    fn op_app(
        &mut self,
        sc: &mut Scope,
        path: &[(String, Vec<Expr>)],
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> u8 {
        // selectorToNode: when the first name of a compound name is
        // undefined, SANY reports the compound name (up to the first
        // selector) at the location of its names and does not analyze the
        // arguments.
        if !path.is_empty() && !is_selector(&path[0].0) && sc.lookup(&path[0].0).is_none() {
            let mut names: Vec<&str> = vec![];
            for n in path
                .iter()
                .map(|(n, _)| n.as_str())
                .chain(std::iter::once(name))
            {
                if is_selector(n) {
                    break;
                }
                names.push(n);
            }
            let loc = self.names_loc(sc, span, names.len());
            self.err(
                code::SYMBOL_UNDEFINED,
                &loc,
                format!("Unknown operator: `{}'.", names.join("!")),
            );
            return 0;
        }
        // Arguments of path components.
        let mut lvl = 0;
        let selector = !path.is_empty();
        let mut path_levels: Vec<Vec<u8>> = vec![];
        for (_, a) in path {
            path_levels.push(vec![]);
            for x in a {
                // Arguments of a subexpression selector may be operators.
                let bare_op = selector
                    && matches!(&x.kind, ExprKind::OpApp { path: p, name: n, args: xa } if p.is_empty() && xa.is_empty() && sc.lookup(n).is_some());
                if !bare_op {
                    let l = self.expr(sc, x);
                    path_levels.last_mut().unwrap().push(l);
                    lvl = lvl.max(l);
                } else {
                    path_levels.last_mut().unwrap().push(0);
                }
            }
        }
        if name.starts_with('<') && path.is_empty() {
            // proof step reference
            return 0;
        }
        let sym = if path.is_empty() {
            match sc.lookup(name).cloned() {
                Some(s) => Some(s),
                None if sc.let_pending.iter().any(|n| n == name) => {
                    for a in args {
                        self.expr(sc, a);
                    }
                    return lvl;
                }
                None => {
                    // SANY reports the location of the name (selectorToNode's
                    // curNameLoc) and does not analyze the arguments.
                    let mut nsp = span;
                    if !args.is_empty() && span.line == span.end_line {
                        nsp.end_line = span.line;
                        nsp.end_col = span.col + name.chars().count() as u32;
                    }
                    let loc = sc.loc(nsp);
                    self.err(
                        code::SYMBOL_UNDEFINED,
                        &loc,
                        format!("Unknown operator: `{}'.", name),
                    );
                    return lvl;
                }
            }
        } else if path.iter().any(|(n, _)| is_selector(n)) || is_selector(name) {
            if !is_selector(&path[0].0) && sc.lookup(&path[0].0).is_none() {
                let loc = sc.loc(span);
                self.err(
                    code::SYMBOL_UNDEFINED,
                    &loc,
                    format!("Unknown operator: `{}'.", path[0].0),
                );
            }
            None
        } else {
            self.resolve_path(sc, path, name, span, false)
        };
        let full = if path.is_empty() {
            name.to_string()
        } else {
            format!(
                "{}!{}",
                path.iter()
                    .map(|(n, _)| n.as_str())
                    .collect::<Vec<_>>()
                    .join("!"),
                name
            )
        };
        let Some(sym) = sym else {
            for a in args {
                lvl = lvl.max(self.expr(sc, a));
            }
            return lvl;
        };
        if sym.kind == Kind::TheoremAP {
            let loc = sc.loc(span);
            self.err(
                code::ASSUME_PROVE_USED_WHERE_EXPRESSION_REQUIRED,
                &loc,
                "ASSUME/PROVE used where an expression is required.",
            );
            return lvl;
        }
        if let (Kind::ModDef(_), true) = (&sym.kind, sym.arity == args.len()) {
            let loc = sc.loc(span);
            self.err(
                code::OPERATOR_NAME_INCOMPLETE,
                &loc,
                format!("Operator name {} is incomplete.", full),
            );
            return lvl;
        }
        if sym.arity != args.len() {
            // SANY reports the location of the argument list if present.
            let mut asp = span;
            if !args.is_empty() && path.is_empty() && span.line == span.end_line {
                asp.col = span.col + name.chars().count() as u32;
            }
            let loc = sc.loc(asp);
            self.err(
                code::OPERATOR_GIVEN_INCORRECT_NUMBER_OF_ARGUMENTS,
                &loc,
                format!("The operator {} requires {} arguments.", full, sym.arity),
            );
            return lvl.max(sym.level);
        }
        lvl = lvl.max(sym.level);
        let mut bad_arg: Option<usize> = None;
        // Arguments of an instance `I(a)!Op`: constraints of the substituted
        // declarations.
        if path.len() == 1 {
            if let Some(Sym {
                inst: Some(inst), ..
            }) = sc.lookup(&path[0].0).cloned()
            {
                if let Some(occ) = &sym.occ_max {
                    for (j, pname) in inst.0.iter().enumerate() {
                        let al = path_levels[0].get(j).copied().unwrap_or(0);
                        for (d, e) in inst.1.iter() {
                            if matches!(&e.kind, ExprKind::OpApp { path, name, args } if path.is_empty() && args.is_empty() && name == pname)
                            {
                                if let Some(&m) = occ.get(d) {
                                    if al > m && bad_arg.is_none() {
                                        bad_arg = Some(j);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let npath = path.first().map(|p| p.1.len()).unwrap_or(0);
        for (i, a) in args.iter().enumerate() {
            let k = sym.param_arities.get(i).copied().unwrap_or(0);
            let al = self.op_arg(sc, a, k, &full, i, false);
            if sym.used_params.get(i).copied().unwrap_or(true) {
                lvl = lvl.max(al);
            }
            if k == 0 && al > sym.param_max.get(i).copied().unwrap_or(3) && bad_arg.is_none() {
                bad_arg = Some(npath * (path.len() == 1) as usize + i);
            }
        }
        if let Some(i) = bad_arg {
            let loc = sc.loc(span);
            self.err(
                code::OPERATOR_LEVEL_CONSTRAINTS_EXCEEDED,
                &loc,
                format!(
                    "Level error in applying operator {}:\nThe level of argument {} exceeds the maximum level allowed by the operator.",
                    full,
                    i + 1
                ),
            );
        }
        lvl
    }
}

/// Maximum level allowed at each occurrence of a name in `e` (minimum over
/// occurrences), following the level constraints of the built-in operators.
fn occ_max(e: &Expr) -> HashMap<String, u8> {
    occ_max_at(e, 3)
}

fn occ_max_at(e: &Expr, start: u8) -> HashMap<String, u8> {
    fn go(e: &Expr, cur: u8, out: &mut HashMap<String, u8>) {
        use ExprKind::*;
        let note = |n: &str, out: &mut HashMap<String, u8>| {
            let v = out.entry(n.to_string()).or_insert(3);
            if cur < *v {
                *v = cur;
            }
        };
        let two = cur.min(2);
        match &e.kind {
            OpApp { path, name, args } => {
                if path.is_empty() {
                    note(name, out);
                }
                for (_, a) in path {
                    a.iter().for_each(|x| go(x, cur, out));
                }
                args.iter().for_each(|x| go(x, cur, out));
            }
            Op { name, args } => {
                let c = if matches!(
                    name.as_str(),
                    "=" | "/="
                        | "\\in"
                        | "\\notin"
                        | "\\subseteq"
                        | "\\"
                        | "\\intersect"
                        | "\\union"
                        | "SUBSET"
                        | "UNION"
                        | "DOMAIN"
                ) {
                    two
                } else {
                    cur
                };
                args.iter().for_each(|x| go(x, c, out));
            }
            Prime(a) | Unchanged(a) => go(a, cur.min(1), out),
            Enabled(a) => go(a, two, out),
            BoxAction(a, v) | AngleAction(a, v) => {
                go(a, two, out);
                go(v, cur.min(1), out);
            }
            WF(v, a) | SF(v, a) => {
                go(v, cur.min(1), out);
                go(a, two, out);
            }
            Cdot(a, b) => {
                go(a, two, out);
                go(b, two, out);
            }
            And(v) | Or(v) => v.iter().for_each(|x| go(x, cur, out)),
            Not(a)
            | Always(a)
            | Eventually(a)
            | Label(_, a)
            | Lambda(_, a)
            | TemporalForall(_, a)
            | TemporalExists(_, a) => go(a, cur, out),
            Implies(a, b) | Equiv(a, b) | LeadsTo(a, b) | WhilePlus(a, b) => {
                go(a, cur, out);
                go(b, cur, out);
            }
            If(a, b, c) => {
                go(a, cur, out);
                go(b, cur, out);
                go(c, cur, out);
            }
            Case(arms, o) => {
                for (a, b) in arms {
                    go(a, cur, out);
                    go(b, cur, out);
                }
                if let Some(o) = o {
                    go(o, cur, out);
                }
            }
            Let(defs, b) => {
                for d in defs {
                    if let DefKind::Op { body, .. } | DefKind::Fun { body, .. } = &d.kind {
                        go(body, cur, out);
                    }
                }
                go(b, cur, out);
            }
            Forall(bs, b) | Exists(bs, b) => {
                bs.iter()
                    .filter_map(|x| x.set.as_ref())
                    .for_each(|x| go(x, two, out));
                go(b, cur, out);
            }
            Choose(bd, b) | SetFilter(bd, b) => {
                if let Some(x) = &bd.set {
                    go(x, two, out);
                }
                go(b, two, out);
            }
            SetMap(b, bs) | FunDef(bs, b) => {
                bs.iter()
                    .filter_map(|x| x.set.as_ref())
                    .for_each(|x| go(x, two, out));
                go(b, two, out);
            }
            SetEnum(v) | Tuple(v) | Times(v) => v.iter().for_each(|x| go(x, two, out)),
            FunSet(a, b) => {
                go(a, two, out);
                go(b, two, out);
            }
            FunApp(f, a) => {
                go(f, two, out);
                a.iter().for_each(|x| go(x, two, out));
            }
            Record(fs) | RecordSet(fs) => fs.iter().for_each(|(_, x)| go(x, two, out)),
            Field(r, _) => go(r, two, out),
            Except(f, upds) => {
                go(f, two, out);
                for (p, v) in upds {
                    for el in p {
                        if let ExceptPathElem::Index(ix) = el {
                            ix.iter().for_each(|x| go(x, two, out));
                        }
                    }
                    go(v, two, out);
                }
            }
            Num(_) | Decimal(..) | Str(_) | Bool(_) | At => {}
        }
    }
    let mut out = HashMap::new();
    go(e, start, &mut out);
    out
}

/// Linter.isBuiltFromDeclarations: does `e` directly refer to a CONSTANT,
/// VARIABLE, parameter or bound variable?
fn built_from_declarations(sc: &Scope, e: &Expr) -> bool {
    built_from_declarations_with(e, &|n| {
        sc.lookup(n).map(|s| {
            matches!(
                s.kind,
                Kind::Constant | Kind::Variable | Kind::Param | Kind::Bound
            ) || s.decl_built
        })
    })
}

/// `lookup(n)` = Some(is the symbol a declaration or built from one).
pub(crate) fn built_from_declarations_with(
    e: &Expr,
    lookup: &dyn Fn(&str) -> Option<bool>,
) -> bool {
    // A bound identifier or a parameter of a LET definition occurring in `e`
    // is a FormalParamNode in SANY.
    if has_binder(e) {
        return true;
    }
    let mut found = false;
    walk_names(e, &mut |n| {
        if matches!(n, "BOOLEAN" | "Int" | "Nat" | "Real") {
            found = true;
        }
        if lookup(n) == Some(true) {
            found = true;
        }
    });
    found
}

fn has_binder(e: &Expr) -> bool {
    use ExprKind::*;
    match &e.kind {
        Forall(..) | Exists(..) | Choose(..) | SetFilter(..) | SetMap(..) | FunDef(..)
        | Lambda(..) | TemporalForall(..) | TemporalExists(..) => true,
        Let(defs, b) => {
            defs.iter().any(|d| match &d.kind {
                DefKind::Op { params, body } => !params.is_empty() || has_binder(body),
                DefKind::Fun { .. } => true,
                DefKind::Inst { .. } => false,
            }) || has_binder(b)
        }
        _ => {
            let mut any = false;
            for_children(e, &mut |c| any = any || has_binder(c));
            any
        }
    }
}

/// Call `f` on each direct subexpression of `e` (LET: only the body).
pub fn for_each_child(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    for_children(e, f)
}

fn for_children(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    use ExprKind::*;
    match &e.kind {
        OpApp { path, args, .. } => {
            path.iter().for_each(|(_, a)| a.iter().for_each(&mut *f));
            args.iter().for_each(&mut *f);
        }
        Op { args, .. } | And(args) | Or(args) | SetEnum(args) | Tuple(args) | Times(args) => {
            args.iter().for_each(&mut *f)
        }
        Not(a)
        | Prime(a)
        | Unchanged(a)
        | Enabled(a)
        | Always(a)
        | Eventually(a)
        | Lambda(_, a)
        | Label(_, a)
        | Field(a, _)
        | TemporalForall(_, a)
        | TemporalExists(_, a) => f(a),
        Implies(a, b)
        | Equiv(a, b)
        | FunSet(a, b)
        | BoxAction(a, b)
        | AngleAction(a, b)
        | LeadsTo(a, b)
        | WF(a, b)
        | SF(a, b)
        | Cdot(a, b)
        | WhilePlus(a, b) => {
            f(a);
            f(b)
        }
        If(a, b, c) => {
            f(a);
            f(b);
            f(c)
        }
        Case(arms, o) => {
            for (a, b) in arms {
                f(a);
                f(b);
            }
            if let Some(o) = o {
                f(o)
            }
        }
        Let(_, b) => f(b),
        Forall(bs, b) | Exists(bs, b) | SetMap(b, bs) | FunDef(bs, b) => {
            bs.iter().filter_map(|x| x.set.as_ref()).for_each(&mut *f);
            f(b)
        }
        Choose(bd, b) | SetFilter(bd, b) => {
            if let Some(x) = &bd.set {
                f(x)
            }
            f(b)
        }
        FunApp(g, a) => {
            f(g);
            a.iter().for_each(&mut *f)
        }
        Record(fs) | RecordSet(fs) => fs.iter().for_each(|(_, x)| f(x)),
        Except(g, upds) => {
            f(g);
            for (p, v) in upds {
                f(v);
                for el in p {
                    if let ExceptPathElem::Index(ix) = el {
                        ix.iter().for_each(&mut *f);
                    }
                }
            }
        }
        Num(_) | Decimal(..) | Str(_) | Bool(_) | At => {}
    }
}

fn walk_names(e: &Expr, f: &mut dyn FnMut(&str)) {
    use ExprKind::*;
    let sub = |x: &Expr, f: &mut dyn FnMut(&str)| walk_names(x, f);
    match &e.kind {
        OpApp { path, name, args } => {
            if path.is_empty() {
                f(name);
            }
            for (_, a) in path {
                a.iter().for_each(|x| sub(x, f));
            }
            args.iter().for_each(|x| sub(x, f));
        }
        Op { name, args } => {
            f(name);
            args.iter().for_each(|x| sub(x, f))
        }
        And(args) | Or(args) | SetEnum(args) | Tuple(args) | Times(args) => {
            args.iter().for_each(|x| sub(x, f))
        }
        Not(a)
        | Prime(a)
        | Unchanged(a)
        | Enabled(a)
        | Always(a)
        | Eventually(a)
        | Lambda(_, a)
        | Label(_, a)
        | Field(a, _)
        | TemporalForall(_, a)
        | TemporalExists(_, a) => sub(a, f),
        Implies(a, b)
        | Equiv(a, b)
        | FunSet(a, b)
        | BoxAction(a, b)
        | AngleAction(a, b)
        | LeadsTo(a, b)
        | WF(a, b)
        | SF(a, b)
        | Cdot(a, b)
        | WhilePlus(a, b) => {
            sub(a, f);
            sub(b, f)
        }
        If(a, b, c) => {
            sub(a, f);
            sub(b, f);
            sub(c, f)
        }
        Case(arms, o) => {
            for (a, b) in arms {
                sub(a, f);
                sub(b, f);
            }
            if let Some(o) = o {
                sub(o, f)
            }
        }
        Let(_, b) => sub(b, f),
        Forall(bs, b) | Exists(bs, b) | SetMap(b, bs) | FunDef(bs, b) => {
            for x in bs {
                for n in x.names() {
                    f(&n);
                }
                if let Some(s) = &x.set {
                    sub(s, f)
                }
            }
            sub(b, f)
        }
        Choose(bd, b) | SetFilter(bd, b) => {
            for n in bd.names() {
                f(&n);
            }
            if let Some(s) = &bd.set {
                sub(s, f)
            }
            sub(b, f)
        }
        FunApp(g, a) => {
            sub(g, f);
            a.iter().for_each(|x| sub(x, f))
        }
        Record(fs) | RecordSet(fs) => fs.iter().for_each(|(_, x)| sub(x, f)),
        Except(g, upds) => {
            sub(g, f);
            for (p, v) in upds {
                sub(v, f);
                for el in p {
                    if let ExceptPathElem::Index(ix) = el {
                        ix.iter().for_each(|x| sub(x, f));
                    }
                }
            }
        }
        Num(_) | Decimal(..) | Str(_) | Bool(_) | At => {}
    }
}

fn is_appl(e: &Expr) -> bool {
    !matches!(
        e.kind,
        ExprKind::Num(_) | ExprKind::Str(_) | ExprKind::Decimal(..)
    )
}

/// Does `name` occur free-ish in `e` (as an identifier or operator name)?
fn occurs(e: &Expr, name: &str) -> bool {
    use ExprKind::*;
    let any = |v: &[Expr]| v.iter().any(|x| occurs(x, name));
    let bnd = |bs: &[Bound]| {
        bs.iter()
            .any(|b| b.set.as_ref().map(|s| occurs(s, name)).unwrap_or(false))
    };
    match &e.kind {
        Num(_) | Decimal(..) | Str(_) | Bool(_) | At => false,
        OpApp {
            path,
            name: n,
            args,
        } => n == name || any(args) || path.iter().any(|(p, a)| p == name || any(a)),
        Op { name: n, args } => n == name || any(args),
        And(v) | Or(v) | SetEnum(v) | Tuple(v) | Times(v) => any(v),
        Not(a)
        | Prime(a)
        | Unchanged(a)
        | Enabled(a)
        | Always(a)
        | Eventually(a)
        | Lambda(_, a)
        | Label(_, a)
        | Field(a, _)
        | TemporalForall(_, a)
        | TemporalExists(_, a) => occurs(a, name),
        Implies(a, b)
        | Equiv(a, b)
        | FunSet(a, b)
        | BoxAction(a, b)
        | AngleAction(a, b)
        | LeadsTo(a, b)
        | WF(a, b)
        | SF(a, b)
        | Cdot(a, b)
        | WhilePlus(a, b) => occurs(a, name) || occurs(b, name),
        If(a, b, c) => occurs(a, name) || occurs(b, name) || occurs(c, name),
        Case(arms, o) => {
            arms.iter().any(|(a, b)| occurs(a, name) || occurs(b, name))
                || o.as_ref().map(|x| occurs(x, name)).unwrap_or(false)
        }
        Let(defs, body) => {
            occurs(body, name)
                || defs.iter().any(|d| match &d.kind {
                    DefKind::Op { body, .. } | DefKind::Fun { body, .. } => occurs(body, name),
                    DefKind::Inst { inst, .. } => inst.subst.iter().any(|(_, x)| occurs(x, name)),
                })
        }
        Forall(bs, b) | Exists(bs, b) | SetMap(b, bs) | FunDef(bs, b) => bnd(bs) || occurs(b, name),
        Choose(bd, b) | SetFilter(bd, b) => {
            bd.set.as_ref().map(|s| occurs(s, name)).unwrap_or(false) || occurs(b, name)
        }
        FunApp(f, a) => occurs(f, name) || any(a),
        Record(fs) | RecordSet(fs) => fs.iter().any(|(_, x)| occurs(x, name)),
        Except(f, upds) => {
            occurs(f, name)
                || upds.iter().any(|(p, v)| {
                    occurs(v, name)
                        || p.iter().any(|el| match el {
                            ExceptPathElem::Index(ix) => any(ix),
                            _ => false,
                        })
                })
        }
    }
}

// ------------------------------------------------------------ SANY report

/// Codes reported by SANY's level checker, which runs only after a module's
/// semantic analysis succeeded.
fn is_level_code(c: u32) -> bool {
    matches!(c, 4205 | 4206 | 4244..=4247 | 4272 | 4273 | 4290 | 4310..=4315 | 4352..=4354 | 4356)
}

/// Codes taken from the generator's analysis (`generator.rs`) rather than
/// this module's.
fn is_generator_code(c: u32) -> bool {
    matches!(c, 4004 | 4005 | 4291..=4294 | 4330..=4337 | 4350 | 4351)
}

/// The result of running SANY's semantic phase as TLC does.
pub struct SanyReport {
    /// Exactly what SANY prints after the "Semantic processing of module"
    /// lines: warning and error blocks and the linter's warnings.
    pub output: String,
    /// The part of `output` SANY logs at its ERROR level (the error blocks;
    /// what `tla2sany.xml.XMLExporter` shows).
    pub error_output: String,
    /// Whether semantic analysis failed (TLC then reports
    /// "Parsing or semantic analysis failed.").
    pub failed: bool,
    pub errors: Errors,
    /// Per module, in SANY's `semanticAnalysisVector` order: the module's
    /// name and what SANY logs after its "Semantic processing of module"
    /// line (`output` renders these and `lint_output`).
    pub modules: Vec<(String, Vec<Logged>)>,
    /// Whether linting ran (`SANY.frontEndLinting`), and for which modules
    /// ("Linting of module ..."), in order.
    pub linted: bool,
    pub lint_modules: Vec<String>,
    /// The linter's warnings as logged after the "Linting of module" lines.
    pub lint_output: Vec<Logged>,
    /// What TLC's `SpecProcessor.processConstantDefns` evaluates, in order.
    pub const_plan: Vec<crate::generator::ConstPlanEntry>,
}

/// The phases of `SanySettings` that affect the semantic report.
#[derive(Clone, Copy, Debug)]
pub struct ReportOptions {
    /// `doLevelChecking`
    pub level_checking: bool,
    /// `doLinting`
    pub linting: bool,
    /// The spec already failed (`SpecObj.errorLevel` is not OK, e.g. a
    /// syntax-parsing warning treated as an error): linting is skipped.
    pub failed_before: bool,
}

impl Default for ReportOptions {
    fn default() -> Self {
        ReportOptions {
            level_checking: true,
            linting: true,
            failed_before: false,
        }
    }
}

/// `ModuleNode.isStandardModule()` (`StandardModules.isDefinedInStandardModule`):
/// SANY skips linting the modules named like one of these standard modules,
/// wherever they were loaded from.
fn is_standard_module_node(m: &Module) -> bool {
    matches!(
        m.name.as_str(),
        "FiniteSets"
            | "Sequences"
            | "Bags"
            | "Naturals"
            | "Integers"
            | "Reals"
            | "RealTime"
            | "Randomization"
            | "TLC"
    )
}

/// Run the semantic analysis and produce SANY's output (as printed inside
/// TLC): per module, the cumulative `*** Warnings` / `Semantic errors`
/// blocks; then, if there are no errors, the linter's warnings.
pub fn sany_report(ms: &ModuleSet) -> SanyReport {
    sany_report_with(ms, &MessageControls::default())
}

/// [`sany_report`] with SANY's per-code message controls.
pub fn sany_report_with(ms: &ModuleSet, ctl: &MessageControls) -> SanyReport {
    sany_report_opts(ms, ctl, ReportOptions::default())
}

/// [`sany_report_with`] for the given phases (`SanySettings`).
pub fn sany_report_opts(ms: &ModuleSet, ctl: &MessageControls, opts: ReportOptions) -> SanyReport {
    let mut a = Analyzer::new(ms);
    if let Some(root) = ms.get_parsed(&ms.root) {
        let root = root.clone();
        a.module(&root, None, &ms.root.clone());
    }
    let msgs: Vec<(ErrorDetails, String)> = a
        .errors
        .messages()
        .iter()
        .cloned()
        .enumerate()
        .map(|(i, m)| {
            (
                m,
                a.msg_module
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| ms.root.clone()),
            )
        })
        .collect();
    // SANY's generator (`generator.rs`) builds the semantic graph: it
    // supplies the errors this analysis does not detect (selectors, labels,
    // proof steps, LET-level RECURSIVE) and the level-checking errors.
    let gen = crate::generator::run_isolated(ms);
    let msgs: Vec<(ErrorDetails, String)> = match &gen {
        None => msgs,
        Some(g) => {
            let mut merged: Vec<(ErrorDetails, String)> = msgs
                .into_iter()
                .filter(|(d, _)| !is_level_code(d.code) && !is_generator_code(d.code))
                .collect();
            // Generation order is source order within a module: insert each
            // generator message before the first later message of its module.
            let key = |d: &ErrorDetails| -> (u32, u32) {
                let mut it = d
                    .location
                    .split(|c: char| !c.is_ascii_digit())
                    .filter(|x| !x.is_empty());
                let l = it.next().and_then(|x| x.parse().ok()).unwrap_or(0);
                let c = it.next().and_then(|x| x.parse().ok()).unwrap_or(0);
                (l, c)
            };
            let mut last_ins: HashMap<String, usize> = HashMap::new();
            for (d, m) in &g.msgs {
                if !is_generator_code(d.code) {
                    continue;
                }
                let from = last_ins.get(m).copied().unwrap_or(0);
                let k = key(d);
                let pos = (from..merged.len())
                    .find(|&i| merged[i].1 == *m && key(&merged[i].0) > k)
                    .or_else(|| {
                        (from..merged.len())
                            .rev()
                            .find(|&i| merged[i].1 == *m)
                            .map(|i| i + 1)
                    })
                    .unwrap_or(merged.len().max(from));
                merged.insert(pos, (d.clone(), m.clone()));
                last_ins.insert(m.clone(), pos + 1);
            }
            for (d, m) in &g.level {
                merged.push((d.clone(), m.clone()));
            }
            merged
        }
    };
    let mut order = a.file_order.clone();
    for (_, m) in &msgs {
        if !order.contains(m) {
            order.push(m.clone());
        }
    }
    // SANY's semanticAnalysisVector: every file module gets its "Semantic
    // processing" line, also those without messages.
    for m in crate::semantic_order(ms) {
        if !order.contains(&m) {
            order.push(m);
        }
    }
    let mut out = String::new();
    let mut error_output = String::new();
    let mut modules: Vec<(String, Vec<Logged>)> = vec![];
    let mut shown = Errors::new();
    // A warning treated as an error (SEMANTIC_ANALYSIS_OR_LEVEL_CHECKING_FAILURE).
    let mut elevated = false;
    for m in &order {
        let mut mod_out: Vec<Logged> = vec![];
        let mine: Vec<&ErrorDetails> = msgs
            .iter()
            .filter(|(_, mm)| mm == m)
            .map(|(d, _)| d)
            .collect();
        for d in mine.iter().filter(|d| !is_level_code(d.code)) {
            shown.add(d.code, Some(&d.location), d.message.clone());
        }
        if shown.is_success() && opts.level_checking {
            for d in mine.iter().filter(|d| is_level_code(d.code)) {
                shown.add(d.code, Some(&d.location), d.message.clone());
            }
        }
        if shown.num_messages() > 0 {
            let ws = ctl.visible(shown.warning_details());
            if !ws.is_empty() {
                mod_out.push(Logged::warning(format!("*** Warnings: {}\n", ws.len())));
                elevated |= ctl.report(&mut mod_out, &ws);
            }
            let es = shown.error_details();
            if !es.is_empty() {
                let mut block = vec![Logged::error(format!(
                    "Semantic errors:\n\n*** Errors: {}\n",
                    es.len()
                ))];
                for e in es {
                    block.push(Logged::error(format!("{}\n\n", e)));
                }
                error_output.push_str(&render(&block));
                mod_out.extend(block);
            }
        }
        out.push_str(&render(&mod_out));
        modules.push((m.clone(), mod_out));
    }
    let mut failed = shown.is_failure() || elevated;
    let linted = !failed && !opts.failed_before && opts.level_checking && opts.linting;
    let mut lint_modules = vec![];
    let mut lint_output: Vec<Logged> = vec![];
    if linted {
        let mut lint: Vec<ErrorDetails> = vec![];
        let mut reals_interned = false;
        // Linter.lintRecords for every non-standard module.
        for m in &order {
            let Some(md) = ms.get_parsed(m) else { continue };
            if is_standard_module_node(md) || !a.file_order.contains(m) {
                continue;
            }
            lint_modules.push(m.clone());
            let Some(ml) = a.lint.get(m) else { continue };
            // Records of the module and of all modules it extends.
            let mut mods = vec![m.clone()];
            let mut i = 0;
            while i < mods.len() {
                if let Some(l) = a.lint.get(&mods[i]) {
                    for e in &l.extends {
                        if !mods.contains(e) {
                            mods.push(e.clone());
                        }
                    }
                }
                i += 1;
            }
            let all: Vec<&RecordInfo> = mods
                .iter()
                .filter_map(|n| a.lint.get(n))
                .flat_map(|l| l.records.iter())
                .collect();
            let same_domain = |r1: &RecordInfo, r2: &RecordInfo| {
                r1.fields.len() == r2.fields.len()
                    && r1.fields.iter().all(|f| r2.fields.contains(f))
            };
            for r in &ml.records {
                for (i, f) in r.fields.iter().enumerate() {
                    let Some(sloc) = ml.syms.get(f) else { continue };
                    // The strings the Linter's walks intern (it walks the
                    // value, then each value of the record, then each value
                    // of the records with the same fields, until it finds a
                    // declaration).
                    if !reals_interned {
                        let same: Vec<&RecordInfo> = all
                            .iter()
                            .copied()
                            .filter(|r2| same_domain(r2, r))
                            .collect();
                        let walks = std::iter::once(&r.walk[i])
                            .chain(r.walk.iter())
                            .chain(same.iter().flat_map(|r2| r2.walk.iter()));
                        for w in walks {
                            LintWalk::intern(*w);
                            reals_interned |= *w == Some(LintWalk::Reals);
                            if w.is_some() {
                                break;
                            }
                        }
                    }
                    if r.built[i] || r.built.iter().any(|b| *b) {
                        continue;
                    }
                    if all
                        .iter()
                        .filter(|r2| same_domain(r2, r))
                        .any(|r2| r2.built.iter().any(|b| *b))
                    {
                        continue;
                    }
                    let msg = format!(
                        "The field name \"{0}\" in the record constructor is identical to the existing definition or declaration\nnamed {0}, located at {1}.\nThe field in the record will not take the value of the {0} definition or declaration.\nIn TLA+, field names in records are strings, regardless of any similarly named declarations or definitions.\nTherefore, DOMAIN [{0} |-> ...] = {{\"{0}\"}} holds true.",
                        f, sloc
                    );
                    let d = ErrorDetails {
                        code: code::RECORD_CONSTRUCTOR_FIELD_NAME_CLASH,
                        location: r.field_locs[i].clone(),
                        message: msg,
                    };
                    shown.add(d.code, Some(&d.location), d.message.clone());
                    lint.push(d);
                }
            }
        }
        // Print linting warnings, respecting suppressed/elevated codes.
        let lint = ctl.visible(lint.iter().collect());
        failed |= ctl.report(&mut lint_output, &lint);
        out.push_str(&render(&lint_output));
    }
    SanyReport {
        output: out,
        error_output,
        failed,
        errors: shown,
        modules,
        linted,
        lint_modules,
        lint_output,
        const_plan: gen.map(|g| g.const_plan).unwrap_or_default(),
    }
}

/// [`SanyReport::const_plan`] alone (runs SANY's generator).
pub fn const_defn_plan(ms: &ModuleSet) -> Vec<crate::generator::ConstPlanEntry> {
    crate::generator::run_isolated(ms)
        .map(|g| g.const_plan)
        .unwrap_or_default()
}

// ------------------------------------------------------ built-in context

/// A built-in operator of SANY's global context (`Context.getGlobalContext()`,
/// an `OpDefNode` made from a `BuiltInOperators.BuiltInOperator`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuiltInOpDef {
    /// `getName()`
    pub name: String,
    /// `getKind() == ASTConstants.BuiltInKind`
    pub is_builtin_kind: bool,
    /// `isBuiltIn()`: the node is in the global context.
    pub is_builtin: bool,
    /// `isStandardModule()`
    pub is_standard_module: bool,
    /// `isParam()`
    pub is_param: bool,
    /// `isLocal()`
    pub is_local: bool,
    /// `getBody() != null`
    pub has_body: bool,
    /// `getArity()`
    pub arity: i32,
    /// `getParams().length` (the phony `FormalParamNode`s), `None` for
    /// `getParams() == null` (arity -1).
    pub params: Option<usize>,
    /// `level`
    pub level: u8,
    /// `getArgMaxLevels()`, `None` if not defined.
    pub arg_max_levels: Option<Vec<u8>>,
    /// `getArgWeights()`, `None` if not defined.
    pub arg_weights: Option<Vec<u8>>,
}

/// `Context.reInit()` followed by `Context.getGlobalContext().content()`:
/// the built-in operators as SANY's semantic graph initializes them for a
/// new spec (each call builds a fresh graph).
pub fn global_context() -> Vec<BuiltInOpDef> {
    use crate::level::{DefKind as LDK, Graph, NK};
    let g = Graph::new();
    g.global_context()
        .into_iter()
        .map(|id| {
            let n = &g.nodes[id];
            let d = match &n.kind {
                NK::OpDef(d) => d,
                _ => unreachable!("built-ins are OpDefNodes"),
            };
            let source = n
                .loc
                .rsplit(" of module ")
                .next()
                .filter(|_| n.loc.contains(" of module "))
                .unwrap_or("");
            BuiltInOpDef {
                name: n.name.to_string(),
                is_builtin_kind: d.kind == LDK::BuiltIn,
                is_builtin: d.kind == LDK::BuiltIn,
                is_standard_module: matches!(
                    source,
                    "FiniteSets"
                        | "Sequences"
                        | "Bags"
                        | "Naturals"
                        | "Integers"
                        | "Reals"
                        | "RealTime"
                        | "Randomization"
                        | "TLC"
                ),
                is_param: matches!(n.kind, NK::FormalParam),
                is_local: d.local,
                has_body: d.body.is_some(),
                arity: n.arity,
                // The phony FormalParamNodes are implicit in the Rust graph
                // (the XML exporter refers to them as `BuiltinParam`s).
                params: (n.arity >= 0).then_some(n.arity as usize),
                level: n.ld.level,
                arg_max_levels: (!d.levels_undefined).then(|| d.max_levels.clone()),
                arg_weights: (!d.levels_undefined).then(|| d.weights.clone()),
            }
        })
        .collect()
}

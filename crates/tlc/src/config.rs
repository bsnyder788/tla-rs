//! Port of TLC's model configuration (`.cfg`) parser,
//! `tlc2/tool/impl/ModelConfig.java`.
//!
//! The Java implementation tokenizes the configuration with SANY's JavaCC
//! generated `TLAplusParserTokenManager` in lexical state `SPEC` and then
//! interprets the token stream by hand. This module contains a hand-written
//! equivalent of that token manager (longest-match over the TLA+ token set,
//! `\*` and nested `(* *)` comments, JavaCC-compatible lexical error
//! messages) and a faithful port of `ModelConfig.parse()`.
//!
//! Supported directives: `CONSTANT(S)`, `CONSTRAINT(S)`,
//! `ACTION_CONSTRAINT(S)`, `INVARIANT(S)`, `INIT`, `NEXT`, `VIEW`,
//! `SYMMETRY`, `SPECIFICATION`, `PROPERTY`/`PROPERTIES`, `ALIAS`,
//! `POSTCONDITION(S)`, `_PERIODIC`, `_RL_REWARD`, `_POSSIBLE`,
//! `CHECK_DEADLOCK`.
//!
//! Constant values allowed by the Java grammar (`parseValue`): integers
//! (32 bit, `Integer.parseInt`), strings (no escape sequences), `TRUE`,
//! `FALSE`, sets `{v1, v2, ...}` and any other single token, which becomes a
//! model value. There are no tuples, records or negative numbers in the
//! config grammar (`-1` lexes as the model value `-` followed by `1`).

#![allow(dead_code)]

use crate::ec;
use crate::mp;

// ---------------------------------------------------------------------------
// Public data model
// ---------------------------------------------------------------------------

/// A value that may appear on the right-hand side of `=` in a CONSTANT
/// section (or as an argument in `F(1, 2) = ...`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CfgValue {
    /// `IntValue` (TLC integers are 32 bit; larger literals are a
    /// `NumberFormatException` in Java, see [`ConfigErrorKind::NumberFormat`]).
    Int(i32),
    /// `StringValue` (the contents between the quotes).
    Str(String),
    /// `BoolValue` (`TRUE` / `FALSE`).
    Bool(bool),
    /// `ModelValue.make(image)`: any other token.
    ModelValue(String),
    /// `SetEnumValue(elems, false)`: elements in source order, not
    /// normalized (duplicates are kept).
    Set(Vec<CfgValue>),
}

/// One `lhs = value` or `lhs(arg, ...) = value` line of a CONSTANT section
/// (a `Vect` `[lhs, arg1, ..., argN, value]` in Java).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstantAssignment {
    /// The left-hand side; `a!b!c` for instance-qualified names.
    pub name: String,
    pub args: Vec<CfgValue>,
    pub value: CfgValue,
}

/// Stores information from user's model configuration file.
///
/// Java's `Hashtable`s are represented as insertion-ordered vectors of
/// pairs (a later `put` with the same key replaces the value in place).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ModelConfig {
    pub config_file_name: String,
    /// `getConstants()`: main-module `=` assignments.
    pub constants: Vec<ConstantAssignment>,
    /// `getModConstants()`: `C = [Mod] value` assignments, keyed by module.
    pub mod_constants: Vec<(String, Vec<ConstantAssignment>)>,
    /// `getOverrides()`: main-module `lhs <- rhs` substitutions.
    pub overrides: Vec<(String, String)>,
    /// `overridesReverseMap`: rhs -> lhs.
    pub overrides_reverse_map: Vec<(String, String)>,
    /// `getModOverrides()`: `lhs <- [Mod] rhs`, keyed by module.
    pub mod_overrides: Vec<(String, Vec<(String, String)>)>,
    pub constraints: Vec<String>,
    pub action_constraints: Vec<String>,
    pub invariants: Vec<String>,
    pub properties: Vec<String>,
    pub post_conditions: Vec<String>,
    pub possible: Vec<String>,
    /// `""` if absent.
    pub init: String,
    pub next: String,
    pub view: String,
    pub symmetry: String,
    pub spec: String,
    pub alias: String,
    pub periodic: String,
    pub rl_reward: String,
    /// `None` = "undef" (not given in the config).
    pub check_deadlock: Option<bool>,
    /// `getRawConstants()`.
    pub raw_constants: Vec<String>,
    /// Names of the model values created while parsing (`ModelValue.make`
    /// for every identifier value), in creation order (`ModelValue.mvs`).
    pub model_values: Vec<String>,
    /// The strings parsing interns (`UniqueString`), in order: the names of
    /// model values (`ModelValue.make`) and the contents of strings
    /// (`new StringValue`). `ModelConfig.parse()` runs before SANY, so these
    /// take the first tokens.
    pub interned: Vec<String>,
}

pub const CONSTANT: &str = "CONSTANT";
pub const CONSTANTS: &str = "CONSTANTS";
pub const CONSTRAINT: &str = "CONSTRAINT";
pub const CONSTRAINTS: &str = "CONSTRAINTS";
pub const ACTION_CONSTRAINT: &str = "ACTION_CONSTRAINT";
pub const ACTION_CONSTRAINTS: &str = "ACTION_CONSTRAINTS";
pub const INVARIANT: &str = "INVARIANT";
pub const INVARIANTS: &str = "INVARIANTS";
pub const INIT: &str = "INIT";
pub const NEXT: &str = "NEXT";
pub const VIEW: &str = "VIEW";
pub const SYMMETRY: &str = "SYMMETRY";
pub const SPECIFICATION: &str = "SPECIFICATION";
pub const PROPERTY: &str = "PROPERTY";
pub const PROPERTIES: &str = "PROPERTIES";
pub const ALIAS: &str = "ALIAS";
pub const POSTCONDITION: &str = "POSTCONDITION";
pub const POSTCONDITIONS: &str = "POSTCONDITIONS";
pub const PERIODIC: &str = "_PERIODIC";
pub const RL_REWARD: &str = "_RL_REWARD";
pub const POSSIBLE: &str = "_POSSIBLE";
pub const CHECK_DEADLOCK: &str = "CHECK_DEADLOCK";

/// All keywords used in the configuration file (`ModelConfig.ALL_KEYWORDS`).
pub const ALL_KEYWORDS: [&str; 22] = [
    CONSTANT,
    CONSTANTS,
    CONSTRAINT,
    CONSTRAINTS,
    ACTION_CONSTRAINT,
    ACTION_CONSTRAINTS,
    INVARIANT,
    INVARIANTS,
    INIT,
    NEXT,
    VIEW,
    SYMMETRY,
    SPECIFICATION,
    PROPERTY,
    PROPERTIES,
    ALIAS,
    POSTCONDITION,
    POSTCONDITIONS,
    PERIODIC,
    RL_REWARD,
    POSSIBLE,
    CHECK_DEADLOCK,
];

fn is_keyword(s: &str) -> bool {
    ALL_KEYWORDS.contains(&s)
}

impl ModelConfig {
    pub fn get_constants(&self) -> &[ConstantAssignment] {
        &self.constants
    }
    pub fn get_mod_constants(&self) -> &[(String, Vec<ConstantAssignment>)] {
        &self.mod_constants
    }
    pub fn get_overrides(&self) -> &[(String, String)] {
        &self.overrides
    }
    /// Lookup in `getOverrides()`.
    pub fn get_override(&self, name: &str) -> Option<&str> {
        self.overrides
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.as_str())
    }
    /// `getOverridenSpecNameForConfigName`
    pub fn get_overriden_spec_name_for_config_name(&self, config_name: &str) -> Option<&str> {
        self.overrides_reverse_map
            .iter()
            .find(|(k, _)| k == config_name)
            .map(|(_, v)| v.as_str())
    }
    pub fn get_mod_overrides(&self) -> &[(String, Vec<(String, String)>)] {
        &self.mod_overrides
    }
    pub fn get_constraints(&self) -> &[String] {
        &self.constraints
    }
    pub fn get_action_constraints(&self) -> &[String] {
        &self.action_constraints
    }
    pub fn get_init(&self) -> &str {
        &self.init
    }
    pub fn get_next(&self) -> &str {
        &self.next
    }
    pub fn get_view(&self) -> &str {
        &self.view
    }
    /// `configDefinesSpecification()`
    pub fn config_defines_specification(&self) -> bool {
        !java_trim(&self.spec).is_empty()
    }
    /// `getSymmetry()`. Java returns `""` when the system property
    /// `tlc2.tool.impl.ModelConfig.nosymmetry` is set; use
    /// [`ModelConfig::get_symmetry_nosymmetry`] for that.
    pub fn get_symmetry(&self) -> &str {
        &self.symmetry
    }
    pub fn get_symmetry_nosymmetry(&self, nosymmetry: bool) -> &str {
        if nosymmetry {
            ""
        } else {
            &self.symmetry
        }
    }
    pub fn get_invariants(&self) -> &[String] {
        &self.invariants
    }
    pub fn get_possible(&self) -> &[String] {
        &self.possible
    }
    pub fn get_spec(&self) -> &str {
        &self.spec
    }
    pub fn get_properties(&self) -> &[String] {
        &self.properties
    }
    pub fn get_alias(&self) -> &str {
        &self.alias
    }
    pub fn get_post_conditions(&self) -> &[String] {
        &self.post_conditions
    }
    pub fn get_periodic(&self) -> &str {
        &self.periodic
    }
    pub fn get_rl_reward(&self) -> &str {
        &self.rl_reward
    }
    /// `getCheckDeadlock()`: defaults to `true` when not specified.
    pub fn get_check_deadlock(&self) -> bool {
        self.check_deadlock.unwrap_or(true)
    }
    /// `getRawConstants()`: all CONSTANT or CONSTANTS statements as they
    /// appear in the config file (re-assembled from tokens).
    pub fn get_raw_constants(&self) -> &[String] {
        &self.raw_constants
    }

    /// `getConstantsAsList()`: each element is `["field", "value"]` for an
    /// assignment or `["field <- value"]` for a replacement.
    pub fn get_constants_as_list(&self) -> Vec<Vec<String>> {
        self.raw_constants
            .iter()
            .flat_map(|s| java_split(s, "\n"))
            .map(|s| java_trim(&s).to_string())
            .filter(|s| !(s == CONSTANT || s == CONSTANTS))
            .map(|s| java_split(&s, " = "))
            .collect()
    }
}

/// Java's `String.trim()`: strips leading/trailing chars `<= ' '`.
fn java_trim(s: &str) -> &str {
    s.trim_matches(|c: char| c <= ' ')
}

/// Java's `String.split(literal)` (the delimiters used here contain no regex
/// meta characters): trailing empty strings are removed.
fn java_split(s: &str, delim: &str) -> Vec<String> {
    if !s.contains(delim) {
        return vec![s.to_string()];
    }
    let mut parts: Vec<String> = s.split(delim).map(str::to_string).collect();
    while parts.last().is_some_and(|p| p.is_empty()) {
        parts.pop();
    }
    parts
}

// ---------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConfigErrorKind {
    /// `tlc2.tool.ConfigFileException` (a `TLCRuntimeException` carrying an
    /// EC code and parameters).
    ConfigFile,
    /// An uncaught `java.lang.NumberFormatException` thrown by
    /// `Integer.parseInt` for a number literal that is not a decimal 32 bit
    /// integer (e.g. `\o17`, `99999999999`). `params[0]` is the literal.
    NumberFormat,
    /// `ValueVec`'s `util.WrongInvocationException` (a set literal with
    /// more than `-maxSetSize` elements); `params[0]` is TLC's report.
    WrongInvocation,
}

/// Error raised while parsing a model configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfigError {
    pub kind: ConfigErrorKind,
    /// EC code (one of `ec::CFG_*`; `ec::GENERAL` for NumberFormat).
    pub code: i32,
    pub params: Vec<String>,
}

impl ConfigError {
    /// `new ConfigFileException(code, params)`. Like Java (whose constructor
    /// calls `MP.getMessage(int, String[])`), this records `(code, params)`
    /// with the subscribed MP recorders.
    pub fn config_file(code: i32, params: Vec<String>) -> Self {
        mp::record(code, &params);
        ConfigError {
            kind: ConfigErrorKind::ConfigFile,
            code,
            params,
        }
    }

    fn number_format(input: &str) -> Self {
        ConfigError {
            kind: ConfigErrorKind::NumberFormat,
            code: ec::GENERAL,
            params: vec![input.to_string()],
        }
    }

    /// Java's `getMessage()` of the exception. For ConfigFileException this
    /// is `MP.getMessage(code, params)` (NONE class, i.e. without the
    /// `Error: ` prefix); TLC prints it via `MP.printTLCRuntimeException`,
    /// i.e. `mp::get_message(mp::ERROR, code, params)`.
    pub fn message(&self) -> String {
        match self.kind {
            ConfigErrorKind::ConfigFile => mp::get_message(mp::NONE, self.code, &self.params),
            ConfigErrorKind::NumberFormat => format!("For input string: \"{}\"", self.params[0]),
            ConfigErrorKind::WrongInvocation => crate::value::too_many_elements().into_msg(),
        }
    }
}

impl std::fmt::Display for ConfigError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for ConfigError {}

fn cfg_err(code: i32, params: &[&str]) -> ConfigError {
    ConfigError::config_file(code, params.iter().map(|s| s.to_string()).collect())
}

// ---------------------------------------------------------------------------
// Entry points
// ---------------------------------------------------------------------------

/// Parses the configuration `src`. `file_name` is the configuration file name
/// as given to `new ModelConfig(fileName, ...)`; if it ends with `.tla` the
/// configuration is extracted from the `---- CONFIG <name> ----` section of a
/// monolithic spec (`MonolithSpecExtractor.config`), where `<name>` is
/// `file_name` with `.tla` removed.
pub fn parse(src: &str, file_name: &str) -> Result<ModelConfig, ConfigError> {
    let text: String = if file_name.ends_with(".tla") {
        {
            let stem = std::path::Path::new(file_name)
                .file_stem()
                .map(|s| s.to_string_lossy().to_string())
                .unwrap_or_else(|| file_name.replace(".tla", ""));
            monolith_config(src, &stem)
        }
    } else {
        src.to_string()
    };
    let mut cfg = ModelConfig {
        config_file_name: file_name.to_string(),
        ..Default::default()
    };
    Parser::new(&text).parse(&mut cfg)?;
    Ok(cfg)
}

/// Reads and parses a configuration file. A missing/unreadable file yields
/// `EC.CFG_ERROR_READING_FILE` with parameters `[file_name, reason]` (Java
/// prints this error and exits with
/// `ec::error_constant_to_exit_status(ec::CFG_ERROR_READING_FILE)`).
pub fn parse_file(path: &str) -> Result<ModelConfig, ConfigError> {
    match std::fs::read(path) {
        Ok(bytes) => parse(&String::from_utf8_lossy(&bytes), path),
        Err(e) => {
            let reason = if e.kind() == std::io::ErrorKind::NotFound {
                "File not found.".to_string()
            } else {
                e.to_string()
            };
            Err(cfg_err(ec::CFG_ERROR_READING_FILE, &[path, &reason]))
        }
    }
}

/// `MonolithSpecExtractor.getConfig`: the configuration file of the
/// configuration (file) name `config_file`: a monolith spec (`.tla`) is its
/// own configuration file, otherwise `.cfg` is appended.
pub fn get_config(config_file: &str) -> String {
    if config_file.ends_with(".tla") {
        return config_file.to_string();
    }
    format!("{}.cfg", config_file)
}

/// `MonolithSpecExtractor.config`: returns the lines between
/// `-----* CONFIG <config_name> -----*` and the next `====...` line, trimmed.
pub fn monolith_config(src: &str, config_name: &str) -> String {
    let mut config = String::new();
    for line in java_read_lines(src) {
        if !config.is_empty() && line.starts_with("====") {
            break;
        }
        if config.is_empty() && is_config_marker(line, config_name) {
            config.push(' '); // activate.
            continue; // skip to next line/don't include marker.
        }
        if !config.is_empty() {
            config.push_str(line);
            config.push('\n');
        }
    }
    java_trim(&config).to_string()
}

/// `BufferedReader.readLine` semantics: lines end at `\n`, `\r` or `\r\n`.
fn java_read_lines(src: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let bytes = src.as_bytes();
    let mut start = 0;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\n' => {
                lines.push(&src[start..i]);
                i += 1;
                start = i;
            }
            b'\r' => {
                lines.push(&src[start..i]);
                i += 1;
                if i < bytes.len() && bytes[i] == b'\n' {
                    i += 1;
                }
                start = i;
            }
            _ => i += 1,
        }
    }
    if start < bytes.len() {
        lines.push(&src[start..]);
    }
    lines
}

fn is_java_ws(c: char) -> bool {
    // java.util.regex \s: [ \t\n\x0B\f\r]
    matches!(c, ' ' | '\t' | '\n' | '\x0B' | '\x0C' | '\r')
}

/// `line.matches("-----*\\s*CONFIG\\s+" + quote(name) + "\\s*-----*")`
fn is_config_marker(line: &str, name: &str) -> bool {
    let dashes = line.chars().take_while(|&c| c == '-').count();
    if dashes < 4 {
        return false;
    }
    let rest = line[dashes..].trim_start_matches(is_java_ws);
    let Some(rest) = rest.strip_prefix("CONFIG") else {
        return false;
    };
    let after_ws = rest.trim_start_matches(is_java_ws);
    if after_ws.len() == rest.len() {
        return false; // \s+ requires at least one whitespace
    }
    let Some(rest) = after_ws.strip_prefix(name) else {
        return false;
    };
    let rest = rest.trim_start_matches(is_java_ws);
    rest.len() >= 4 && rest.chars().all(|c| c == '-')
}

// ---------------------------------------------------------------------------
// Tokenizer (TLAplusParserTokenManager, lexical state SPEC)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    Eof,
    Number,
    Str,
    Other,
}

#[derive(Debug, Clone)]
struct Token {
    kind: TokKind,
    image: String,
    begin_line: u32,
}

/// Fixed-string tokens of the SPEC lexical state (keywords, punctuation,
/// operators and their Unicode alternatives).
const FIXED_TOKENS: &[&str] = &[
    "[",
    "!",
    "#",
    "$",
    "%",
    "&",
    "'",
    "(",
    ")",
    "*",
    "+",
    ",",
    "-",
    ".",
    "/",
    ":",
    "<",
    "=",
    ">",
    "\\",
    "]",
    "^",
    "_",
    "{",
    "|",
    "}",
    "~",
    "¬",
    "×",
    "÷",
    "‖",
    "‥",
    "…",
    "‼",
    "⁇",
    "⁺",
    "←",
    "→",
    "↝",
    "↦",
    "⇒",
    "⇔",
    "⇸",
    "∀",
    "∃",
    "∈",
    "∉",
    "∘",
    "∝",
    "∧",
    "∨",
    "∩",
    "∪",
    "∷",
    "∼",
    "≀",
    "≃",
    "≅",
    "≈",
    "≍",
    "≐",
    "≔",
    "≜",
    "≠",
    "≡",
    "≤",
    "≥",
    "≪",
    "≫",
    "≺",
    "≻",
    "⊂",
    "⊃",
    "⊆",
    "⊇",
    "⊎",
    "⊏",
    "⊐",
    "⊑",
    "⊒",
    "⊓",
    "⊔",
    "⊕",
    "⊖",
    "⊗",
    "⊘",
    "⊙",
    "⊢",
    "⊣",
    "⊨",
    "⋅",
    "⋆",
    "□",
    "◇",
    "●",
    "◯",
    "⟨",
    "⟩",
    "⩴",
    "⪯",
    "⪰",
    "⫤",
    "!!",
    "##",
    "$$",
    "%%",
    "&&",
    "**",
    "++",
    "--",
    "-.",
    "->",
    "-|",
    "..",
    "//",
    "/=",
    "/\\",
    "::",
    ":=",
    ":>",
    "<-",
    "<:",
    "<<",
    "<=",
    "<>",
    "=<",
    "==",
    "=>",
    "=|",
    ">=",
    ">>",
    "??",
    "@@",
    "BY",
    "IF",
    "IN",
    "[]",
    "\\/",
    "\\A",
    "\\E",
    "\\X",
    "\\o",
    "]_",
    "^#",
    "^*",
    "^+",
    "^^",
    "|-",
    "|=",
    "||",
    "~>",
    "⟩_",
    "(+)",
    "(-)",
    "(.)",
    "(/)",
    "-|-",
    "...",
    "::=",
    "<=>",
    ">>_",
    "DEF",
    "LET",
    "NEW",
    "QED",
    "SF_",
    "USE",
    "WF_",
    "\\AA",
    "\\EE",
    "\\gg",
    "\\in",
    "\\ll",
    "\\wr",
    "|->",
    "(\\X)",
    "-+->",
    "CASE",
    "DEFS",
    "ELSE",
    "HAVE",
    "HIDE",
    "ONLY",
    "PICK",
    "TAKE",
    "THEN",
    "WITH",
    "\\cap",
    "\\cup",
    "\\div",
    "\\geq",
    "\\leq",
    "\\lor",
    "\\neg",
    "\\sim",
    "AXIOM",
    "LEMMA",
    "LOCAL",
    "OTHER",
    "PROOF",
    "PROVE",
    "STATE",
    "UNION",
    "\\cdot",
    "\\circ",
    "\\cong",
    "\\land",
    "\\lnot",
    "\\odot",
    "\\prec",
    "\\star",
    "\\succ",
    "ACTION",
    "ASSUME",
    "CHOOSE",
    "DEFINE",
    "DOMAIN",
    "EXCEPT",
    "LAMBDA",
    "MODULE",
    "SUBSET",
    "\\asymp",
    "\\doteq",
    "\\equiv",
    "\\notin",
    "\\oplus",
    "\\simeq",
    "\\sqcap",
    "\\sqcup",
    "\\times",
    "\\union",
    "\\uplus",
    "ACTIONS",
    "ENABLED",
    "EXTENDS",
    "OBVIOUS",
    "OMITTED",
    "THEOREM",
    "WITNESS",
    "[]PROVE",
    "\\approx",
    "\\bullet",
    "\\exists",
    "\\forall",
    "\\ominus",
    "\\oslash",
    "\\otimes",
    "\\preceq",
    "\\propto",
    "\\subset",
    "\\succeq",
    "\\supset",
    "CONSTANT",
    "INSTANCE",
    "SUFFICES",
    "TEMPORAL",
    "VARIABLE",
    "[]ASSUME",
    "\\bigcirc",
    "CONSTANTS",
    "COROLLARY",
    "RECURSIVE",
    "TEMPORALS",
    "UNCHANGED",
    "VARIABLES",
    "\\sqsubset",
    "\\sqsupset",
    "\\subseteq",
    "\\supseteq",
    "ASSUMPTION",
    "\\intersect",
    "PROPOSITION",
    "\\sqsubseteq",
    "\\sqsupseteq",
];

struct Lexer {
    buf: Vec<u16>,
    lines: Vec<u32>,
    cols: Vec<u32>,
    pos: usize,
    fixed: Vec<Vec<u16>>,
}

fn is_letter(c: u16) -> bool {
    (c >= b'a' as u16 && c <= b'z' as u16) || (c >= b'A' as u16 && c <= b'Z' as u16)
}
fn is_digit(c: u16) -> bool {
    c >= b'0' as u16 && c <= b'9' as u16
}
fn is_ident_char(c: u16) -> bool {
    is_letter(c) || is_digit(c) || c == b'_' as u16
}
fn is_alnum(c: u16) -> bool {
    is_letter(c) || is_digit(c)
}
const fn ch(c: u8) -> u16 {
    c as u16
}

impl Lexer {
    fn new(text: &str) -> Self {
        // The lexer requires a \* comment to end with a newline, which a
        // configuration may lack, e.g. because MonolithSpecExtractor strips
        // it from embedded configurations. TLC used to take any lexical
        // error for the end of the file, which hid this for a trailing
        // comment, but also silently dropped all directives after other
        // lexical errors, see https://github.com/tlaplus/tlaplus/issues/1455
        let mut buf: Vec<u16> = text.encode_utf16().collect();
        buf.push(ch(b'\n'));
        // SimpleCharStream.UpdateLineColumn (tabSize 8).
        let mut lines = Vec::with_capacity(buf.len());
        let mut cols = Vec::with_capacity(buf.len());
        let (mut line, mut column) = (1u32, 0u32);
        let (mut prev_lf, mut prev_cr) = (false, false);
        for &c in &buf {
            column += 1;
            if prev_lf {
                prev_lf = false;
                column = 1;
                line += 1;
            } else if prev_cr {
                prev_cr = false;
                if c == ch(b'\n') {
                    prev_lf = true;
                } else {
                    column = 1;
                    line += 1;
                }
            }
            if c == ch(b'\r') {
                prev_cr = true;
            } else if c == ch(b'\n') {
                prev_lf = true;
            } else if c == ch(b'\t') {
                column -= 1;
                column += 8 - (column % 8);
            }
            lines.push(line);
            cols.push(column);
        }
        let fixed = FIXED_TOKENS
            .iter()
            .map(|s| s.encode_utf16().collect())
            .collect();
        Lexer {
            buf,
            lines,
            cols,
            pos: 0,
            fixed,
        }
    }

    fn at(&self, i: usize) -> Option<u16> {
        self.buf.get(i).copied()
    }

    fn starts_with(&self, i: usize, s: &[u16]) -> bool {
        self.buf.len() >= i + s.len() && &self.buf[i..i + s.len()] == s
    }

    fn starts_with_str(&self, i: usize, s: &str) -> bool {
        let v: Vec<u16> = s.encode_utf16().collect();
        self.starts_with(i, &v)
    }

    fn eof_error(&self) -> String {
        // EOF inside a MORE sequence (comment): JavaCC reports the position
        // after the last character read, with an empty "after" image.
        let last = self.buf.len() - 1;
        let c = self.buf[last];
        let (mut line, mut col) = (self.lines[last], self.cols[last]);
        if c == ch(b'\n') || c == ch(b'\r') {
            line += 1;
            col = 0;
        } else {
            col += 1;
        }
        lexical_error(true, line, col, "", c)
    }

    /// `getNextToken()`; `Err` carries the `TokenMgrError` message.
    fn next_token(&mut self) -> Result<Token, String> {
        loop {
            // SKIP: " " | "\t" | "\n" | "\r"
            while let Some(c) = self.at(self.pos) {
                if c == ch(b' ') || c == ch(b'\t') || c == ch(b'\n') || c == ch(b'\r') {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            if self.pos >= self.buf.len() {
                return Ok(Token {
                    kind: TokKind::Eof,
                    image: String::new(),
                    begin_line: self.lines[self.buf.len() - 1],
                });
            }
            let p = self.pos;
            if self.starts_with_str(p, "(*") {
                self.skip_block_comment()?;
                continue;
            }
            if self.starts_with_str(p, "\\*") {
                self.skip_eol_comment()?;
                continue;
            }
            return self.lex_token();
        }
    }

    fn skip_block_comment(&mut self) -> Result<(), String> {
        // "(*" or "(*." -> IN_COMMENT; nested "(*" -> EMBEDDED (bracketCount).
        self.pos += 2;
        if self.at(self.pos) == Some(ch(b'.')) {
            self.pos += 1;
        }
        let mut depth = 1u32;
        loop {
            if self.pos >= self.buf.len() {
                return Err(self.eof_error());
            }
            if self.starts_with_str(self.pos, "(*") {
                depth += 1;
                self.pos += 2;
                if self.at(self.pos) == Some(ch(b'.')) {
                    self.pos += 1;
                }
            } else if self.starts_with_str(self.pos, "*)") {
                depth -= 1;
                self.pos += 2;
                if depth == 0 {
                    return Ok(());
                }
            } else {
                self.pos += 1;
            }
        }
    }

    fn skip_eol_comment(&mut self) -> Result<(), String> {
        self.pos += 2;
        loop {
            match self.at(self.pos) {
                None => return Err(self.eof_error()),
                Some(c) if c == ch(b'\n') => {
                    self.pos += 1;
                    return Ok(());
                }
                Some(c) if c == ch(b'\r') => {
                    self.pos += 1;
                    if self.at(self.pos) == Some(ch(b'\n')) {
                        self.pos += 1;
                    }
                    return Ok(());
                }
                Some(_) => self.pos += 1,
            }
        }
    }

    fn run_len(&self, from: usize, pred: fn(u16) -> bool) -> usize {
        let mut i = from;
        while i < self.buf.len() && pred(self.buf[i]) {
            i += 1;
        }
        i - from
    }

    /// Longest IDENTIFIER match at `p` (CASE0 | CASE1 | CASE2 | CASE3 | CASE6
    /// | CASEN | "@" | NUMBER_SET).
    fn ident_len(&self, p: usize) -> usize {
        let c = self.buf[p];
        if c == ch(b'@') || c == 0x2115 || c == 0x2124 || c == 0x211D {
            return 1;
        }
        let run = self.run_len(p, is_ident_char);
        if run == 0 {
            return 0;
        }
        if is_letter(c) {
            if (c == ch(b'W') || c == ch(b'S')) && self.at(p + 1) == Some(ch(b'F')) {
                // CASE2 excludes 'F' as second char; CASE3: ("WF"|"SF") ((L|D)(L|_|D)*)?
                return match self.at(p + 2) {
                    Some(n) if is_alnum(n) => run,
                    _ => 2,
                };
            }
            return run;
        }
        // CASE0 ("_"...) and CASE1/CASEN (digit...) need at least one letter.
        if self.buf[p..p + run].iter().any(|&x| is_letter(x)) {
            run
        } else {
            0
        }
    }

    /// NUMBER_LITERAL: D+ | \o[0-7]+ | \b[01]+ | \h[0-9a-fA-F]+
    fn number_len(&self, p: usize) -> usize {
        let c = self.buf[p];
        if is_digit(c) {
            return self.run_len(p, is_digit);
        }
        if c == ch(b'\\') {
            let pred: fn(u16) -> bool = match self.at(p + 1) {
                Some(x) if x == ch(b'o') || x == ch(b'O') => |x| x >= ch(b'0') && x <= ch(b'7'),
                Some(x) if x == ch(b'b') || x == ch(b'B') => |x| x == ch(b'0') || x == ch(b'1'),
                Some(x) if x == ch(b'h') || x == ch(b'H') => |x| {
                    is_digit(x)
                        || (x >= ch(b'a') && x <= ch(b'f'))
                        || (x >= ch(b'A') && x <= ch(b'F'))
                },
                _ => return 0,
            };
            let n = self.run_len(p + 2, pred);
            if n > 0 {
                return n + 2;
            }
        }
        0
    }

    /// STRING_LITERAL: `"` (~["\"","\n","\r","\\"] | "\\" ["n","t","r","f","\\","\""])* `"`.
    /// `Ok(len)` on a complete literal, `Err(dead)` with the index of the
    /// first character that cannot continue the literal.
    fn string_len(&self, p: usize) -> Result<usize, usize> {
        let mut i = p + 1;
        loop {
            let Some(c) = self.at(i) else { return Err(i) };
            if c == ch(b'"') {
                return Ok(i + 1 - p);
            }
            if c == ch(b'\n') || c == ch(b'\r') {
                return Err(i);
            }
            if c == ch(b'\\') {
                match self.at(i + 1) {
                    Some(e) if b"ntrf\\\"".iter().any(|&x| ch(x) == e) => i += 2,
                    _ => return Err(i + 1),
                }
                continue;
            }
            i += 1;
        }
    }

    /// BAND / BOR: (CASE1x | CASE2x | CASE6x) followed by "./\\" or ".\\/".
    fn junction_len(&self, p: usize) -> usize {
        let run = self.run_len(p, is_alnum);
        if run == 0 {
            return 0;
        }
        let c = self.buf[p];
        let ok = if is_digit(c) {
            true
        } else if c == ch(b'W') || c == ch(b'S') {
            run >= 2 && self.buf[p + 1] != ch(b'F')
        } else {
            true
        };
        if ok && (self.starts_with_str(p + run, "./\\") || self.starts_with_str(p + run, ".\\/")) {
            run + 3
        } else {
            0
        }
    }

    /// ProofStepLexeme, ProofImplicitStepLexeme, ProofStepDotLexeme,
    /// BareLevelLexeme, UnnumberedStepLexeme.
    fn proof_step_len(&self, p: usize) -> usize {
        if self.buf[p] != ch(b'<') {
            return 0;
        }
        let mut i = p + 1;
        let numbered = match self.at(i) {
            Some(c) if is_digit(c) => {
                i += self.run_len(i, is_digit);
                true
            }
            Some(c) if c == ch(b'+') || c == ch(b'*') => {
                i += 1;
                false
            }
            _ => return 0,
        };
        if self.at(i) != Some(ch(b'>')) {
            return 0;
        }
        i += 1;
        let mut best = i - p; // BareLevelLexeme
        let ident = self.run_len(i, is_ident_char);
        let alnum = self.run_len(i, is_alnum);
        if numbered && ident > 0 {
            best = best.max(i + ident - p);
        }
        if !numbered && alnum > 0 {
            best = best.max(i + alnum - p);
        }
        if ident > 0 {
            let dots = self.run_len(i + ident, |c| c == ch(b'.'));
            if dots > 0 {
                best = best.max(i + ident + dots - p);
            }
        }
        match self.at(i) {
            Some(c) if c == ch(b'*') || c == ch(b'-') => {
                best = best.max(i + 1 + self.run_len(i + 1, |c| c == ch(b'.')) - p);
            }
            Some(c) if c == ch(b'.') => {
                best = best.max(i + self.run_len(i, |c| c == ch(b'.')) - p);
            }
            _ => {}
        }
        best
    }

    /// SEPARATOR, END_MODULE and _BM0 (begin module).
    fn module_marker_len(&self, p: usize) -> usize {
        let c = self.buf[p];
        if c == ch(b'-') {
            let dashes = self.run_len(p, |c| c == ch(b'-'));
            if dashes >= 4 {
                let spaces = self.run_len(p + dashes, |c| c == ch(b' '));
                if self.starts_with_str(p + dashes + spaces, "MODULE") {
                    return dashes + spaces + 6;
                }
                return dashes;
            }
        } else if c == ch(b'=') {
            let eqs = self.run_len(p, |c| c == ch(b'='));
            if eqs >= 4 {
                return eqs;
            }
        }
        0
    }

    fn lex_token(&mut self) -> Result<Token, String> {
        let p = self.pos;
        let mut best = 0usize;
        let mut kind = TokKind::Other;
        let mut dead_hint = p; // furthest position a partial match reached
        for f in &self.fixed {
            if self.starts_with(p, f) {
                best = best.max(f.len());
            } else {
                // partial prefix (for the lexical error position)
                let mut k = 0;
                while k < f.len() && p + k < self.buf.len() && self.buf[p + k] == f[k] {
                    k += 1;
                }
                dead_hint = dead_hint.max(p + k);
            }
        }
        best = best.max(self.ident_len(p));
        best = best.max(self.junction_len(p));
        best = best.max(self.proof_step_len(p));
        best = best.max(self.module_marker_len(p));
        let num = self.number_len(p);
        if num > best {
            best = num;
            kind = TokKind::Number;
        }
        if self.buf[p] == ch(b'"') {
            match self.string_len(p) {
                Ok(n) => {
                    if n > best {
                        best = n;
                        kind = TokKind::Str;
                    }
                }
                Err(dead) => dead_hint = dead_hint.max(dead),
            }
        }
        if best == 0 {
            return Err(self.lexical_error_at(p, dead_hint));
        }
        let image = String::from_utf16_lossy(&self.buf[p..p + best]);
        self.pos = p + best;
        Ok(Token {
            kind,
            image,
            begin_line: self.lines[p],
        })
    }

    /// TokenMgrError for a token starting at `start` that dies at `dead`.
    fn lexical_error_at(&self, start: usize, dead: usize) -> String {
        let dead = dead.min(self.buf.len() - 1);
        let c = self.buf[dead];
        let (mut line, mut col) = (self.lines[dead], self.cols[dead]);
        if dead + 1 >= self.buf.len() {
            // EOFSeen
            let after = if dead == start {
                String::new()
            } else {
                String::from_utf16_lossy(&self.buf[start..=dead])
            };
            if c == ch(b'\n') || c == ch(b'\r') {
                line += 1;
                col = 0;
            } else {
                col += 1;
            }
            lexical_error(true, line, col, &after, c)
        } else {
            let after = if dead == start {
                String::new()
            } else {
                String::from_utf16_lossy(&self.buf[start..dead])
            };
            lexical_error(false, line, col, &after, c)
        }
    }
}

/// `TokenMgrError.addEscapes`
fn add_escapes(s: &[u16]) -> String {
    let mut r = String::new();
    for &c in s {
        match c {
            0 => {}
            0x08 => r.push_str("\\b"),
            0x09 => r.push_str("\\t"),
            0x0a => r.push_str("\\n"),
            0x0c => r.push_str("\\f"),
            0x0d => r.push_str("\\r"),
            0x22 => r.push_str("\\\""),
            0x27 => r.push_str("\\'"),
            0x5c => r.push_str("\\\\"),
            c if !(0x20..=0x7e).contains(&c) => r.push_str(&format!("\\u{:04x}", c)),
            c => r.push(c as u8 as char),
        }
    }
    r
}

/// `TokenMgrError.LexicalError`
fn lexical_error(eof_seen: bool, line: u32, col: u32, after: &str, cur: u16) -> String {
    let after16: Vec<u16> = after.encode_utf16().collect();
    let encountered = if eof_seen {
        "<EOF> ".to_string()
    } else {
        format!("\"{}\" ({}), ", add_escapes(&[cur]), cur)
    };
    format!(
        "Lexical error at line {}, column {}.  Encountered: {}after : \"{}\"",
        line,
        col,
        encountered,
        add_escapes(&after16)
    )
}

// ---------------------------------------------------------------------------
// Parser (ModelConfig.parse)
// ---------------------------------------------------------------------------

struct Parser {
    lexer: Lexer,
    /// `scs.getBeginLine()`: begin line of the most recent token.
    begin_line: u32,
    /// Model values in creation order (`ModelValue.mvTable`).
    model_values: Vec<String>,
    model_value_set: std::collections::HashSet<String>,
    /// See `ModelConfig::interned`.
    interned: Vec<String>,
}

impl Parser {
    fn new(text: &str) -> Self {
        Parser {
            lexer: Lexer::new(text),
            begin_line: 1,
            model_values: Vec::new(),
            model_value_set: std::collections::HashSet::new(),
            interned: Vec::new(),
        }
    }

    fn next(&mut self) -> Result<Token, ConfigError> {
        match self.lexer.next_token() {
            Ok(t) => {
                self.begin_line = t.begin_line;
                Ok(t)
            }
            Err(msg) => Err(cfg_err(ec::CFG_LEXICAL_ERROR, &[&msg])),
        }
    }

    /// `getNextToken(tmgr, buf)`: also appends `image + " "` to `buf`.
    fn next_buf(&mut self, buf: &mut String) -> Result<Token, ConfigError> {
        let t = self.next()?;
        buf.push_str(&t.image);
        buf.push(' ');
        Ok(t)
    }

    fn line(&self) -> String {
        self.begin_line.to_string()
    }

    /// Single-identifier directive (INIT, NEXT, ...).
    fn single(
        &mut self,
        slot: &mut String,
        keyword: &str,
        loc: &str,
    ) -> Result<Token, ConfigError> {
        let tt = self.next()?;
        if tt.kind == TokKind::Eof {
            return Err(cfg_err(ec::CFG_MISSING_ID, &[loc, keyword]));
        }
        let old = std::mem::replace(slot, tt.image.clone());
        if !old.is_empty() {
            return Err(cfg_err(ec::CFG_TWICE_KEYWORD, &[loc, keyword]));
        }
        self.next()
    }

    /// List directive (INVARIANT, PROPERTY, ...): identifiers until the next
    /// keyword or EOF.
    fn list(&mut self, list: &mut Vec<String>) -> Result<Token, ConfigError> {
        loop {
            let tt = self.next()?;
            if tt.kind == TokKind::Eof || is_keyword(&tt.image) {
                return Ok(tt);
            }
            list.push(tt.image);
        }
    }

    fn parse(&mut self, cfg: &mut ModelConfig) -> Result<(), ConfigError> {
        let mut raw_constants: Vec<String> = Vec::new();
        let mut tt = self.next()?;
        while tt.kind != TokKind::Eof {
            let tval = tt.image.clone();
            let loc = self.line();
            match tval.as_str() {
                INIT => tt = self.single(&mut cfg.init, INIT, &loc)?,
                NEXT => tt = self.single(&mut cfg.next, NEXT, &loc)?,
                SPECIFICATION => tt = self.single(&mut cfg.spec, SPECIFICATION, &loc)?,
                VIEW => tt = self.single(&mut cfg.view, VIEW, &loc)?,
                SYMMETRY => tt = self.single(&mut cfg.symmetry, SYMMETRY, &loc)?,
                ALIAS => tt = self.single(&mut cfg.alias, ALIAS, &loc)?,
                PERIODIC => tt = self.single(&mut cfg.periodic, PERIODIC, &loc)?,
                RL_REWARD => tt = self.single(&mut cfg.rl_reward, RL_REWARD, &loc)?,
                POSTCONDITION | POSTCONDITIONS => tt = self.list(&mut cfg.post_conditions)?,
                INVARIANT | INVARIANTS => tt = self.list(&mut cfg.invariants)?,
                PROPERTY | PROPERTIES => tt = self.list(&mut cfg.properties)?,
                CONSTRAINT | CONSTRAINTS => tt = self.list(&mut cfg.constraints)?,
                ACTION_CONSTRAINT | ACTION_CONSTRAINTS => {
                    tt = self.list(&mut cfg.action_constraints)?
                }
                POSSIBLE => tt = self.list(&mut cfg.possible)?,
                CONSTANT | CONSTANTS => {
                    let mut buf = tval.clone();
                    let r = self.constants(cfg, &mut buf, &loc);
                    raw_constants.push(buf);
                    tt = r?;
                }
                CHECK_DEADLOCK => {
                    tt = self.next()?;
                    if tt.kind == TokKind::Eof {
                        return Err(cfg_err(ec::CFG_MISSING_ID, &[&loc, CHECK_DEADLOCK]));
                    }
                    let value = match tt.image.as_str() {
                        "TRUE" => true,
                        "FALSE" => false,
                        _ => {
                            return Err(cfg_err(
                                ec::CFG_EXPECTED_SYMBOL,
                                &[&self.line(), "TRUE or FALSE"],
                            ));
                        }
                    };
                    let previous = cfg.check_deadlock.replace(value);
                    if previous.is_some() {
                        return Err(cfg_err(ec::CFG_TWICE_KEYWORD, &[&loc, CHECK_DEADLOCK]));
                    }
                    tt = self.next()?;
                }
                _ => {
                    return Err(cfg_err(
                        ec::CFG_EXPECTED_SYMBOL,
                        &[&self.line(), "a keyword"],
                    ));
                }
            }
        }
        cfg.raw_constants = raw_constants;
        cfg.model_values = std::mem::take(&mut self.model_values);
        cfg.interned = std::mem::take(&mut self.interned);
        Ok(())
    }

    /// Body of a CONSTANT(S) section; returns the token that ended it.
    fn constants(
        &mut self,
        cfg: &mut ModelConfig,
        buf: &mut String,
        loc: &str,
    ) -> Result<Token, ConfigError> {
        loop {
            let mut tt = self.next()?;
            if tt.kind == TokKind::Eof {
                return Ok(tt);
            }
            // Exit this loop if the next token is something like "CONSTANT"
            // that starts a new section of the configuration file.
            if is_keyword(&tt.image) {
                return Ok(tt);
            }
            buf.push('\n');
            buf.push_str(&tt.image);
            buf.push(' ');
            // Token tt should be the first token in an expression of the form
            // id <- ...  or id = ... .  id may be something like frob!bar!glitch
            // (Bug44).
            let mut lhs = tt.image.clone();
            tt = self.next_buf(buf)?;
            while tt.image == "!" {
                tt = self.next_buf(buf)?;
                lhs.push('!');
                lhs.push_str(&tt.image);
                tt = self.next_buf(buf)?;
            }
            if tt.image == "<-" {
                tt = self.next_buf(buf)?;
                if tt.image == "[" {
                    // This is a module override:
                    tt = self.next_buf(buf)?;
                    if tt.kind == TokKind::Eof {
                        return Err(cfg_err(ec::CFG_EXPECT_ID, &[&self.line(), "<-["]));
                    }
                    let mod_name = tt.image.clone();
                    tt = self.next_buf(buf)?;
                    if tt.image != "]" {
                        return Err(cfg_err(ec::CFG_EXPECTED_SYMBOL, &[&self.line(), "]"]));
                    }
                    tt = self.next_buf(buf)?;
                    if tt.kind == TokKind::Eof {
                        return Err(cfg_err(ec::CFG_EXPECT_ID, &[&self.line(), "<-[mod]"]));
                    }
                    let defs = entry(&mut cfg.mod_overrides, &mod_name);
                    put(defs, &lhs, tt.image.clone());
                } else {
                    // This is a main module override:
                    if tt.kind == TokKind::Eof {
                        return Err(cfg_err(ec::CFG_EXPECT_ID, &[&self.line(), "<-"]));
                    }
                    put(&mut cfg.overrides, &lhs, tt.image.clone());
                    put(&mut cfg.overrides_reverse_map, &tt.image, lhs.clone());
                }
            } else {
                let mut args = Vec::new();
                if tt.image == "(" {
                    loop {
                        tt = self.next_buf(buf)?;
                        args.push(self.parse_value(tt, buf)?);
                        tt = self.next_buf(buf)?;
                        if tt.image != "," {
                            break;
                        }
                    }
                    if tt.image != ")" {
                        return Err(cfg_err(ec::CFG_GENERAL, &[loc]));
                    }
                    tt = self.next_buf(buf)?;
                }
                if tt.image != "=" {
                    return Err(cfg_err(ec::CFG_EXPECTED_SYMBOL, &[&self.line(), "= or <-"]));
                }
                tt = self.next_buf(buf)?;
                if tt.image == "[" {
                    // This is a module specific override:
                    tt = self.next_buf(buf)?;
                    if tt.kind == TokKind::Eof {
                        return Err(cfg_err(ec::CFG_EXPECT_ID, &[&self.line(), "=["]));
                    }
                    let mod_name = tt.image.clone();
                    tt = self.next_buf(buf)?;
                    if tt.image != "]" {
                        return Err(cfg_err(ec::CFG_EXPECTED_SYMBOL, &[&self.line(), "]"]));
                    }
                    tt = self.next_buf(buf)?;
                    let value = self.parse_value(tt, buf)?;
                    entry(&mut cfg.mod_constants, &mod_name).push(ConstantAssignment {
                        name: lhs,
                        args,
                        value,
                    });
                } else {
                    // This is a main module override:
                    let value = self.parse_value(tt, buf)?;
                    cfg.constants.push(ConstantAssignment {
                        name: lhs,
                        args,
                        value,
                    });
                }
            }
        }
    }

    /// Parses a value (number, string, boolean and set).
    fn parse_value(&mut self, tt: Token, buf: &mut String) -> Result<CfgValue, ConfigError> {
        match tt.kind {
            TokKind::Number => {
                return java_parse_int(&tt.image)
                    .map(CfgValue::Int)
                    .ok_or_else(|| ConfigError::number_format(&tt.image));
            }
            TokKind::Str => {
                let contents = &tt.image[1..tt.image.len() - 1];
                if contents.contains('\\') {
                    return Err(cfg_err(
                        ec::CFG_LEXICAL_ERROR,
                        &[&format!(
                            "escape sequences are not supported in strings at line {}",
                            tt.begin_line
                        )],
                    ));
                }
                self.interned.push(contents.to_string());
                return Ok(CfgValue::Str(contents.to_string()));
            }
            _ => {}
        }
        if tt.image == "TRUE" {
            Ok(CfgValue::Bool(true))
        } else if tt.image == "FALSE" {
            Ok(CfgValue::Bool(false))
        } else if tt.image == "{" {
            let mut elems = Vec::new();
            let mut tt = self.next_buf(buf)?;
            // ModelConfig.parseValue: elems = new ValueVec()
            let lim = crate::value::vv_limit(crate::value::VV_DEFAULT);
            if tt.image != "}" {
                loop {
                    let v = self.parse_value(tt, buf)?;
                    if elems.len() >= lim {
                        let e = crate::value::too_many_elements();
                        return Err(ConfigError {
                            kind: ConfigErrorKind::WrongInvocation,
                            code: ec::GENERAL,
                            params: vec![mp::ec_general_msg("", e.exception_class(), Some(&e.msg))],
                        });
                    }
                    elems.push(v);
                    tt = self.next_buf(buf)?;
                    if tt.image != "," {
                        break;
                    }
                    tt = self.next_buf(buf)?;
                }
            }
            if tt.image != "}" {
                return Err(cfg_err(ec::CFG_EXPECTED_SYMBOL, &[&self.line(), "}"]));
            }
            Ok(CfgValue::Set(elems))
        } else if tt.kind != TokKind::Eof {
            if self.model_value_set.insert(tt.image.clone()) {
                // new ModelValue(str): ModelValue.index is a short.
                if self.model_values.len() > i16::MAX as usize {
                    return Err(cfg_err(
                        ec::TLC_FEATURE_UNSUPPORTED,
                        &[&crate::value::too_many_model_values(&tt.image)],
                    ));
                }
                self.model_values.push(tt.image.clone());
            }
            self.interned.push(tt.image.clone());
            Ok(CfgValue::ModelValue(tt.image))
        } else {
            Err(cfg_err(ec::CFG_EXPECTED_SYMBOL, &[&self.line(), "a value"]))
        }
    }
}

/// `Integer.parseInt(s)` (decimal, 32 bit).
fn java_parse_int(s: &str) -> Option<i32> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse::<i32>().ok()
}

fn entry<'a, T>(v: &'a mut Vec<(String, Vec<T>)>, key: &str) -> &'a mut Vec<T> {
    let idx = match v.iter().position(|(k, _)| k == key) {
        Some(i) => i,
        None => {
            v.push((key.to_string(), Vec::new()));
            v.len() - 1
        }
    };
    &mut v[idx].1
}

/// `Hashtable.put` on an insertion-ordered vector.
fn put(v: &mut Vec<(String, String)>, key: &str, value: String) {
    if let Some(e) = v.iter_mut().find(|(k, _)| k == key) {
        e.1 = value;
    } else {
        v.push((key.to_string(), value));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(src: &str) -> ModelConfig {
        parse(src, "test.cfg").unwrap_or_else(|e| panic!("{}", e.message()))
    }

    fn err(src: &str) -> ConfigError {
        parse(src, "test.cfg").expect_err("expected an error")
    }

    fn assert_lexical_error(src: &str, line: Option<u32>) {
        let e = err(src);
        assert_eq!(e.code, ec::CFG_LEXICAL_ERROR, "{}", e.message());
        if let Some(l) = line {
            let m = e.message();
            assert!(
                m.contains(&format!("at line {}", l)),
                "expected line {} in: {}",
                l,
                m
            );
        }
    }

    // --- Port of Github1455ModelConfigTest -------------------------------

    #[test]
    fn control_without_lexical_error() {
        let c = p("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Never\n");
        assert_eq!(c.get_init(), "Init");
        assert_eq!(c.get_next(), "Next");
        assert_eq!(c.get_invariants(), &["Never".to_string()]);
        assert!(!c.get_check_deadlock());
    }

    #[test]
    fn control_terminated_string_constant() {
        let c = p("INIT Init\nNEXT Next\nCONSTANT N = \"abc\"\nINVARIANT Never\n");
        assert_eq!(c.get_constants().len(), 1);
        assert_eq!(c.get_invariants().len(), 1);
    }

    #[test]
    fn control_line_comment_without_trailing_newline() {
        let c = p("INIT Init\nNEXT Next\nINVARIANT Never\n\\* INVARIANT Other");
        assert_eq!(c.get_invariants().len(), 1);
    }

    #[test]
    fn unterminated_string_before_invariant() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n\"unterminated\nINVARIANT Never\n",
            Some(4),
        );
    }

    #[test]
    fn unterminated_string_at_end_of_file() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\nINVARIANT Never\n\"unterminated\n",
            None,
        );
    }

    #[test]
    fn unterminated_string_inside_invariant_list() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\nINVARIANT Inv \"unterminated\nPROPERTY Prop\n",
            Some(3),
        );
    }

    #[test]
    fn unterminated_string_before_init() {
        assert_lexical_error("\"unterminated\nINIT Init\nNEXT Next\n", Some(1));
    }

    #[test]
    fn illegal_character_before_invariant() {
        assert_lexical_error("INIT Init\nNEXT Next\n`\nINVARIANT Never\n", Some(3));
    }

    #[test]
    fn unterminated_block_comment_before_invariant() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\n(* unterminated\nINVARIANT Never\n",
            None,
        );
    }

    #[test]
    fn unterminated_string_constant_value() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\nCONSTANT N = \"abc\nINVARIANT Never\n",
            Some(3),
        );
    }

    #[test]
    fn unterminated_string_in_constant_set() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\nCONSTANT N = {1, \"a\nINVARIANT Never\n",
            Some(3),
        );
    }

    #[test]
    fn illegal_character_after_constant() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\nCONSTANT N = 1\n`\nINVARIANT Never\n",
            Some(4),
        );
    }

    fn constant_value(literal: &str) -> CfgValue {
        let c = p(&format!(
            "INIT Init\nNEXT Next\nCONSTANT C = {}\nINVARIANT Never\n",
            literal
        ));
        assert_eq!(c.get_constants().len(), 1);
        c.get_constants()[0].value.clone()
    }

    #[test]
    fn plain_string_constant_value() {
        assert_eq!(constant_value("\"abc\""), CfgValue::Str("abc".into()));
    }

    #[test]
    fn escape_sequences_rejected() {
        for esc in ["\\\"", "\\\\", "\\t", "\\n", "\\r", "\\f", "\\q"] {
            assert_lexical_error(
                &format!(
                    "INIT Init\nNEXT Next\nCONSTANT C = \"a{}b\"\nINVARIANT Never\n",
                    esc
                ),
                Some(3),
            );
        }
    }

    #[test]
    fn escape_sequence_in_nested_set_rejected() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\nCONSTANT C = {\"ok\", {\"a\\nb\"}}\nINVARIANT Never\n",
            Some(3),
        );
    }

    #[test]
    fn escape_sequence_in_module_constant_rejected() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\nCONSTANT C = [M] \"a\\nb\"\nINVARIANT Never\n",
            Some(3),
        );
    }

    #[test]
    fn escape_sequence_in_parameterized_constant_rejected() {
        assert_lexical_error(
            "INIT Init\nNEXT Next\nCONSTANT C(\"a\\nb\") = 1\nINVARIANT Never\n",
            Some(3),
        );
    }

    // --- Exact error texts ---------------------------------------------------

    #[test]
    fn lexical_error_messages() {
        let e =
            err("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n\"unterminated\nINVARIANT Never\n");
        assert_eq!(
            e.message(),
            "TLC found an error in the configuration file:\nLexical error at line 4, column 14.  Encountered: \"\\n\" (10), after : \"\\\"unterminated\""
        );
        let e = err("INIT Init\nNEXT Next\n`\nINVARIANT Never\n");
        assert_eq!(
            e.params[0],
            "Lexical error at line 3, column 1.  Encountered: \"`\" (96), after : \"\""
        );
        let e = err("INIT Init\n(* unterminated\n");
        assert_eq!(
            e.params[0],
            "Lexical error at line 4, column 0.  Encountered: <EOF> after : \"\""
        );
        let e = err("CONSTANT C = \"a\\qb\"\n");
        assert_eq!(
            e.params[0],
            "Lexical error at line 1, column 17.  Encountered: \"q\" (113), after : \"\\\"a\\\\\""
        );
        let e = err("INVARIANT ?x\n");
        assert_eq!(
            e.params[0],
            "Lexical error at line 1, column 12.  Encountered: \"x\" (120), after : \"?\""
        );
        let e = err("CONSTANT C = \"abc");
        assert_eq!(
            e.params[0],
            "Lexical error at line 2, column 0.  Encountered: <EOF> after : \"\\\"abc\\n\""
        );
        let e = err("CONSTANT C = \"a\\nb\"\n");
        assert_eq!(
            e.params[0],
            "escape sequences are not supported in strings at line 1"
        );
    }

    #[test]
    fn syntax_error_messages() {
        let e = err("INIT\n");
        assert_eq!(e.code, ec::CFG_MISSING_ID);
        assert_eq!(
            e.message(),
            "TLC found an error in the configuration file at line 1\nThe keyword INIT was not followed by an identifier."
        );
        let e = err("INIT A\nINIT B\n");
        assert_eq!(e.code, ec::CFG_TWICE_KEYWORD);
        assert_eq!(e.params, vec!["2".to_string(), "INIT".to_string()]);
        let e = err("INIT A B\n");
        assert_eq!(e.code, ec::CFG_EXPECTED_SYMBOL);
        assert_eq!(e.params, vec!["1".to_string(), "a keyword".to_string()]);
        assert_eq!(
            mp::get_message(mp::ERROR, e.code, &e.params),
            "Error: TLC found an error in the configuration file at line 1\nIt was expecting a keyword, but did not find it."
        );
        let e = err("CONSTANT\n  N 3\n");
        assert_eq!(e.params, vec!["2".to_string(), "= or <-".to_string()]);
        let e = err("CONSTANT N =\n");
        assert_eq!(e.params, vec!["2".to_string(), "a value".to_string()]);
        let e = err("CONSTANT N = {1, 2\nINIT Init");
        assert_eq!(e.params, vec!["2".to_string(), "}".to_string()]);
        let e = err("CONSTANT F(1 = 2\n");
        assert_eq!(e.code, ec::CFG_GENERAL);
        let e = err("CHECK_DEADLOCK maybe\n");
        assert_eq!(e.params, vec!["1".to_string(), "TRUE or FALSE".to_string()]);
        let e = err("CHECK_DEADLOCK TRUE\nCHECK_DEADLOCK TRUE\n");
        assert_eq!(e.code, ec::CFG_TWICE_KEYWORD);
        let e = err("CONSTANT N <- [M\n");
        assert_eq!(e.params, vec!["2".to_string(), "]".to_string()]);
        let e = err("CONSTANT N <-\n");
        assert_eq!(e.params, vec!["2".to_string(), "<-".to_string()]);
        let e = err("CONSTANT N = 99999999999\n");
        assert_eq!(e.kind, ConfigErrorKind::NumberFormat);
        assert_eq!(e.message(), "For input string: \"99999999999\"");
        let e = err("CONSTANT N = \\o17\n");
        assert_eq!(e.kind, ConfigErrorKind::NumberFormat);
    }

    #[test]
    fn error_is_recorded() {
        let r = mp::Recorder::new_arc();
        mp::set_thread_recorder(r.clone());
        let _ = err("INIT\n");
        mp::unsubscribe_thread_recorder(&r);
        assert!(r.recorded_with_string_values(ec::CFG_MISSING_ID, &["1", "INIT"]));
    }

    // --- Grammar coverage -----------------------------------------------------

    #[test]
    fn full_grammar() {
        let c = p(r#"
(* a (* nested *) comment *)
SPECIFICATION Spec   \* trailing comment
CONSTANTS
  N = 3
  S = "str"
  B = TRUE
  E = {}
  Proc = {p1, p2, {1, "x"}}
  F(1, a) = FALSE
  Next <- ReDefNext
  Nat <- [Naturals]MyNat
  K = [Mod] 7
  inst!Foo!bar = 1
CONSTANT M = m
INVARIANTS Inv1 Inv2
INVARIANT Inv3
PROPERTY P1
PROPERTIES P2 P3
CONSTRAINT C1
CONSTRAINTS C2
ACTION_CONSTRAINT A1
ACTION_CONSTRAINTS A2
SYMMETRY Sym
VIEW View
ALIAS Alias
POSTCONDITION Post1
POSTCONDITIONS Post2
_PERIODIC Per
_RL_REWARD Rew
_POSSIBLE Pos1 Pos2
CHECK_DEADLOCK TRUE
"#);
        assert_eq!(c.get_spec(), "Spec");
        assert!(c.config_defines_specification());
        use CfgValue::*;
        let mv = |s: &str| ModelValue(s.to_string());
        assert_eq!(
            c.constants,
            vec![
                ConstantAssignment {
                    name: "N".into(),
                    args: vec![],
                    value: Int(3)
                },
                ConstantAssignment {
                    name: "S".into(),
                    args: vec![],
                    value: Str("str".into())
                },
                ConstantAssignment {
                    name: "B".into(),
                    args: vec![],
                    value: Bool(true)
                },
                ConstantAssignment {
                    name: "E".into(),
                    args: vec![],
                    value: Set(vec![])
                },
                ConstantAssignment {
                    name: "Proc".into(),
                    args: vec![],
                    value: Set(vec![mv("p1"), mv("p2"), Set(vec![Int(1), Str("x".into())])])
                },
                ConstantAssignment {
                    name: "F".into(),
                    args: vec![Int(1), mv("a")],
                    value: Bool(false)
                },
                ConstantAssignment {
                    name: "inst!Foo!bar".into(),
                    args: vec![],
                    value: Int(1)
                },
                ConstantAssignment {
                    name: "M".into(),
                    args: vec![],
                    value: mv("m")
                },
            ]
        );
        assert_eq!(c.get_override("Next"), Some("ReDefNext"));
        assert_eq!(
            c.get_overriden_spec_name_for_config_name("ReDefNext"),
            Some("Next")
        );
        assert_eq!(
            c.mod_overrides,
            vec![(
                "Naturals".to_string(),
                vec![("Nat".to_string(), "MyNat".to_string())]
            )]
        );
        assert_eq!(
            c.mod_constants,
            vec![(
                "Mod".to_string(),
                vec![ConstantAssignment {
                    name: "K".into(),
                    args: vec![],
                    value: Int(7)
                }]
            )]
        );
        assert_eq!(c.invariants, vec!["Inv1", "Inv2", "Inv3"]);
        assert_eq!(c.properties, vec!["P1", "P2", "P3"]);
        assert_eq!(c.constraints, vec!["C1", "C2"]);
        assert_eq!(c.action_constraints, vec!["A1", "A2"]);
        assert_eq!(c.get_symmetry(), "Sym");
        assert_eq!(c.get_view(), "View");
        assert_eq!(c.get_alias(), "Alias");
        assert_eq!(c.post_conditions, vec!["Post1", "Post2"]);
        assert_eq!(c.get_periodic(), "Per");
        assert_eq!(c.get_rl_reward(), "Rew");
        assert_eq!(c.possible, vec!["Pos1", "Pos2"]);
        assert_eq!(c.check_deadlock, Some(true));
        assert_eq!(c.raw_constants.len(), 2);
        assert_eq!(c.raw_constants[1], "CONSTANT\nM = m ");
        let l = c.get_constants_as_list();
        assert_eq!(l[0], vec!["N", "3"]);
        assert_eq!(l[6], vec!["Next <- ReDefNext"]);
        assert_eq!(l[7], vec!["Nat <- [ Naturals ] MyNat"]);
        assert_eq!(l[8], vec!["K", "[ Mod ] 7"]);
    }

    #[test]
    fn defaults() {
        let c = p("");
        assert_eq!(c.get_init(), "");
        assert!(c.get_check_deadlock());
        assert!(!c.config_defines_specification());
        assert!(c.raw_constants.is_empty());
    }

    #[test]
    fn keyword_as_value_and_quirks() {
        // A keyword right after INIT is taken as its identifier (Java quirk).
        let c = p("INIT NEXT");
        assert_eq!(c.get_init(), "NEXT");
        // Negative numbers are not supported: "-" becomes a model value and
        // "1" starts the next assignment.
        let e = err("CONSTANT N = -1\n");
        assert_eq!(e.params, vec!["2".to_string(), "= or <-".to_string()]);
        // CRLF line endings and tabs
        let c = p("INIT\tInit\r\nNEXT Next\r\n");
        assert_eq!(c.get_next(), "Next");
        // WF_ is lexed as its own token
        let c = p("INVARIANT WF_x");
        assert_eq!(c.invariants, vec!["WF_", "x"]);
        // empty CONSTANT section followed by EOF
        let c = p("CONSTANT");
        assert_eq!(c.raw_constants, vec!["CONSTANT"]);
    }

    #[test]
    fn monolith() {
        let src = "---- MODULE Alias ----\nVARIABLE x\n====\n---- CONFIG Alias ----\nSPECIFICATION FairSpec\nINVARIANT Inv\n======================\n";
        let c = parse(src, "Alias.tla").unwrap();
        assert_eq!(c.get_spec(), "FairSpec");
        assert_eq!(c.invariants, vec!["Inv"]);
        assert_eq!(monolith_config(src, "Other"), "");
    }

    // --- Real configuration files from the Java test suite -------------------

    const TEST_MODEL: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/test-model");

    fn read(rel: &str) -> Option<String> {
        std::fs::read_to_string(format!("{}/{}", TEST_MODEL, rel)).ok()
    }

    #[test]
    fn real_cfg_files() {
        if let Some(s) = read("examples/SpecifyingSystems/Liveness/MCLiveWriteThroughCache.cfg") {
            let c = parse(&s, "MCLiveWriteThroughCache.cfg").unwrap();
            assert_eq!(c.get_spec(), "LSpec");
            assert_eq!(
                c.properties,
                vec![
                    "LM_Inner_LISpec",
                    "LM_Inner_Liveness",
                    "LM_Inner_LivenessProperty",
                    "PermanentlyBusy"
                ]
            );
            assert_eq!(c.get_override("Send"), Some("MCSend"));
            assert_eq!(c.get_override("InitMemInt"), Some("MCInitMemInt"));
            assert_eq!(c.constants.len(), 10);
            assert_eq!(c.constants[9].value, CfgValue::Int(1));
            assert_eq!(c.post_conditions, vec!["PostCondition"]);
        }
        if let Some(s) = read("ConstantOperatorConfiguration.cfg") {
            let c = parse(&s, "ConstantOperatorConfiguration.cfg").unwrap();
            assert_eq!(c.constants.len(), 3);
            assert_eq!(c.constants[1].args, vec![CfgValue::Int(1)]);
            assert_eq!(c.constants[1].value, CfgValue::Int(2));
        }
        if let Some(s) = read("coverage/Github314.cfg") {
            let c = parse(&s, "Github314.cfg").unwrap();
            assert_eq!(c.mod_overrides[0].0, "Naturals");
            assert_eq!(c.get_spec(), "Spec");
        }
        if let Some(s) = read("Github1455.cfg") {
            assert_eq!(
                parse(&s, "Github1455.cfg").unwrap_err().code,
                ec::CFG_LEXICAL_ERROR
            );
        }
        if let Some(s) = read("Alias.tla") {
            let c = parse(&s, "Alias.tla").unwrap();
            assert_eq!(c.get_spec(), "FairSpec");
            assert_eq!(c.get_alias(), "Alias");
            assert_eq!(c.post_conditions, vec!["PostCondition"]);
        }
    }

    /// Every .cfg under test-model either parses or fails with a CFG_* code;
    /// none may panic.
    #[test]
    fn all_test_model_cfgs_do_not_panic() {
        fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            if let Ok(rd) = std::fs::read_dir(dir) {
                for e in rd.flatten() {
                    let path = e.path();
                    if path.is_dir() {
                        walk(&path, out);
                    } else if path.extension().is_some_and(|x| x == "cfg") {
                        out.push(path);
                    }
                }
            }
        }
        let mut files = Vec::new();
        walk(std::path::Path::new(TEST_MODEL), &mut files);
        let mut ok = 0;
        for f in &files {
            let path = f.to_string_lossy().to_string();
            match parse_file(&path) {
                Ok(_) => ok += 1,
                Err(e) => eprintln!("{}: {}", path, e.message()),
            }
        }
        if !files.is_empty() {
            assert!(
                ok * 10 >= files.len() * 9,
                "{} of {} parsed",
                ok,
                files.len()
            );
        }
    }
}

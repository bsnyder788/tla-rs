//! Port of `pcal.PcalBuiltInSymbols` (only the parts the tokenizer uses: the
//! set of built-in symbols with their `tla2tex.Symbol` type, the prefix table
//! and the legal string characters).

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

pub const INFIX: i32 = 1;
pub const PREFIX: i32 = 2;
pub const POSTFIX: i32 = 3;
pub const LEFT_PAREN: i32 = 4;
pub const RIGHT_PAREN: i32 = 5;
pub const SUBSCRIPTED: i32 = 6;
pub const KEYWORD: i32 = 7;
pub const PUNCTUATION: i32 = 8;
pub const MISC: i32 = 9;

const TABLE: &[(&str, i32)] = &[
    ("_", KEYWORD),
    ("ASSUME", KEYWORD),
    ("ASSUMPTION", KEYWORD),
    ("AXIOM", KEYWORD),
    ("BOOLEAN", KEYWORD),
    ("CASE", KEYWORD),
    ("CONSTANT", KEYWORD),
    ("CONSTANTS", KEYWORD),
    ("EXCEPT", KEYWORD),
    ("EXTENDS", KEYWORD),
    ("FALSE", KEYWORD),
    ("IF", KEYWORD),
    ("INSTANCE", KEYWORD),
    ("LOCAL", KEYWORD),
    ("MODULE", KEYWORD),
    ("OTHER", KEYWORD),
    ("STRING", KEYWORD),
    ("THEOREM", KEYWORD),
    ("TRUE", KEYWORD),
    ("VARIABLE", KEYWORD),
    ("VARIABLES", KEYWORD),
    ("WITH", KEYWORD),
    ("WF_", SUBSCRIPTED),
    ("SF_", SUBSCRIPTED),
    (">>_", RIGHT_PAREN),
    ("⟩_", RIGHT_PAREN),
    ("]_", RIGHT_PAREN),
    ("(", LEFT_PAREN),
    ("[", LEFT_PAREN),
    ("{", LEFT_PAREN),
    ("<<", LEFT_PAREN),
    ("⟨", LEFT_PAREN),
    (")", RIGHT_PAREN),
    ("}", RIGHT_PAREN),
    ("]", RIGHT_PAREN),
    (">>", RIGHT_PAREN),
    ("⟩", RIGHT_PAREN),
    ("\\A", PREFIX),
    ("∀", PREFIX),
    ("\\forall", PREFIX),
    ("\\E", PREFIX),
    ("∃", PREFIX),
    ("\\exists", PREFIX),
    ("\\AA", PREFIX),
    ("\\EE", PREFIX),
    ("~", PREFIX),
    ("¬", PREFIX),
    ("\\lnot", PREFIX),
    ("\\neg", PREFIX),
    ("<>", PREFIX),
    ("◇", PREFIX),
    ("CHOOSE", PREFIX),
    ("ENABLED", PREFIX),
    ("UNCHANGED", PREFIX),
    ("SUBSET", PREFIX),
    ("UNION", PREFIX),
    ("DOMAIN", PREFIX),
    ("'", POSTFIX),
    ("^+", POSTFIX),
    ("⁺", POSTFIX),
    ("^*", POSTFIX),
    ("^#", POSTFIX),
    ("=>", INFIX),
    ("⇒", INFIX),
    ("\\cdot", INFIX),
    ("⋅", INFIX),
    ("<=>", INFIX),
    ("⇔", INFIX),
    ("\\equiv", INFIX),
    ("≡", INFIX),
    ("~>", INFIX),
    ("↝", INFIX),
    ("-+->", INFIX),
    ("⇸", INFIX),
    ("\\subseteq", INFIX),
    ("⊆", INFIX),
    ("\\subset", INFIX),
    ("⊂", INFIX),
    ("\\supset", INFIX),
    ("⊃", INFIX),
    ("\\supseteq", INFIX),
    ("⊇", INFIX),
    ("\\ll", INFIX),
    ("≪", INFIX),
    ("\\gg", INFIX),
    ("≫", INFIX),
    ("\\", INFIX),
    ("\\cap", INFIX),
    ("\\intersect", INFIX),
    ("∩", INFIX),
    ("\\cup", INFIX),
    ("\\union", INFIX),
    ("∪", INFIX),
    ("/\\", INFIX),
    ("∧", INFIX),
    ("\\/", INFIX),
    ("∨", INFIX),
    ("\\land", INFIX),
    ("\\lor", INFIX),
    ("\\X", INFIX),
    ("×", INFIX),
    ("-", INFIX),
    ("+", INFIX),
    ("*", INFIX),
    ("/", INFIX),
    ("^", INFIX),
    ("|", INFIX),
    ("||", INFIX),
    ("‖", INFIX),
    ("&", INFIX),
    ("&&", INFIX),
    ("++", INFIX),
    ("--", INFIX),
    ("**", INFIX),
    ("//", INFIX),
    ("^^", INFIX),
    ("|-", INFIX),
    ("⊢", INFIX),
    ("|=", INFIX),
    ("⊨", INFIX),
    ("-|", INFIX),
    ("⊣", INFIX),
    ("=|", INFIX),
    ("⫤", INFIX),
    ("<:", INFIX),
    (":>", INFIX),
    (":=", INFIX),
    ("≔", INFIX),
    ("::=", INFIX),
    ("⩴", INFIX),
    ("(+)", INFIX),
    ("⊕", INFIX),
    ("(-)", INFIX),
    ("⊖", INFIX),
    ("\\oplus", INFIX),
    ("\\ominus", INFIX),
    ("(.)", INFIX),
    ("⊙", INFIX),
    ("\\odot", INFIX),
    ("(/)", INFIX),
    ("⊘", INFIX),
    ("\\oslash", INFIX),
    ("(\\X)", INFIX),
    ("⊗", INFIX),
    ("\\otimes", INFIX),
    ("\\uplus", INFIX),
    ("⊎", INFIX),
    ("\\sqcap", INFIX),
    ("⊓", INFIX),
    ("\\sqcup", INFIX),
    ("⊔", INFIX),
    ("\\div", INFIX),
    ("÷", INFIX),
    ("\\star", INFIX),
    ("⋆", INFIX),
    ("\\o", INFIX),
    ("∘", INFIX),
    ("\\circ", INFIX),
    ("\\bigcirc", INFIX),
    ("◯", INFIX),
    ("\\bullet", INFIX),
    ("●", INFIX),
    ("\\in", INFIX),
    ("∈", INFIX),
    ("\\notin", INFIX),
    ("∉", INFIX),
    ("=", INFIX),
    ("#", INFIX),
    ("/=", INFIX),
    ("≠", INFIX),
    ("<", INFIX),
    (">", INFIX),
    ("=<", INFIX),
    ("<=", INFIX),
    ("≤", INFIX),
    (">=", INFIX),
    ("≥", INFIX),
    ("\\prec", INFIX),
    ("≺", INFIX),
    ("\\succ", INFIX),
    ("≻", INFIX),
    ("\\preceq", INFIX),
    ("⪯", INFIX),
    ("\\succeq", INFIX),
    ("⪰", INFIX),
    ("\\sim", INFIX),
    ("∼", INFIX),
    ("\\simeq", INFIX),
    ("≃", INFIX),
    ("\\approx", INFIX),
    ("≈", INFIX),
    ("\\doteq", INFIX),
    ("≐", INFIX),
    ("\\asymp", INFIX),
    ("≍", INFIX),
    ("\\sqsubset", INFIX),
    ("⊏", INFIX),
    ("\\sqsupset", INFIX),
    ("⊐", INFIX),
    ("\\sqsubseteq", INFIX),
    ("⊑", INFIX),
    ("\\sqsupseteq", INFIX),
    ("⊒", INFIX),
    ("\\propto", INFIX),
    ("∝", INFIX),
    (":", PUNCTUATION),
    ("->", INFIX),
    ("→", INFIX),
    ("|->", INFIX),
    ("↦", INFIX),
    ("<-", INFIX),
    ("←", INFIX),
    ("==", INFIX),
    ("≜", INFIX),
    ("ELSE", PREFIX),
    ("THEN", PREFIX),
    ("LET", PREFIX),
    ("IN", PREFIX),
    ("[]", PREFIX),
    ("□", PREFIX),
    ("..", INFIX),
    ("‥", INFIX),
    ("...", INFIX),
    ("…", INFIX),
    ("$", INFIX),
    ("$$", INFIX),
    ("?", INFIX),
    ("??", INFIX),
    ("⁇", INFIX),
    ("%", INFIX),
    ("%%", INFIX),
    ("##", INFIX),
    ("@@", INFIX),
    ("!!", INFIX),
    ("‼", INFIX),
    ("\\times", INFIX),
    ("\\leq", INFIX),
    ("\\geq", INFIX),
    ("\\mod", INFIX),
    ("\\wr", INFIX),
    ("≀", INFIX),
    ("≅", INFIX),
    ("!", INFIX),
    (",", PUNCTUATION),
    (".", PUNCTUATION),
    ("-.", MISC),
    ("@", MISC),
    (";", PUNCTUATION),
];

struct Tables {
    builtin: HashMap<&'static str, i32>,
    prefix: HashSet<String>,
}

fn is_letter(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let mut builtin = HashMap::new();
        for (s, t) in TABLE {
            builtin.insert(*s, *t);
        }
        let mut prefix = HashSet::new();
        for s in builtin.keys() {
            let cs: Vec<char> = s.chars().collect();
            if is_letter(cs[0]) || (cs.len() > 1 && cs[0] == '\\' && is_letter(cs[1])) {
                continue;
            }
            let mut n = cs.len();
            while n > 0 {
                prefix.insert(cs[..n].iter().collect::<String>());
                n -= 1;
            }
        }
        Tables { builtin, prefix }
    })
}

/// `PcalBuiltInSymbols.GetBuiltInSymbol(str).symbolType`
pub fn symbol_type(s: &str) -> Option<i32> {
    tables().builtin.get(s).copied()
}

pub fn is_builtin_symbol(s: &str) -> bool {
    tables().builtin.contains_key(s)
}

pub fn is_builtin_prefix(s: &str) -> bool {
    tables().prefix.contains(s)
}

/// `PcalBuiltInSymbols.IsStringChar`
pub fn is_string_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || " ~!@#$%^&*()_-+={}[]|:;<,>.?/`'".contains(c)
}

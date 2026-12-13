//! Port of `tla2tex.Symbol` and `tla2tex.BuiltInSymbols`.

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
pub const NOT_A_SYMBOL: i32 = 10;

#[derive(Debug, Clone)]
pub struct Symbol {
    pub tla_string: String,
    pub tex_string: String,
    pub symbol_type: i32,
    pub alignment_type: i32,
    pub pcal: bool,
}

/// The dummy strings standing for the PlusCal delimiters `(` `)` `{` `}`.
pub const PCAL_LEFT_PAREN: &str = "\u{0}";
pub const PCAL_RIGHT_PAREN: &str = "\u{1}";
pub const PCAL_LEFT_BRACE: &str = "\u{2}";
pub const PCAL_RIGHT_BRACE: &str = "\u{3}";

/// (tla, tex, symbolType, alignmentType, pcal-only), in Java's `add` order.
const SYMBOLS: &[(&str, &str, i32, i32, bool)] = &[
    ("_", "\\_", KEYWORD, 0, false),
    ("ASSUMPTION", "{\\ASSUMPTION}", KEYWORD, 0, false),
    ("AXIOM", "{\\AXIOM}", KEYWORD, 0, false),
    ("BOOLEAN", "{\\BOOLEAN}", KEYWORD, 0, false),
    ("CASE", "{\\CASE}", INFIX, 60, false),
    ("CONSTANT", "{\\CONSTANT}", KEYWORD, 0, false),
    ("CONSTANTS", "{\\CONSTANTS}", KEYWORD, 0, false),
    ("EXCEPT", "{\\EXCEPT}", KEYWORD, 0, false),
    ("EXTENDS", "{\\EXTENDS}", KEYWORD, 0, false),
    ("FALSE", "{\\FALSE}", KEYWORD, 0, false),
    ("IF", "{\\IF}", KEYWORD, 0, false),
    ("INSTANCE", "{\\INSTANCE}", KEYWORD, 0, false),
    ("LOCAL", "{\\LOCAL}", KEYWORD, 0, false),
    ("MODULE", "{\\MODULE}", KEYWORD, 0, false),
    ("OTHER", "{\\OTHER}", KEYWORD, 0, false),
    ("STRING", "{\\STRING}", KEYWORD, 0, false),
    ("THEOREM", "{\\THEOREM}", KEYWORD, 0, false),
    ("TRUE", "{\\TRUE}", KEYWORD, 0, false),
    ("VARIABLE", "{\\VARIABLE}", KEYWORD, 0, false),
    ("VARIABLES", "{\\VARIABLES}", KEYWORD, 0, false),
    ("WITH", "{\\WITH}", KEYWORD, 0, false),
    ("BY", "{\\BY}", KEYWORD, 0, false),
    ("OBVIOUS", "{\\OBVIOUS}", KEYWORD, 0, false),
    ("HAVE", "{\\HAVE}", KEYWORD, 0, false),
    ("QED", "{\\QED}", KEYWORD, 0, false),
    ("TAKE", "{\\TAKE}", KEYWORD, 0, false),
    ("DEF", "{\\DEF}", KEYWORD, 0, false),
    ("HIDE", "{\\HIDE}", KEYWORD, 0, false),
    ("RECURSIVE", "{\\RECURSIVE}", KEYWORD, 0, false),
    ("USE", "{\\USE}", KEYWORD, 0, false),
    ("DEFINE", "{\\DEFINE}", KEYWORD, 0, false),
    ("PROOF", "{\\PROOF}", KEYWORD, 0, false),
    ("WITNESS", "{\\WITNESS}", KEYWORD, 0, false),
    ("PICK", "{\\PICK}", KEYWORD, 0, false),
    ("DEFS", "{\\DEFS}", KEYWORD, 0, false),
    ("SUFFICES", "{\\SUFFICES}", KEYWORD, 0, false),
    ("NEW", "{\\NEW}", KEYWORD, 0, false),
    ("LAMBDA", "{\\LAMBDA}", KEYWORD, 0, false),
    ("STATE", "{\\STATE}", KEYWORD, 0, false),
    ("ACTION", "{\\ACTION}", KEYWORD, 0, false),
    ("TEMPORAL", "{\\TEMPORAL}", KEYWORD, 0, false),
    ("ONLY", "{\\ONLY}", KEYWORD, 0, false),
    ("OMITTED", "{\\OMITTED}", KEYWORD, 0, false),
    ("ONLY", "{\\ONLY}", KEYWORD, 0, false),
    ("LEMMA", "{\\LEMMA}", KEYWORD, 0, false),
    ("PROPOSITION", "{\\PROPOSITION}", KEYWORD, 0, false),
    ("COROLLARY", "{\\COROLLARY}", KEYWORD, 0, false),
    ("WF_", "{\\WF}", SUBSCRIPTED, 0, false),
    ("SF_", "{\\SF}", SUBSCRIPTED, 0, false),
    (">>_", "{\\rangle}", SUBSCRIPTED, 0, false),
    ("]_", "]", SUBSCRIPTED, 0, false),
    ("(", "(", LEFT_PAREN, 0, false),
    ("[", "[", LEFT_PAREN, 0, false),
    ("{", "\\{", LEFT_PAREN, 0, false),
    ("<<", "{\\langle}", LEFT_PAREN, 0, false),
    (")", ")", RIGHT_PAREN, 0, false),
    ("}", "\\}", RIGHT_PAREN, 0, false),
    ("]", "]", RIGHT_PAREN, 0, false),
    (">>", "{\\rangle}", RIGHT_PAREN, 0, false),
    ("\\A", "\\A\\,", PREFIX, 0, false),
    ("\\forall", "\\forall\\,", PREFIX, 0, false),
    ("\\E", "\\E\\,", PREFIX, 0, false),
    ("\\exists", "\\exists\\,", PREFIX, 0, false),
    ("\\AA", "{\\AA}", PREFIX, 0, false),
    ("\\EE", "{\\EE}", PREFIX, 0, false),
    ("~", "{\\lnot}", PREFIX, 0, false),
    ("\\lnot", "{\\lnot}", PREFIX, 0, false),
    ("\\neg", "{\\neg}", PREFIX, 0, false),
    ("<>", "{\\Diamond}", PREFIX, 0, false),
    ("CHOOSE", "{\\CHOOSE}", PREFIX, 0, false),
    ("ENABLED", "{\\ENABLED}", PREFIX, 0, false),
    ("UNCHANGED", "{\\UNCHANGED}", PREFIX, 0, false),
    ("SUBSET", "{\\SUBSET}", PREFIX, 0, false),
    ("UNION", "{\\UNION}", PREFIX, 0, false),
    ("DOMAIN", "{\\DOMAIN}", PREFIX, 0, false),
    ("'", "\\.{'}", POSTFIX, 0, false),
    ("^+", "\\.{\\mbox{}^+}", POSTFIX, 0, false),
    ("^*", "\\.{\\mbox{}^*}", POSTFIX, 0, false),
    ("^#", "\\.{\\mbox{}^{\\#}}", POSTFIX, 0, false),
    ("=>", "\\.{\\implies}", INFIX, 1, false),
    ("\\cdot", "\\.{\\cdot}", INFIX, 2, false),
    ("<=>", "\\.{\\equiv}", INFIX, 3, false),
    ("\\equiv", "\\.{\\equiv}", INFIX, 4, false),
    ("~>", "\\.{\\leadsto}", INFIX, 5, false),
    ("-+->", "\\.{\\whileop}", INFIX, 6, false),
    ("\\subseteq", "\\.{\\subseteq}", INFIX, 7, false),
    ("\\subset", "\\.{\\subset}", INFIX, 7, false),
    ("\\supset", "\\.{\\supset}", INFIX, 7, false),
    ("\\supseteq", "\\.{\\supseteq}", INFIX, 7, false),
    ("\\ll", "\\.{\\ll}", INFIX, 8, false),
    ("\\gg", "\\.{\\gg}", INFIX, 8, false),
    ("\\", "\\.{\\,\\backslash\\,}", INFIX, 9, false),
    ("\\cap", "\\.{\\cap}", INFIX, 10, false),
    ("\\intersect", "\\.{\\cap}", INFIX, 11, false),
    ("\\cup", "\\.{\\cup}", INFIX, 12, false),
    ("\\union", "\\.{\\cup}", INFIX, 13, false),
    ("/\\", "\\.{\\land}", INFIX, 14, false),
    ("\\/", "\\.{\\lor}", INFIX, 15, false),
    ("\\land", "\\.{\\land}", INFIX, 16, false),
    ("\\lor", "\\.{\\lor}", INFIX, 17, false),
    ("\\X", "\\.{\\times}", INFIX, 18, false),
    ("-", "\\.{-}", INFIX, 19, false),
    ("+", "\\.{+}", INFIX, 19, false),
    ("*", "\\.{*}", INFIX, 20, false),
    ("/", "\\.{/}", INFIX, 21, false),
    ("^", "\\.{\\ct}", INFIX, 22, false),
    ("|", "\\.{\\,|\\,}", INFIX, 23, false),
    ("||", "\\.{\\p@barbar}", INFIX, 24, false),
    ("&", "\\.{\\,\\&\\,}", INFIX, 25, false),
    ("&&", "\\.{\\,\\&\\&\\,}", INFIX, 26, false),
    ("++", "\\.{\\pp}", INFIX, 27, false),
    ("--", "\\.{\\mm}", INFIX, 27, false),
    ("**", "\\.{\\stst}", INFIX, 28, false),
    ("//", "\\.{\\slsl}", INFIX, 29, false),
    ("^^", "\\.{\\ct\\ct}", INFIX, 30, false),
    ("|-", "\\.{\\vdash}", INFIX, 31, false),
    ("|=", "\\.{\\models}", INFIX, 32, false),
    ("-|", "\\.{\\dashv}", INFIX, 33, false),
    ("=|", "\\.{\\eqdash}", INFIX, 34, false),
    ("<:", "\\.{\\ltcolon}", INFIX, 35, false),
    (":>", "\\.{\\colongt}", INFIX, 35, false),
    (":=", "\\.{:=}", INFIX, 35, false),
    ("::=", "\\.{::=}", INFIX, 36, false),
    ("(+)", "\\.{\\oplus}", INFIX, 37, false),
    ("(-)", "\\.{\\ominus}", INFIX, 37, false),
    ("\\oplus", "\\.{\\oplus}", INFIX, 37, false),
    ("\\ominus", "\\.{\\ominus}", INFIX, 37, false),
    ("(.)", "\\.{\\odot}", INFIX, 38, false),
    ("\\odot", "\\.{\\odot}", INFIX, 38, false),
    ("(/)", "\\.{\\oslash}", INFIX, 39, false),
    ("\\oslash", "\\.{\\oslash}", INFIX, 39, false),
    ("(\\X)", "\\.{\\otimes}", INFIX, 40, false),
    ("\\otimes", "\\.{\\otimes}", INFIX, 40, false),
    ("\\uplus", "\\.{\\uplus}", INFIX, 41, false),
    ("\\sqcap", "\\.{\\sqcap}", INFIX, 42, false),
    ("\\sqcup", "\\.{\\sqcup}", INFIX, 43, false),
    ("\\div", "\\.{\\div}", INFIX, 44, false),
    ("\\star", "\\.{\\star}", INFIX, 45, false),
    ("\\o", "\\.{\\circ}", INFIX, 46, false),
    ("\\circ", "\\.{\\circ}", INFIX, 46, false),
    ("\\bigcirc", "\\.{\\bigcirc}", INFIX, 47, false),
    ("\\bullet", "\\.{\\bullet}", INFIX, 48, false),
    ("\\in", "\\.{\\in}", INFIX, 49, false),
    ("\\notin", "\\.{\\notin}", INFIX, 49, false),
    ("=", "\\.{=}", INFIX, 49, false),
    ("#", "\\.{\\neq}", INFIX, 49, false),
    ("/=", "\\.{\\neq}", INFIX, 49, false),
    ("<", "\\.{<}", INFIX, 49, false),
    (">", "\\.{>}", INFIX, 49, false),
    ("<=", "\\.{\\leq}", INFIX, 49, false),
    ("=<", "\\.{\\leq}", INFIX, 49, false),
    (">=", "\\.{\\geq}", INFIX, 49, false),
    ("\\prec", "\\.{\\prec}", INFIX, 49, false),
    ("\\succ", "\\.{\\succ}", INFIX, 49, false),
    ("\\preceq", "\\.{\\preceq}", INFIX, 49, false),
    ("\\succeq", "\\.{\\succeq}", INFIX, 49, false),
    ("\\sim", "\\.{\\sim}", INFIX, 49, false),
    ("\\simeq", "\\.{\\simeq}", INFIX, 49, false),
    ("\\approx", "\\.{\\approx}", INFIX, 49, false),
    ("\\doteq", "\\.{\\doteq}", INFIX, 49, false),
    ("\\asymp", "\\.{\\asymp}", INFIX, 50, false),
    ("\\sqsubset", "\\.{\\sqsubset}", INFIX, 51, false),
    ("\\sqsupset", "\\.{\\sqsupset}", INFIX, 51, false),
    ("\\sqsubseteq", "\\.{\\sqsubseteq}", INFIX, 51, false),
    ("\\sqsupseteq", "\\.{\\sqsupseteq}", INFIX, 51, false),
    ("\\propto", "\\.{\\propto}", INFIX, 52, false),
    (":", "\\.{:}", PUNCTUATION, 53, false),
    ("->", "\\.{\\rightarrow}", INFIX, 54, false),
    ("|->", "\\.{\\mapsto}", INFIX, 55, false),
    ("<-", "\\.{\\leftarrow}", INFIX, 56, false),
    ("==", "\\.{\\defeq}", INFIX, 57, false),
    ("ELSE", "\\.{\\ELSE}", PREFIX, 58, false),
    ("THEN", "\\.{\\THEN}", PREFIX, 58, false),
    ("LET", "\\.{\\LET}", INFIX, 59, false),
    ("IN", "\\.{\\IN}", INFIX, 59, false),
    ("[]", "{\\Box}", INFIX, 60, false),
    ("::", "{\\coloncolon}", INFIX, 61, false),
    ("ASSUME", "{\\ASSUME}", KEYWORD, 62, false),
    ("PROVE", "{\\PROVE}", KEYWORD, 62, false),
    ("..", "\\.{\\dotdot}", INFIX, 0, false),
    ("...", "\\.{\\dots}", INFIX, 0, false),
    ("$", "\\.{\\,\\$\\,}", INFIX, 0, false),
    ("$$", "\\.{\\,\\$\\$\\,}", INFIX, 0, false),
    ("?", "\\.{?}", INFIX, 0, false),
    ("??", "\\.{\\,??\\,}", INFIX, 0, false),
    ("%", "\\.{\\%}", INFIX, 0, false),
    ("%%", "\\.{\\,\\%\\%\\,}", INFIX, 0, false),
    ("##", "\\.{\\,\\#\\#\\,}", INFIX, 0, false),
    ("@@", "\\.{\\,@@\\,}", INFIX, 0, false),
    ("!!", "\\.{!!}", INFIX, 0, false),
    ("\\times", "\\.{\\times}", INFIX, 0, false),
    ("\\leq", "\\.{\\leq}", INFIX, 0, false),
    ("\\geq", "\\.{\\geq}", INFIX, 0, false),
    ("\\mod", "\\.{\\%}", INFIX, 0, false),
    ("\\wr", "\\.{\\wr}", INFIX, 0, false),
    ("\\cong", "\\.{\\cong}", INFIX, 0, false),
    ("!", "{\\bang}", INFIX, 0, false),
    (",", ",\\,", PUNCTUATION, 0, false),
    (".", ".", PUNCTUATION, 0, false),
    ("-.", "\\.{-\\!.\\,}", MISC, 0, false),
    ("@", "@", MISC, 0, false),
    ("fair", "{\\p@fair}", KEYWORD, 0, true),
    ("algorithm", "{\\p@algorithm}", KEYWORD, 0, true),
    ("--fair", "{\\p@mmfair}", KEYWORD, 0, true),
    ("--algorithm", "{\\p@mmalgorithm}", KEYWORD, 0, true),
    (";", "{\\p@semicolon}", PUNCTUATION, 63, true),
    ("assert", "{\\p@assert}", KEYWORD, 0, true),
    ("await", "{\\p@await}", KEYWORD, 0, true),
    ("begin", "{\\p@begin}", KEYWORD, 0, true),
    ("end", "{\\p@end}", KEYWORD, 0, true),
    ("call", "{\\p@call}", KEYWORD, 0, true),
    ("define", "{\\p@define}", KEYWORD, 0, true),
    ("do", "{\\p@do}", KEYWORD, 0, true),
    ("either", "{\\p@either}", INFIX, 64, true),
    ("or", "{\\p@or}", INFIX, 64, true),
    ("goto", "{\\p@goto}", KEYWORD, 0, true),
    ("if", "{\\p@if}", KEYWORD, 0, true),
    ("then", "{\\p@then}", INFIX, 65, true),
    ("else", "{\\p@else}", INFIX, 65, true),
    ("elsif", "{\\p@elsif}", INFIX, 65, true),
    ("macro", "{\\p@macro}", KEYWORD, 0, true),
    ("print", "{\\p@print}", KEYWORD, 0, true),
    ("procedure", "{\\p@procedure}", KEYWORD, 0, true),
    ("process", "{\\p@process}", KEYWORD, 0, true),
    ("return", "{\\p@return}", KEYWORD, 0, true),
    ("skip", "{\\p@skip}", KEYWORD, 0, true),
    ("variable", "{\\p@variable}", KEYWORD, 0, true),
    ("variables", "{\\p@variables}", KEYWORD, 0, true),
    ("while", "{\\p@while}", KEYWORD, 0, true),
    ("with", "{\\p@with}", KEYWORD, 0, true),
    ("when", "{\\p@when}", KEYWORD, 0, true),
    ("\u{0}", "{\\p@lparen}", LEFT_PAREN, 0, true),
    ("\u{1}", "{\\p@rparen}", RIGHT_PAREN, 0, true),
    ("\u{2}", "{\\p@lbrace}", LEFT_PAREN, 0, true),
    ("\u{3}", "{\\p@rbrace}", RIGHT_PAREN, 0, true),
];

struct Tables {
    builtin: HashMap<&'static str, Symbol>,
    pcal_builtin: HashMap<&'static str, Symbol>,
    prefix: HashSet<String>,
    pcal_prefix: HashSet<String>,
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let mut builtin = HashMap::new();
        let mut pcal_builtin = HashMap::new();
        for &(tla, tex, st, at, pcal) in SYMBOLS {
            let sym = Symbol {
                tla_string: tla.into(),
                tex_string: tex.into(),
                symbol_type: st,
                alignment_type: at,
                pcal,
            };
            if !pcal {
                builtin.insert(tla, sym.clone());
            }
            pcal_builtin.insert(tla, sym);
        }
        let mk_prefix = |m: &HashMap<&'static str, Symbol>| {
            let mut set = HashSet::new();
            for k in m.keys() {
                let cs: Vec<char> = k.chars().collect();
                if crate::misc::is_letter(cs[0])
                    || (cs.len() > 1 && cs[0] == '\\' && crate::misc::is_letter(cs[1]))
                {
                    continue;
                }
                let mut n = cs.len();
                while n > 0 {
                    set.insert(cs[..n].iter().collect::<String>());
                    n -= 1;
                }
            }
            set
        };
        let prefix = mk_prefix(&builtin);
        let pcal_prefix = mk_prefix(&pcal_builtin);
        Tables {
            builtin,
            pcal_builtin,
            prefix,
            pcal_prefix,
        }
    })
}

/// `BuiltInSymbols.IsBuiltInSymbol(str)`.
pub fn is_builtin_symbol(s: &str) -> bool {
    tables().builtin.contains_key(s)
}

/// `BuiltInSymbols.IsBuiltInSymbol(str, pcalMode)`.
pub fn is_builtin_symbol_p(s: &str, pcal_mode: bool) -> bool {
    get_builtin_symbol_p(s, pcal_mode).is_some()
}

/// `BuiltInSymbols.GetBuiltInSymbol(str, pcalMode)`.
pub fn get_builtin_symbol_p(s: &str, pcal_mode: bool) -> Option<&'static Symbol> {
    let t = tables();
    let sym = if pcal_mode {
        t.pcal_builtin.get(s)
    } else {
        t.builtin.get(s)
    };
    match sym {
        Some(sym) if !(sym.pcal && !pcal_mode) => Some(sym),
        _ => None,
    }
}

/// `BuiltInSymbols.GetBuiltInSymbol(str, true)` dereferenced, throwing a
/// `NullPointerException` (as Java would) when the symbol is unknown.
pub fn sym(s: &str) -> &'static Symbol {
    match get_builtin_symbol_p(s, true) {
        Some(sym) => sym,
        None => crate::error::npe(),
    }
}

/// `BuiltInSymbols.IsBuiltInPrefix(str)`.
pub fn is_builtin_prefix(s: &str) -> bool {
    tables().prefix.contains(s)
}

/// `BuiltInSymbols.IsBuiltInPrefix(str, pcal)`.
pub fn is_builtin_prefix_p(s: &str, pcal: bool) -> bool {
    if pcal {
        tables().pcal_prefix.contains(s)
    } else {
        tables().prefix.contains(s)
    }
}

/// `BuiltInSymbols.IsStringChar`.
pub fn is_string_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || " ~!@#$%^&*()_-+={}[]|:;<,>.?/`'".contains(ch)
}

/// `BuiltInSymbols.CanPrecedeLabel`.
pub fn can_precede_label(s: &str) -> bool {
    matches!(
        s,
        ";" | ")" | "{" | "begin" | "do" | "either" | "or" | "then" | "else" | "elsif"
    )
}

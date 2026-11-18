//! SANY's syntax-tree node kinds (`tla2sany.st.SyntaxTreeConstants`) and the
//! JavaCC token kinds of `TLAplusParserConstants` that the parser uses.
#![allow(non_upper_case_globals, dead_code)]

pub const NULL_ID: i32 = 327;
pub const N_ActDecl: i32 = 328;
pub const N_ActionExpr: i32 = 329;
pub const N_AssumeDecl: i32 = 330;
pub const N_AssumeProve: i32 = 331;
pub const N_Assumption: i32 = 332;
pub const N_BeginModule: i32 = 333;
pub const N_Body: i32 = 334;
pub const N_BoundQuant: i32 = 335;
pub const N_Case: i32 = 336;
pub const N_CaseArm: i32 = 337;
pub const N_ConjItem: i32 = 340;
pub const N_ConjList: i32 = 341;
pub const N_ConsDecl: i32 = 342;
pub const N_DisjItem: i32 = 343;
pub const N_DisjList: i32 = 344;
pub const N_EndModule: i32 = 345;
pub const N_Except: i32 = 346;
pub const N_ExceptComponent: i32 = 347;
pub const N_ExceptSpec: i32 = 348;
pub const N_Times: i32 = 349;
pub const N_Extends: i32 = 350;
pub const N_FairnessExpr: i32 = 351;
pub const N_FcnAppl: i32 = 352;
pub const N_FcnConst: i32 = 353;
pub const N_FieldSet: i32 = 354;
pub const N_FieldVal: i32 = 355;
pub const N_FunctionDefinition: i32 = 356;
pub const N_FunctionParam: i32 = 357;
pub const N_GeneralId: i32 = 358;
pub const N_GenInfixOp: i32 = 359;
pub const N_GenNonExpPrefixOp: i32 = 360;
pub const N_GenPostfixOp: i32 = 361;
pub const N_GenPrefixOp: i32 = 362;
pub const N_IdentDecl: i32 = 363;
pub const N_Real: i32 = 364;
pub const N_IdentifierTuple: i32 = 365;
pub const N_IdentLHS: i32 = 366;
pub const N_IdPrefix: i32 = 367;
pub const N_IdPrefixElement: i32 = 368;
pub const N_IfThenElse: i32 = 369;
pub const N_InfixDecl: i32 = 370;
pub const N_InfixExpr: i32 = 371;
pub const N_InfixLHS: i32 = 372;
pub const N_InfixOp: i32 = 373;
pub const N_InnerProof: i32 = 374;
pub const N_Instance: i32 = 375;
pub const N_NonLocalInstance: i32 = 376;
pub const N_Integer: i32 = 377;
pub const N_LetDefinitions: i32 = 379;
pub const N_LetIn: i32 = 380;
pub const N_MaybeBound: i32 = 381;
pub const N_Module: i32 = 382;
pub const N_ModuleDefinition: i32 = 383;
pub const N_NonExpPrefixOp: i32 = 384;
pub const N_Number: i32 = 385;
pub const N_NumberedAssumeProve: i32 = 386;
pub const N_OpApplication: i32 = 387;
pub const N_OpArgs: i32 = 388;
pub const N_OperatorDefinition: i32 = 389;
pub const N_OtherArm: i32 = 390;
pub const N_ParamDecl: i32 = 391;
pub const N_ParamDeclaration: i32 = 392;
pub const N_ParenExpr: i32 = 393;
pub const N_PostfixDecl: i32 = 394;
pub const N_PostfixExpr: i32 = 395;
pub const N_PostfixLHS: i32 = 396;
pub const N_PostfixOp: i32 = 397;
pub const N_PrefixDecl: i32 = 398;
pub const N_PrefixExpr: i32 = 399;
pub const N_PrefixLHS: i32 = 400;
pub const N_PrefixOp: i32 = 401;
pub const N_Proof: i32 = 402;
pub const N_ProofStep: i32 = 406;
pub const N_QEDStep: i32 = 407;
pub const N_QuantBound: i32 = 408;
pub const N_RcdConstructor: i32 = 409;
pub const N_RecordComponent: i32 = 410;
pub const N_SetEnumerate: i32 = 411;
pub const N_SetOfAll: i32 = 413;
pub const N_SetOfFcns: i32 = 414;
pub const N_SetOfRcds: i32 = 415;
pub const N_String: i32 = 418;
pub const N_SubsetOf: i32 = 419;
pub const N_Substitution: i32 = 420;
pub const N_TempDecl: i32 = 421;
pub const N_Theorem: i32 = 422;
pub const N_Tuple: i32 = 423;
pub const N_UnboundOrBoundChoose: i32 = 424;
pub const N_UnboundQuant: i32 = 425;
pub const N_VariableDeclaration: i32 = 426;
pub const T_IN: i32 = 427;
pub const T_EQUAL: i32 = 428;
pub const N_NewSymb: i32 = 429;
pub const N_Lambda: i32 = 430;
pub const N_Recursive: i32 = 431;
pub const N_Label: i32 = 432;
pub const N_StructOp: i32 = 433;
pub const N_NumerableStep: i32 = 434;
pub const N_TerminalProof: i32 = 435;
pub const N_UseOrHide: i32 = 436;
pub const N_NonExprBody: i32 = 437;
pub const N_DefStep: i32 = 438;
pub const N_HaveStep: i32 = 439;
pub const N_TakeStep: i32 = 440;
pub const N_WitnessStep: i32 = 441;
pub const N_PickStep: i32 = 442;
pub const N_CaseStep: i32 = 443;
pub const N_AssertStep: i32 = 444;

/// `SyntaxTreeConstants.SyntaxNodeImage` for the node kinds (index - NULL_ID).
const NODE_IMAGES: &[&str] = &[
    "Not a node",
    "N_ActDecl",
    "N_ActionExpr",
    "N_AssumeDecl",
    "N_AssumeProve",
    "N_Assumption",
    "N_BeginModule",
    "N_Body",
    "N_BoundedQuant",
    "N_Case",
    "N_CaseArm",
    "N_CaseStatement",
    "N_ChooseStatement",
    "N_ConjItem",
    "N_ConjList",
    "N_ConsDecl",
    "N_DisjItem",
    "N_DisjList",
    "N_EndModule",
    "N_Except",
    "N_ExceptComponent",
    "N_ExceptSpec",
    "N_Times",
    "N_Extends",
    "N_FairnessExpr",
    "N_FcnAppl",
    "N_FcnConst",
    "N_FieldSet",
    "N_FieldVal",
    "N_FunctionDefinition",
    "N_FunctionParam",
    "N_GeneralId",
    "N_GenInfixOp",
    "N_GenNonExpPrefixOp",
    "N_GenPostfixOp",
    "N_GenPrefixOp",
    "N_IdentDecl",
    "N_Real",
    "N_IdentifierTuple",
    "N_IdentLHS",
    "N_IdPrefix",
    "N_IdPrefixElement",
    "N_IfThenElse",
    "N_InfixDecl",
    "N_InfixExpr",
    "N_InfixLHS",
    "N_InfixOp",
    "N_InnerProof",
    "N_Instance",
    "N_NonLocalInstance",
    "N_Integer",
    "N_LeafProof",
    "N_LetDefinitions",
    "N_LetIn",
    "N_MaybeBound",
    "N_Module",
    "N_ModuleDefinition",
    "N_NonExpPrefixOp",
    "N_Number",
    "N_NumberedAssumeProve",
    "N_OpApplication",
    "N_OpArgs",
    "N_OperatorDefinition",
    "N_OtherArm",
    "N_ParamDecl",
    "N_ParamDeclaration",
    "N_ParenExpr",
    "N_PostfixDecl",
    "N_PostfixExpr",
    "N_PostfixLHS",
    "N_PostfixOp",
    "N_PrefixDecl",
    "N_PrefixExpr",
    "N_PrefixLHS",
    "N_PrefixOp",
    "N_Proof",
    "N_ProofLet",
    "N_ProofName",
    "N_ProofStatement",
    "N_ProofStep",
    "N_QEDStep",
    "N_QuantBound",
    "N_RcdConstructor",
    "N_RecordComponent",
    "N_SetEnumerate",
    "Not a node",
    "N_SetOfAll",
    "N_SetOfFcns",
    "N_SetOfRcds",
    "Not a node",
    "Not a node",
    "N_String",
    "N_SubsetOf",
    "N_Substitution",
    "N_TempDecl",
    "N_Theorem",
    "N_Tuple",
    "N_UnBoundedOrBoundedChoose",
    "N_UnboundedQuant",
    "N_VariableDeclaration",
    "Token =",
    "Token \\in",
    "N_NewSymb",
    "N_Lambda",
    "N_Recursive",
    "N_Label",
    "N_StructOp",
    "N_NumerableStep",
    "N_TerminalProof",
    "N_UseOrHide",
    "N_NonExprBody",
    "N_DefStep",
    "N_HaveStep",
    "N_TakeStep",
    "N_WitnessStep",
    "N_PickStep",
    "N_CaseStep",
    "N_AssertStep",
    "Not a node",
];

/// `SyntaxNodeImage[kind]`.
pub fn node_image(kind: i32) -> &'static str {
    if kind >= NULL_ID && ((kind - NULL_ID) as usize) < NODE_IMAGES.len() {
        NODE_IMAGES[(kind - NULL_ID) as usize]
    } else {
        "Not a node"
    }
}

/// Token images of the SPEC lexical state and their JavaCC kinds
/// (`TLAplusParserConstants`), generated from `javacc/tla+.jj`.
pub const TOKEN_KINDS: &[(&str, i32)] = &[
    ("ACTION", 38),
    ("ACTIONS", 38),
    ("ASSUME", 39),
    ("[]ASSUME", 40),
    ("ASSUMPTION", 41),
    ("AXIOM", 41),
    ("CASE", 42),
    ("CHOOSE", 43),
    ("CONSTANT", 44),
    ("CONSTANTS", 44),
    ("ELSE", 45),
    ("EXCEPT", 46),
    ("\\E", 47),
    ("\\exists", 47),
    ("∃", 47),
    ("EXTENDS", 48),
    ("\\A", 49),
    ("\\forall", 49),
    ("∀", 49),
    ("IF", 50),
    ("INSTANCE", 51),
    ("LET", 52),
    ("IN", 53),
    ("LOCAL", 54),
    ("MODULE", 55),
    ("NEW", 56),
    ("OTHER", 57),
    ("PROPOSITION", 58),
    ("LEMMA", 58),
    ("COROLLARY", 58),
    ("SF_", 59),
    ("\\EE", 60),
    ("\\AA", 61),
    ("THEN", 62),
    ("BY", 63),
    ("ONLY", 64),
    ("DEFINE", 65),
    ("DEF", 66),
    ("DEFS", 66),
    ("THEOREM", 67),
    ("USE", 68),
    ("HIDE", 69),
    ("HAVE", 70),
    ("OBVIOUS", 71),
    ("OMITTED", 72),
    ("LAMBDA", 73),
    ("TAKE", 74),
    ("PROOF", 75),
    ("PROVE", 76),
    ("[]PROVE", 77),
    ("QED", 78),
    ("RECURSIVE", 79),
    ("STATE", 80),
    ("TEMPORAL", 81),
    ("TEMPORALS", 81),
    ("PICK", 82),
    ("WITNESS", 83),
    ("SUFFICES", 84),
    ("VARIABLE", 85),
    ("VARIABLES", 85),
    ("WF_", 86),
    ("WITH", 87),
    (",", 88),
    (":", 89),
    ("::", 90),
    ("∷", 90),
    (".", 91),
    ("_", 92),
    ("==", 93),
    ("≜", 93),
    ("(", 94),
    (")", 95),
    ("-|-", 96),
    ("[", 97),
    ("]_", 98),
    ("]", 99),
    ("{", 100),
    ("}", 101),
    ("<<", 102),
    ("⟨", 102),
    (">>_", 103),
    ("⟩_", 103),
    (">>", 104),
    ("⟩", 104),
    ("!", 105),
    ("->", 106),
    ("→", 106),
    ("<-", 107),
    ("←", 107),
    ("|->", 108),
    ("↦", 108),
    ("'", 113),
    ("^+", 114),
    ("⁺", 114),
    ("^*", 115),
    ("^#", 116),
    ("-.", 117),
    ("\\lnot", 118),
    ("¬", 118),
    ("\\neg", 119),
    ("~", 120),
    ("[]", 121),
    ("□", 121),
    ("<>", 122),
    ("◇", 122),
    ("ENABLED", 123),
    ("UNCHANGED", 124),
    ("SUBSET", 125),
    ("UNION", 126),
    ("DOMAIN", 127),
    ("/\\", 129),
    ("∧", 129),
    ("/=", 130),
    ("/", 131),
    ("\\/", 132),
    ("∨", 132),
    ("\\approx", 133),
    ("\\asymp", 134),
    ("\\bigcirc", 135),
    ("\\bullet", 136),
    ("\\cap", 137),
    ("\\cdot", 138),
    ("\\circ", 139),
    ("\\cong", 140),
    ("\\cup", 141),
    ("\\div", 142),
    ("\\doteq", 143),
    ("\\equiv", 144),
    ("\\geq", 145),
    ("\\gg", 146),
    ("\\in", 147),
    ("∈", 147),
    ("\\intersect", 148),
    ("\\union", 149),
    ("\\land", 150),
    ("\\leq", 151),
    ("\\ll", 152),
    ("\\lor", 153),
    ("\\o", 154),
    ("\\odot", 155),
    ("\\ominus", 156),
    ("\\oplus", 157),
    ("\\oslash", 158),
    ("\\otimes", 159),
    ("\\prec", 160),
    ("\\preceq", 161),
    ("\\propto", 162),
    ("\\sim", 163),
    ("\\simeq", 164),
    ("\\sqcap", 165),
    ("\\sqcup", 166),
    ("\\sqsubset", 167),
    ("\\sqsupset", 168),
    ("\\sqsubseteq", 169),
    ("\\sqsupseteq", 170),
    ("\\star", 171),
    ("\\subset", 172),
    ("\\subseteq", 173),
    ("\\succ", 174),
    ("\\succeq", 175),
    ("\\supset", 176),
    ("\\supseteq", 177),
    ("\\uplus", 178),
    ("\\wr", 179),
    ("\\", 180),
    ("~>", 181),
    ("=>", 182),
    ("=<", 183),
    ("=|", 184),
    ("=", 185),
    ("##", 186),
    ("#", 187),
    ("^^", 188),
    ("^", 189),
    ("--", 190),
    ("-|", 191),
    ("-+->", 192),
    ("-", 193),
    ("**", 194),
    ("*", 195),
    ("++", 196),
    ("+", 197),
    ("<=>", 198),
    ("<:", 199),
    ("<=", 200),
    ("<", 201),
    (">=", 202),
    (">", 203),
    ("...", 204),
    ("..", 205),
    ("||", 206),
    ("|", 207),
    ("|-", 208),
    ("|=", 209),
    ("&&", 210),
    ("&", 211),
    ("$$", 212),
    ("$", 213),
    ("??", 214),
    ("%%", 215),
    ("%", 216),
    ("@@", 217),
    ("!!", 218),
    (":>", 219),
    (":=", 220),
    ("::=", 221),
    ("(+)", 222),
    ("(-)", 223),
    ("(.)", 224),
    ("(/)", 225),
    ("(\\X)", 226),
    ("\\notin", 227),
    ("≈", 228),
    ("≔", 229),
    ("≍", 230),
    ("◯", 231),
    ("⩴", 232),
    ("●", 233),
    ("∩", 234),
    ("⋅", 235),
    ("∘", 236),
    ("≅", 237),
    ("∪", 238),
    ("÷", 239),
    ("≐", 240),
    ("‥", 241),
    ("…", 242),
    ("≡", 243),
    ("‼", 244),
    ("≥", 245),
    ("≫", 246),
    ("⇔", 247),
    ("⇒", 248),
    ("⫤", 249),
    ("↝", 250),
    ("≤", 251),
    ("≪", 252),
    ("⊣", 253),
    ("≠", 254),
    ("∉", 255),
    ("⊙", 256),
    ("⊖", 257),
    ("⊕", 258),
    ("⊘", 259),
    ("⊗", 260),
    ("⇸", 261),
    ("≺", 262),
    ("⪯", 263),
    ("∝", 264),
    ("⁇", 265),
    ("⊨", 266),
    ("⊢", 267),
    ("∼", 268),
    ("≃", 269),
    ("⊓", 270),
    ("⊔", 271),
    ("⊏", 272),
    ("⊑", 273),
    ("⊐", 274),
    ("⊒", 275),
    ("⋆", 276),
    ("⊂", 277),
    ("⊆", 278),
    ("≻", 279),
    ("⪰", 280),
    ("⊃", 281),
    ("⊇", 282),
    ("×", 283),
    ("⊎", 284),
    ("‖", 285),
    ("≀", 286),
    ("\\times", 287),
    ("\\X", 288),
    ("//", 128),
];

// JavaCC token kinds used by the parser (`TLAplusParserConstants`).
pub const EOF: i32 = 0;
pub const BM1: i32 = 3;
pub const BM0: i32 = 35;
pub const SEPARATOR: i32 = 36;
pub const END_MODULE: i32 = 37;
pub const NUMBER_LITERAL: i32 = 109;
pub const STRING_LITERAL: i32 = 110;
pub const BAND: i32 = 111;
pub const BOR: i32 = 112;
pub const DEFBREAK: i32 = 96;
pub const IDENTIFIER: i32 = 289;
pub const PROOF_STEP_LEXEME: i32 = 290;
pub const PROOF_IMPLICIT_STEP_LEXEME: i32 = 291;
pub const PROOF_STEP_DOT_LEXEME: i32 = 292;
pub const BARE_LEVEL_LEXEME: i32 = 293;
pub const UNNUMBERED_STEP_LEXEME: i32 = 294;

/// The kind of a token of the SPEC state with this image (keywords,
/// punctuation and operator symbols).
pub fn token_kind(image: &str) -> Option<i32> {
    TOKEN_KINDS
        .iter()
        .find(|(s, _)| *s == image)
        .map(|(_, k)| *k)
}

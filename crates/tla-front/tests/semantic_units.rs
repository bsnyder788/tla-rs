//! Ports of SANY's semantic unit tests that use the Java API:
//! `IncrementalSemanticParseTests`, `TestBuiltInOperatorInitialization`,
//! `TestContext` and `TestErrorMessageFormatting`
//! (`test/tla2sany/semantic/`).

use tla_front::incremental::{self, Generated};
use tla_front::semantic::{self, code, Errors};

// --------------------------------------------- IncrementalSemanticParseTests

/// `LevelConstants.ConstantLevel`
const CONSTANT_LEVEL: u8 = 0;

/// `getTreeNode().getLocation()` of the expression parsed from `src`.
fn span_of_expr(src: &str) -> (u32, u32, u32, u32) {
    let e = tla_front::parser::parse_expression_fragment(src).unwrap();
    incremental::location_of(e.span)
}

/// Java: `tla2sany.semantic.IncrementalSemanticParseTests#basicOpDefTest`
#[test]
fn basic_op_def_test() {
    let syntax = tla_front::parser::parse_definition_fragment("op == 0").unwrap();
    let r = incremental::process_operator("op == 0", &[]).unwrap();
    assert!(r.errors.is_success(), "{}", r.errors);
    let result = &r.result;
    assert_eq!("OpDefNode", result.class);
    assert_eq!("op", result.name);
    assert_eq!(0, r.arity(result));
    assert!(!r.in_recursive(result));
    // levelCheck
    assert!(r.errors.is_success(), "{}", r.errors);
    assert_eq!(incremental::location_of(syntax.span), result.span);
    assert_eq!(CONSTANT_LEVEL, result.level);
    assert_eq!("NumeralNode", r.body(result).unwrap().class);
}

/// Java: `tla2sany.semantic.IncrementalSemanticParseTests#basicExpressionTest`
#[test]
fn basic_expression_test() {
    let r = incremental::generate_expression("0", &[]).unwrap();
    assert!(r.errors.is_success(), "{}", r.errors);
    let result = &r.result;
    assert_eq!(span_of_expr("0"), result.span);
    assert_eq!(CONSTANT_LEVEL, result.level);
    assert_eq!("NumeralNode", result.class);
}

/// `new BigInteger(digits, radix)` as a decimal string.
fn big_integer(digits: &str, radix: u32) -> String {
    // Little-endian base-10^9 limbs.
    let mut limbs: Vec<u64> = vec![0];
    for c in digits.chars() {
        let mut carry = c.to_digit(radix).unwrap() as u64;
        for l in limbs.iter_mut() {
            let v = *l * radix as u64 + carry;
            *l = v % 1_000_000_000;
            carry = v / 1_000_000_000;
        }
        while carry > 0 {
            limbs.push(carry % 1_000_000_000);
            carry /= 1_000_000_000;
        }
    }
    let mut s = limbs.last().unwrap().to_string();
    for l in limbs.iter().rev().skip(1) {
        s.push_str(&format!("{:09}", l));
    }
    s
}

fn big_radix_numeral_test(literal: &str, radix: u32) {
    let r = incremental::generate_expression(literal, &[]).unwrap();
    assert!(r.errors.is_success(), "{}", r.errors);
    assert_eq!("NumeralNode", r.result.class);
    assert_eq!(Some(false), r.use_val(&r.result));
    let expected = big_integer(&literal[2..], radix);
    assert_eq!(Some(expected), r.big_val(&r.result));
}

/// Regression test for tlaplus issue 1419: radix-prefixed numerals (\b, \o,
/// \h) that overflow a Java int must fall back to BigInteger correctly.
/// Java: `tla2sany.semantic.IncrementalSemanticParseTests#bigRadixNumeralTest`
#[test]
fn big_radix_numeral_test_all() {
    big_radix_numeral_test(&format!("\\b{}", "1".repeat(32)), 2);
    big_radix_numeral_test(&format!("\\o{}", "7".repeat(12)), 8);
    big_radix_numeral_test(&format!("\\h{}", "f".repeat(9)), 16);
}

/// The common part of the LET/INSTANCE tests: the result is a LetInNode
/// whose body applies an instantiated definition of `module`'s `op`.
fn check_let_in(r: &Generated, src: &str, module: &str, op: &str) {
    assert!(r.errors.is_success(), "{}", r.errors);
    let result = &r.result;
    // levelCheck
    assert!(r.errors.is_success(), "{}", r.errors);
    assert_eq!(span_of_expr(src), result.span);
    assert_eq!(CONSTANT_LEVEL, result.level);
    assert_eq!("LetInNode", result.class);
    let body = r.body(result).unwrap();
    assert_eq!("OpApplNode", body.class);
    let actual_op = r.operator(&body).unwrap();
    assert_eq!("OpDefNode", actual_op.class);
    assert_eq!(
        r.module_op_def(module, op),
        r.source(&actual_op),
        "{}!{}",
        module,
        op
    );
}

/// Java: `tla2sany.semantic.IncrementalSemanticParseTests#letInExpressionTest`
#[test]
fn let_in_expression_test() {
    let src = "LET M == INSTANCE Naturals IN M!+(1, 2)";
    let deps = incremental::dependencies_of_expression(src).unwrap();
    assert_eq!(vec!["Naturals".to_string()], deps);
    let r = incremental::generate_expression(src, &[]).unwrap();
    assert!(r.modules.iter().any(|m| m == "Naturals"));
    check_let_in(&r, src, "Naturals", "+");
}

/// Java: `tla2sany.semantic.IncrementalSemanticParseTests#letInExpressionWithTransitiveDepsTest`
#[test]
fn let_in_expression_with_transitive_deps_test() {
    let src = "LET T == INSTANCE TLC IN T!JavaTime";
    let deps = incremental::dependencies_of_expression(src).unwrap();
    assert_eq!(vec!["TLC".to_string()], deps);
    let r = incremental::generate_expression(src, &[]).unwrap();
    for m in ["Naturals", "Sequences", "FiniteSets"] {
        assert!(r.modules.iter().any(|x| x == m), "{} in {:?}", m, r.modules);
    }
    check_let_in(&r, src, "TLC", "JavaTime");
}

// ----------------------------------------- TestBuiltInOperatorInitialization

/// `BuiltInOperators.Properties`: name, arity, level, max levels, weights
/// (`None`: `null`).
#[allow(clippy::type_complexity)]
const PROPERTIES: &[(&str, i32, u8, Option<&[u8]>, Option<&[u8]>)] = &[
    ("STRING", 0, 0, Some(&[]), Some(&[])),
    ("FALSE", 0, 0, Some(&[]), Some(&[])),
    ("TRUE", 0, 0, Some(&[]), Some(&[])),
    ("BOOLEAN", 0, 0, Some(&[]), Some(&[])),
    ("=", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    ("/=", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    // https://github.com/tlaplus/tlaplus/issues/1008
    (".", 2, 0, None, None),
    ("'", 1, 2, Some(&[1]), Some(&[0])),
    ("\\lnot", 1, 0, Some(&[3]), Some(&[1])),
    ("\\neg", 1, 0, None, None),
    ("\\land", 2, 0, Some(&[3, 3]), Some(&[1, 1])),
    ("\\lor", 2, 0, Some(&[3, 3]), Some(&[1, 1])),
    ("\\equiv", 2, 0, Some(&[3, 3]), Some(&[1, 1])),
    ("=>", 2, 0, Some(&[3, 3]), Some(&[1, 1])),
    ("SUBSET", 1, 0, Some(&[2]), Some(&[1])),
    ("UNION", 1, 0, Some(&[2]), Some(&[1])),
    ("DOMAIN", 1, 0, Some(&[2]), Some(&[1])),
    ("\\subseteq", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    ("\\in", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    ("\\notin", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    ("\\", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    ("\\intersect", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    ("\\union", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    ("\\times", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    ("~>", 2, 3, Some(&[3, 3]), Some(&[0, 0])),
    ("[]", 1, 3, Some(&[3]), Some(&[0])),
    ("<>", 1, 3, Some(&[3]), Some(&[0])),
    ("ENABLED", 1, 1, Some(&[2]), Some(&[0])),
    ("UNCHANGED", 1, 2, Some(&[1]), Some(&[0])),
    ("\\cdot", 2, 2, Some(&[2, 2]), Some(&[0, 0])),
    ("-+->", 2, 3, Some(&[3, 3]), Some(&[0, 0])),
    ("$AngleAct", 2, 2, Some(&[2, 1]), Some(&[0, 0])),
    ("$BoundedChoose", -1, 0, Some(&[2]), Some(&[1])),
    ("$BoundedExists", -1, 0, Some(&[3]), Some(&[1])),
    ("$BoundedForall", -1, 0, Some(&[3]), Some(&[1])),
    ("$CartesianProd", -1, 0, Some(&[2]), Some(&[1])),
    ("$Case", -1, 0, Some(&[3]), Some(&[1])),
    ("$ConjList", -1, 0, Some(&[3]), Some(&[1])),
    ("$DisjList", -1, 0, Some(&[3]), Some(&[1])),
    ("$Except", -1, 0, Some(&[2]), Some(&[1])),
    ("$FcnApply", 2, 0, Some(&[2, 2]), Some(&[1, 1])),
    ("$FcnConstructor", -1, 0, Some(&[3]), Some(&[1])),
    ("$IfThenElse", 3, 0, Some(&[3, 3, 3]), Some(&[1, 1, 1])),
    ("$NonRecursiveFcnSpec", 1, 0, Some(&[3]), Some(&[1])),
    ("$Pair", 2, 0, Some(&[3, 3]), Some(&[1, 1])),
    ("$RcdConstructor", -1, 0, Some(&[3]), Some(&[1])),
    ("$RcdSelect", 2, 0, Some(&[2, 0]), Some(&[1, 1])),
    ("$RecursiveFcnSpec", 1, 0, Some(&[3]), Some(&[1])),
    ("$Seq", -1, 0, Some(&[2]), Some(&[1])),
    ("$SetEnumerate", -1, 0, Some(&[2]), Some(&[1])),
    ("$SetOfAll", -1, 0, Some(&[2]), Some(&[1])),
    ("$SetOfFcns", -1, 0, Some(&[2]), Some(&[1])),
    ("$SetOfRcds", -1, 0, Some(&[2]), Some(&[1])),
    ("$SF", 2, 3, Some(&[1, 2]), Some(&[0, 0])),
    ("$SquareAct", 2, 2, Some(&[2, 1]), Some(&[0, 0])),
    ("$SubsetOf", 1, 0, Some(&[2]), Some(&[1])),
    ("$TemporalExists", 1, 3, Some(&[3]), Some(&[0])),
    ("$TemporalForall", 1, 3, Some(&[3]), Some(&[0])),
    ("$TemporalWhile", 2, 3, Some(&[3, 3]), Some(&[0, 0])),
    ("$Tuple", -1, 0, Some(&[2]), Some(&[1])),
    ("$UnboundedChoose", 1, 0, Some(&[2]), Some(&[1])),
    ("$UnboundedExists", 1, 0, Some(&[3]), Some(&[1])),
    ("$UnboundedForall", 1, 0, Some(&[3]), Some(&[1])),
    ("$WF", 2, 3, Some(&[1, 2]), Some(&[0, 0])),
    ("$Nop", 1, 0, Some(&[3]), Some(&[1])),
    ("$Qed", 0, 0, Some(&[]), Some(&[])),
    ("$Pfcase", 1, 0, Some(&[3]), Some(&[1])),
    ("$Have", 1, 0, Some(&[3]), Some(&[1])),
    ("$Take", 1, 0, Some(&[3]), Some(&[1])),
    ("$Pick", 1, 0, Some(&[3]), Some(&[1])),
    ("$Witness", -1, 0, Some(&[2]), Some(&[1])),
    ("$Suffices", 1, 0, Some(&[3]), Some(&[1])),
];

/// `OpDefNode.setBuiltInLevel`: an arity -1 operator keeps the first max
/// level and weight (if any).
fn expected_levels(arity: i32, v: Option<&[u8]>) -> Option<Vec<u8>> {
    v.map(|v| {
        if arity == -1 {
            v.iter().take(1).copied().collect()
        } else {
            v.to_vec()
        }
    })
}

/// Ensures all built-in operators are initialized as expected.
fn test_correct_and_complete() {
    let context = semantic::global_context();
    for (name, arity, level, max_levels, weights) in PROPERTIES {
        let actual = context
            .iter()
            .find(|d| d.name == *name)
            .unwrap_or_else(|| panic!("{}", name));
        assert_eq!(*name, actual.name, "{}", name);
        assert!(actual.is_builtin_kind, "{}", name);
        assert!(actual.is_builtin, "{}", name);
        assert!(!actual.is_standard_module, "{}", name);
        assert!(!actual.is_param, "{}", name);
        assert!(!actual.is_local, "{}", name);
        assert!(!actual.has_body, "{}", name);
        assert_eq!(*arity, actual.arity, "{}", name);
        if *arity == -1 {
            assert_eq!(None, actual.params, "{}", name);
        } else {
            assert_eq!(Some(*arity as usize), actual.params, "{}", name);
        }
        assert_eq!(*level, actual.level, "{}", name);
        assert_eq!(
            expected_levels(*arity, *max_levels),
            actual.arg_max_levels,
            "{}",
            name
        );
        assert_eq!(
            expected_levels(*arity, *weights),
            actual.arg_weights,
            "{}",
            name
        );
    }
    // Ensure we are checking all built-in operators.
    for d in &context {
        assert!(PROPERTIES.iter().any(|p| p.0 == d.name), "{}", d.name);
    }
    assert_eq!(PROPERTIES.len(), context.len());
}

/// Tests that initialization & re-initialization code sets the built-in
/// operator properties as expected (`global_context` builds a fresh graph,
/// like `Context.reInit()`).
/// Java: `tla2sany.semantic.TestBuiltInOperatorInitialization#testInitAndReInit`
#[test]
fn test_init_and_re_init() {
    // First initialization
    test_correct_and_complete();
    // Re-initialization when parsing a second file
    test_correct_and_complete();
}

// ------------------------------------------------------------- TestContext

/// A symbol imported by EXTENDS can conflict with an existing symbol of a
/// different class; the diagnostic must identify the kind of each side of
/// the conflict. Java merges two hand-built `Context`s
/// (`Context.mergeExtendContext`): an existing definition and an incoming
/// constant declaration of the same name. The Rust front end merges the
/// contexts of extended modules the same way, so the port extends a module
/// defining `symbol` and then one declaring it as a constant.
/// Java: `tla2sany.semantic.TestContext#testDifferentSymbolClassesDiagnostic`
#[test]
fn test_different_symbol_classes_diagnostic() {
    let dir = std::env::temp_dir().join(format!("tla-front-test-context-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let write = |name: &str, body: &str| {
        std::fs::write(
            dir.join(format!("{}.tla", name)),
            format!("---- MODULE {} ----\n{}\n====\n", name, body),
        )
        .unwrap();
    };
    write("ExistingDefinition", "symbol == TRUE");
    write("IncomingDeclaration", "CONSTANT symbol");
    write("Merge", "EXTENDS ExistingDefinition, IncomingDeclaration");
    let log = semantic::analyze_file(&dir.join("Merge.tla"), &[]);
    std::fs::remove_dir_all(&dir).unwrap();

    assert_eq!(1, log.error_details().len(), "{}", log);
    let diagnostic = log.error_details()[0];
    assert_eq!(
        code::EXTENDED_MODULES_SYMBOL_UNIFICATION_CONFLICT,
        diagnostic.code
    );
    // "The %s of '%s' conflicts with \nits %s at %s." with parameters
    // (incoming kind, name, existing kind, location).
    assert!(
        diagnostic
            .message
            .starts_with("The declaration of 'symbol' conflicts with \nits definition at "),
        "The diagnostic should identify the incoming and existing symbol kinds: {}",
        diagnostic.message
    );
}

// ------------------------------------------------ TestErrorMessageFormatting

/// Runs SANY's syntax & semantic processing over a module body, returning
/// the error log.
fn process(module_body: &str) -> Errors {
    let module_name = "Test";
    let module = format!("---- MODULE {} ----\n{}\n====\n", module_name, module_body);
    let syntax_tree =
        tla_front::parse_source(&module, &format!("{}.tla", module_name)).expect("syntax");
    let ms = tla_front::load_from(syntax_tree, vec![]).expect("dependencies");
    semantic::sany_report(&ms).errors
}

/// Asserts that at least one recorded error renders to a message
/// containing the given substring.
fn assert_error_contains(log: &Errors, expected: &str) {
    let mut found = false;
    let mut rendered = String::new();
    for error in log.errors() {
        rendered.push_str(&error);
        rendered.push('\n');
        found |= error.contains(expected);
    }
    assert!(found, "No error mentions {}; got:\n{}", expected, rendered);
}

/// The Errors class records and returns message text verbatim.
/// Java: `tla2sany.semantic.TestErrorMessageFormatting#testPercentSignInMessageTextIsNotAFormatSpecifier`
#[test]
fn test_percent_sign_in_message_text_is_not_a_format_specifier() {
    let mut log = Errors::new();
    let message = "Couldn't resolve infix operator symbol `%'.";
    log.add_message(code::SUSPECTED_UNREACHABLE_CHECK, None, message, &[]);
    assert_eq!(message, log.messages()[0].message);
}

/// A symbol name interpolated into a message is passed as a parameter, so
/// it reaches the rendered message unchanged.
/// Java: `tla2sany.semantic.TestErrorMessageFormatting#testPercentSignInMessageParameterIsNotAFormatSpecifier`
#[test]
fn test_percent_sign_in_message_parameter_is_not_a_format_specifier() {
    let mut log = Errors::new();
    log.add_message(
        code::SUSPECTED_UNREACHABLE_CHECK,
        None,
        "Couldn't resolve infix operator symbol `%s'.",
        &[&"%%"],
    );
    assert_eq!(
        "Couldn't resolve infix operator symbol `%%'.",
        log.messages()[0].message
    );
}

/// The % operator is defined in Naturals, so using it without extending
/// Naturals is an ordinary unresolved-symbol error.
/// Java: `tla2sany.semantic.TestErrorMessageFormatting#testUnresolvedPercentOperator`
#[test]
fn test_unresolved_percent_operator() {
    let log = process("op == x % y");
    assert_error_contains(&log, "%");
}

/// As above, but reaching a different message: the % operator used in
/// nonfix form under a qualified name.
/// Java: `tla2sany.semantic.TestErrorMessageFormatting#testUnresolvedNonfixPercentOperator`
#[test]
fn test_unresolved_nonfix_percent_operator() {
    let log = process("op == A!B!%(x, y)");
    assert_error_contains(&log, "%");
}

/// The %% operator is not defined by any standard module; its error must
/// name %% (not %).
/// Java: `tla2sany.semantic.TestErrorMessageFormatting#testUnresolvedDoublePercentOperatorIsNotRenamed`
#[test]
fn test_unresolved_double_percent_operator_is_not_renamed() {
    let log = process("op == x %% y");
    assert_error_contains(&log, "%%");
}

//! Hand port of `test/formatter/FormatterE2ETest.java` (the Java assertions, via `common`, the port of
//! `test/formatter/Utils.java`).
mod common;
#[allow(unused_imports)]
use common::*;
use formatter::{FormatConfig, TlaPlusFormatter};

/// Java: `formatter.FormatterE2ETest#testSimpleModuleFormatting`
#[test]
fn test_simple_module_formatting() {
    let spec = concat!(
        "---- MODULE SimpleTest ----\n",
        "VARIABLE x\n",
        "Init == x = 0\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testModuleWithExtends`
#[test]
fn test_module_with_extends() {
    let spec = concat!(
        "---- MODULE TestWithExtends ----\n",
        "EXTENDS Naturals, TLC\n",
        "VARIABLE counter\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testMultipleVariables`
#[test]
fn test_multiple_variables() {
    let spec = concat!(
        "---- MODULE MultiVar ----\n",
        "VARIABLES x, y, z\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testOperatorDefinition`
#[test]
fn test_operator_definition() {
    let spec = concat!(
        "---- MODULE OpTest ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE x\n",
        "Inc == x + 1\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testComplexExpression`
#[test]
fn test_complex_expression() {
    let spec = concat!(
        "---- MODULE ComplexTest ----\n",
        "VARIABLE state\n",
        "NextState == state' = IF state = \"ready\" THEN \"running\" ELSE \"done\"\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testLineWidthConfiguration`
#[test]
fn test_line_width_configuration() {
    let spec = concat!(
        "---- MODULE WidthTest ----\n",
        "VARIABLES verylongvariablename, anotherlongname, yetanothername, abc\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
    let wrapped = concat!(
        "---- MODULE WidthTest ----\n",
        "VARIABLES verylongvariablename,\n",
        "          anotherlongname,\n",
        "          yetanothername,\n",
        "          abc\n",
        "====\n",
    );
    assert_spec_equals_width(&wrapped, &spec, 20);
}

/// Java: `formatter.FormatterE2ETest#testLongOperatorBreaking`
#[test]
fn test_long_operator_breaking() {
    let spec = concat!(
        "---- MODULE LongOpTest ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE state\n",
        "VeryLongOperatorName == state = \"this is a long expression that should break\"\n",
        "====\n",
    );
    let wrapped = concat!(
        "---- MODULE LongOpTest ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE state\n",
        "VeryLongOperatorName ==\n",
        "  state = \"this is a long expression that should break\"\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
    assert_spec_equals_width(&wrapped, &spec, 60);
}

/// Java: `formatter.FormatterE2ETest#testShortVsLongOperatorFormatting`
#[test]
fn test_short_vs_long_operator_formatting() {
    // Short operator should stay on one line
    let short_spec = concat!(
        "---- MODULE ShortOp ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE x\n",
        "Inc == x + 1\n",
        "====\n",
    );
    assert_spec_unchanged(&short_spec);
    // Long operator should break with narrow width
    let long_spec = concat!(
        "---- MODULE LongOp ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE state\n",
        "VeryLongOperatorName == state = \"this is a very long expression that should break when narrow\"\n",
        "====\n",
    );
    let expected_wrapped = concat!(
        "---- MODULE LongOp ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE state\n",
        "VeryLongOperatorName ==\n",
        "  state =\n",
        "    \"this is a very long expression that should break when narrow\"\n",
        "====\n",
    );
    assert_spec_equals_width(&expected_wrapped, &long_spec, 40);
}

/// Java: `formatter.FormatterE2ETest#testPreAndPostModuleContent`
#[test]
fn test_pre_and_post_module_content() {
    let spec = concat!(
        "This is a comment before the module.\n",
        "---- MODULE TestModule ----\n",
        "VARIABLE x\n",
        "====\n",
        "This is content after the module.\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testTheorem`
#[test]
fn test_theorem() {
    let spec = concat!(
        "---- MODULE TheoremTest ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE x\n",
        "THEOREM TRUE\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testNamedTheorem`
#[test]
fn test_named_theorem() {
    let spec = concat!(
        "---- MODULE NamedTheoremTest ----\n",
        "VARIABLE x\n",
        "THEOREM MyTheorem == x = 0\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testEmptyModule`
#[test]
fn test_empty_module() {
    let spec = concat!("---- MODULE Empty ----\n", "====\n",);
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testConfigurationValidation`
#[test]
fn test_configuration_validation() {
    assert!(
        FormatConfig::new(-1, 4).is_err(),
        "Expected IllegalArgumentException"
    );
    assert!(
        FormatConfig::new(80, -1).is_err(),
        "Expected IllegalArgumentException"
    );
    // These should be valid — no exception expected
    FormatConfig::new(1, 0).unwrap();
    FormatConfig::new(200, 8).unwrap();
}

/// Java: `formatter.FormatterE2ETest#testComplexModuleStructure`
#[test]
fn test_complex_module_structure() {
    let spec = concat!(
        "---- MODULE ComplexStructure ----\n",
        "EXTENDS Naturals\n",
        "VARIABLES x, y, z\n",
        "\n",
        "Init == x = 0\n",
        "\n",
        "Next == x + 1\n",
        "\n",
        "Spec == TRUE\n",
        "\n",
        "THEOREM TRUE\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testNewlinePreservation`
#[test]
fn test_newline_preservation() {
    let spec = concat!(
        "---- MODULE NewlineTest ----\n",
        "VARIABLE x\n",
        "\n",
        "\n",
        "Init == x = 0\n",
        "\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testMultipleNewlinePatterns`
#[test]
fn test_multiple_newline_patterns() {
    let spec = concat!(
        "---- MODULE MultiNewline ----\n",
        "EXTENDS Naturals\n",
        "\n",
        "\n",
        "\n",
        "VARIABLES x, y\n",
        "\n",
        "Op1 == TRUE\n",
        "\n",
        "\n",
        "Op2 == FALSE\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testSingleNewlinesRemainSingle`
#[test]
fn test_single_newlines_remain_single() {
    let spec = concat!(
        "---- MODULE SingleNewlines ----\n",
        "VARIABLE x\n",
        "Init == x = 0\n",
        "====\n",
    );
    assert_spec_unchanged(&spec);
}

/// Java: `formatter.FormatterE2ETest#testExtendsLocalModuleWithOtherModules`
#[test]
fn test_extends_local_module_with_other_modules() {
    // SANY returns empty getHumanReadableImage() for certain local module names
    // in EXTENDS, even though getImage() has the correct value.
    // This caused "EXTENDS , TLC" instead of "EXTENDS TokenRing, TLC".
    let tmp = std::env::temp_dir().join(format!("tlatest{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let base = concat!(
        "---- MODULE TokenRing ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE x\n",
        "====\n",
    );
    std::fs::write(tmp.join("TokenRing.tla"), base).unwrap();
    let main = concat!(
        "---- MODULE Main ----\n",
        "EXTENDS TokenRing, TLC\n",
        "====\n"
    );
    let main_file = tmp.join("Main.tla");
    std::fs::write(&main_file, main).unwrap();
    let r = TlaPlusFormatter::from_file(&main_file, &FormatConfig::default(), true);
    let _ = std::fs::remove_dir_all(&tmp);
    let output = r.unwrap_or_else(|e| panic!("{}", e)).output().to_string();
    assert!(
        output.contains("EXTENDS TokenRing, TLC"),
        "EXTENDS should preserve local module name, got: {}",
        output
    );
}

/// Java: `formatter.FormatterE2ETest#testModuleWithExtendsBreak`
#[test]
fn test_module_with_extends_break() {
    let spec = concat!(
        "---- MODULE TestWithExtends ----\n",
        "EXTENDS Naturals, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC, TLC\n",
        "VARIABLE counter\n",
        "====\n",
    );
    let wrapped = concat!(
        "---- MODULE TestWithExtends ----\n",
        "EXTENDS Naturals,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC,\n",
        "        TLC\n",
        "VARIABLE counter\n",
        "====\n",
    );
    assert_spec_equals(&wrapped, &spec);
}

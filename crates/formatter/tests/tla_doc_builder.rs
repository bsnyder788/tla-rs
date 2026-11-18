//! Hand port of `test/formatter/TlaDocBuilderTest.java`.
use formatter::builder::Builder;
use formatter::st::Tree;
use formatter::{Doc, FormatConfig, TlaPlusFormatter};

fn config() -> FormatConfig {
    FormatConfig::new(80, 4).unwrap()
}

fn format(spec: &str) -> String {
    TlaPlusFormatter::from_string(spec, &config(), true)
        .unwrap_or_else(|e| panic!("{}", e))
        .output()
        .to_string()
}

/// Java: `formatter.TlaDocBuilderTest#testBuildWithNullNode`
#[test]
fn test_build_with_null_node() {
    let tree = Tree::default();
    let builder = Builder::new(&tree, &config());
    let result = builder.build(None);
    assert_eq!(Doc::empty(), result);
    assert_eq!("", result.render(80));
}

/// Java: `formatter.TlaDocBuilderTest#testBuilderWithSimpleModule`
#[test]
fn test_builder_with_simple_module() {
    let output = format("---- MODULE SimpleTest ----\nVARIABLE x\n====\n");
    assert!(output.contains("---- MODULE SimpleTest ----"));
    assert!(output.contains("VARIABLE x"));
    assert!(output.contains("===="));
}

/// Java: `formatter.TlaDocBuilderTest#testBuilderWithMultipleVariables`
#[test]
fn test_builder_with_multiple_variables() {
    let output = format("---- MODULE MultiVar ----\nVARIABLES x, y, z\n====\n");
    assert!(output.contains("VARIABLES"));
    assert!(output.contains("x"));
    assert!(output.contains("y"));
    assert!(output.contains("z"));
}

/// Java: `formatter.TlaDocBuilderTest#testBuilderWithOperatorDefinition`
#[test]
fn test_builder_with_operator_definition() {
    let output = format(concat!(
        "---- MODULE OpTest ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE x\n",
        "Inc == x + 1\n",
        "====\n"
    ));
    assert!(output.contains("Inc =="));
    assert!(output.contains("x + 1"));
}

/// Java: `formatter.TlaDocBuilderTest#testBuilderWithExtends`
#[test]
fn test_builder_with_extends() {
    let output = format(concat!(
        "---- MODULE ExtendsTest ----\n",
        "EXTENDS Naturals, TLC\n",
        "VARIABLE counter\n",
        "====\n"
    ));
    assert!(output.contains("EXTENDS"));
    assert!(output.contains("Naturals"));
    assert!(output.contains("TLC"));
}

/// Java: `formatter.TlaDocBuilderTest#testBuilderConfigurationUsage`
#[test]
fn test_builder_configuration_usage() {
    let custom = FormatConfig::new(40, 2).unwrap();
    let tree = Tree::default();
    // Just verify builder can be created with different configs
    let _builder = Builder::new(&tree, &custom);
}

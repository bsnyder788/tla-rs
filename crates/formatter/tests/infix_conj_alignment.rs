//! Hand port of `test/formatter/InfixConjAlignmentTest.java`: infix `/\` and
//! `\/` must keep their tree shape (N_InfixExpr, not a bulleted list) after
//! formatting.
mod common;
use common::*;
use formatter::config::{FormatConfig, DEFAULT_INDENT_SIZE, DEFAULT_LINE_WIDTH};

fn assert_ast_preserved_width(spec: &str, line_width: i32) {
    let config = FormatConfig::new(line_width, DEFAULT_INDENT_SIZE).unwrap();
    let f = fmt(spec, &config);
    let output = f.output().to_string();
    let f2 = fmt(&output, &config);
    assert_ast_equals(&f.root, &f2.root);
}

fn assert_ast_preserved(spec: &str) {
    assert_ast_preserved_width(spec, DEFAULT_LINE_WIDTH);
}

/// Java: `formatter.InfixConjAlignmentTest#testConjListFollowedByImplication`
#[test]
fn test_conj_list_followed_by_implication() {
    let spec = concat!(
        "----- MODULE test -----\n",
        "CONSTANTS A, B, C, D, E, msgs\n",
        "Test == \\A m \\in msgs : /\\ A = B\n",
        "                        /\\ C = D\n",
        "                        => E\n",
        "===="
    );
    assert_ast_preserved(spec);
}

/// Java: `formatter.InfixConjAlignmentTest#testInfixConjDoesNotBecomeConjList`
#[test]
fn test_infix_conj_does_not_become_conj_list() {
    let spec = concat!(
        "----- MODULE test -----\n",
        "CONSTANTS VeryLongA, VeryLongB, VeryLongC\n",
        "Test == VeryLongA /\\ VeryLongB /\\ VeryLongC\n",
        "===="
    );
    assert_ast_preserved_width(spec, 40);
}

/// Java: `formatter.InfixConjAlignmentTest#testInfixDisjDoesNotBecomeDisjList`
#[test]
fn test_infix_disj_does_not_become_disj_list() {
    let spec = concat!(
        "----- MODULE test -----\n",
        "CONSTANTS VeryLongA, VeryLongB, VeryLongC\n",
        "Test == VeryLongA \\/ VeryLongB \\/ VeryLongC\n",
        "===="
    );
    assert_ast_preserved_width(spec, 40);
}

/// Java: `formatter.InfixConjAlignmentTest#testInfixConjInsideImplication`
#[test]
fn test_infix_conj_inside_implication() {
    let spec = concat!(
        "----- MODULE test -----\n",
        "CONSTANTS LongNameA, LongNameB, LongNameC, LongNameD\n",
        "Test == LongNameA /\\ LongNameB /\\ LongNameC => LongNameD\n",
        "===="
    );
    assert_ast_preserved_width(spec, 50);
}

/// Java: `formatter.InfixConjAlignmentTest#testChainedInfixConjDefaultWidth`
#[test]
fn test_chained_infix_conj_default_width() {
    let spec = concat!(
        "----- MODULE test -----\n",
        "CONSTANTS ReallyLongVariableNameAlpha, ReallyLongVariableNameBeta, ReallyLongVariableNameGamma\n",
        "Test == ReallyLongVariableNameAlpha /\\ ReallyLongVariableNameBeta /\\ ReallyLongVariableNameGamma\n",
        "===="
    );
    assert_ast_preserved(spec);
}

/// Java: `formatter.InfixConjAlignmentTest#testInfixDisjInQuantifierBody`
#[test]
fn test_infix_disj_in_quantifier_body() {
    let spec = concat!(
        "----- MODULE test -----\n",
        "CONSTANTS S\n",
        "VARIABLES x, y\n",
        "Test == \\A s \\in S: x[s] \\/ y[s] \\/ s # 0\n",
        "===="
    );
    assert_ast_preserved_width(spec, 35);
}

/// Java: `formatter.InfixConjAlignmentTest#testNestedInfixConjWithQuantifier`
#[test]
fn test_nested_infix_conj_with_quantifier() {
    let spec = concat!(
        "----- MODULE test -----\n",
        "CONSTANTS S, A, B, C, D, E\n",
        "Test == A\n",
        "         /\\ \\E s \\in S:\n",
        "              /\\ B\n",
        "              /\\ C\n",
        "              /\\ D\n",
        "         /\\ E\n",
        "===="
    );
    assert_ast_preserved(spec);
}

/// Java: `formatter.InfixConjAlignmentTest#testInfixConjWithNestedConjListKeepsFollowingOperandSeparate`
#[test]
fn test_infix_conj_with_nested_conj_list_keeps_following_operand_separate() {
    let spec = concat!(
        "----- MODULE test -----\n",
        "CONSTANTS S, A, B, C, D, E, F\n",
        "Test == /\\ A\n",
        "        /\\ B\n",
        "/\\ C\n",
        "/\\ \\E e \\in S:\n",
        "    /\\ D = e /\\ E = F\n",
        "===="
    );
    assert_ast_preserved_width(spec, 40);
}

/// Java: `formatter.InfixConjAlignmentTest#testNestedInfixDisjWithQuantifier`
#[test]
fn test_nested_infix_disj_with_quantifier() {
    let spec = concat!(
        "----- MODULE test -----\n",
        "CONSTANTS S, A, B, C, D, E\n",
        "Test == A\n",
        "         \\/ \\E s \\in S:\n",
        "              \\/ B\n",
        "              \\/ C\n",
        "         \\/ E\n",
        "===="
    );
    assert_ast_preserved(spec);
}

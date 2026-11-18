//! Hand port of `test/formatter/CommentsTest.java` (the Java assertions, via `common`, the port of
//! `test/formatter/Utils.java`).
mod common;
#[allow(unused_imports)]
use common::*;

/// Java: `formatter.CommentsTest#moduleLevelCommentBlock`
#[test]
fn module_level_comment_block() {
    let input = concat!(
        "---------- MODULE TowerOfHanoi -----\n",
        "EXTENDS Naturals\n",
        "\n",
        "(***************************************************************************)\n",
        "(* TRUE iff i is a power of two                                            *)\n",
        "(***************************************************************************)\n",
        "IsTwo(i) == i - 2 = 0\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE TowerOfHanoi -----\n",
        "EXTENDS Naturals\n",
        "\n",
        "(***************************************************************************)\n",
        "(* TRUE iff i is a power of two                                            *)\n",
        "(***************************************************************************)\n",
        "IsTwo(i) == i - 2 = 0\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#moduleLevelCommentInline`
#[test]
fn module_level_comment_inline() {
    let input = concat!(
        "---------- MODULE TowerOfHanoi -----\n",
        "EXTENDS Naturals\n",
        "\n",
        "\\* TRUE iff i is a power of two\n",
        "IsTwo(i) == i - 2 = 0\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE TowerOfHanoi -----\n",
        "EXTENDS Naturals\n",
        "\n",
        "\\* TRUE iff i is a power of two\n",
        "IsTwo(i) == i - 2 = 0\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#variablesWithInlineComments`
#[test]
fn variables_with_inline_comments() {
    // This tests that inline comments on multi-line VARIABLES declarations are preserved.
    // In SANY's AST, inline comments after a token are stored as pre-comments of the NEXT token.
    // So "clock, \* local clock" has the comment stored as pre-comment of "req".
    // The trailing comment after the last variable is attached to the next declaration.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "VARIABLES\n",
        "  clock,    \\* local clock\n",
        "  req       \\* requests\n",
        "\n",
        "Init == TRUE\n",
        "====",
    );
    // The formatted output preserves comments, but trailing comment moves to next line
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "VARIABLES\n",
        "  clock,    \\* local clock\n",
        "  req\n",
        "\\* requests\n",
        "Init == TRUE\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#variablesWithMultiLineBlockComments`
#[test]
fn variables_with_multi_line_block_comments() {
    // This tests that multi-line block comments following VARIABLES declarations
    // are preserved correctly, not joined on a single line with commas between them.
    // This is a bug that was causing parse errors in specifications/Prisoners/Prisoners.tla
    let input = concat!(
        "---------- MODULE Test -----\n",
        "VARIABLES\n",
        "  switchAUp,\n",
        "  switchBUp,\n",
        "    (***********************************************************************)\n",
        "    (* The states of the two switches, represented by boolean-valued       *)\n",
        "    (* variables.                                                          *)\n",
        "    (***********************************************************************)\n",
        "  count\n",
        "\n",
        "Init == TRUE\n",
        "====",
    );
    // Block comments should be on separate lines, not joined with commas
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "VARIABLES\n",
        "  switchAUp,\n",
        "  switchBUp,\n",
        "    (***********************************************************************)\n",
        "    (* The states of the two switches, represented by boolean-valued       *)\n",
        "    (* variables.                                                          *)\n",
        "    (***********************************************************************)\n",
        "  count\n",
        "\n",
        "Init == TRUE\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#commentsPreserveTrailingWhitespace`
#[test]
fn comments_preserve_trailing_whitespace() {
    // Trailing whitespace in comments should be preserved because SANY's AST
    // preserves it, and stripping it changes semantic equality.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "EXTENDS Naturals\n",
        "\n",
        "\\* Comment with trailing space \n",
        "IsTwo(i) == i - 2 = 0\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "EXTENDS Naturals\n",
        "\n",
        "\\* Comment with trailing space \n",
        "IsTwo(i) == i - 2 = 0\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#constantsWithInlineComments`
#[test]
fn constants_with_inline_comments() {
    // This tests that inline comments on multi-line CONSTANT declarations are preserved.
    // Similar to VARIABLES, SANY stores inline comments as pre-comments of the NEXT token.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "CONSTANT Jug,      \\* The set of all jugs.\n",
        "         Capacity, \\* Capacity of each jug.\n",
        "         Goal      \\* The goal amount.\n",
        "\n",
        "Init == TRUE\n",
        "====",
    );
    // The formatted output preserves comments. The trailing comment moves to the next line.
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "CONSTANT Jug,    \\* The set of all jugs.\n",
        "         Capacity,    \\* Capacity of each jug.\n",
        "         Goal\n",
        "\\* The goal amount.\n",
        "Init == TRUE\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#constantsWithOperatorParameters`
#[test]
fn constants_with_operator_parameters() {
    // This tests that CONSTANT declarations with operator parameters like Op(_,_)
    // preserve their parameters when formatted with comments.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "CONSTANTS\n",
        "    Hash,                   \\* Comment 1\n",
        "    CalculateHash(_,_,_),   \\* Comment 2\n",
        "    Other                   \\* Comment 3\n",
        "\n",
        "ASSUME TRUE\n",
        "====",
    );
    // The operator parameters should be preserved
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "CONSTANTS Hash,    \\* Comment 1\n",
        "         CalculateHash(_,_,_),    \\* Comment 2\n",
        "         Other\n",
        "\\* Comment 3\n",
        "ASSUME TRUE\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#localInstanceWithBlockComment`
#[test]
fn local_instance_with_block_comment() {
    // This tests that block comments before LOCAL INSTANCE declarations are preserved.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "(* Block comment *)\n",
        "LOCAL INSTANCE Naturals\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "(* Block comment *)\n",
        "LOCAL INSTANCE Naturals\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#commentsRespectProperIndentationContext`
#[test]
fn comments_respect_proper_indentation_context() {
    let input = concat!(
        "---------- MODULE TestModule -----\n",
        "EXTENDS Naturals\n",
        "\n",
        "Foo == \n",
        "  LET \n",
        "    (* This comment should be indented to match the LET context *)\n",
        "    (* Even if the original has extra indentation *)\n",
        "    x == 1\n",
        "  IN x + 1\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE TestModule -----\n",
        "EXTENDS Naturals\n",
        "\n",
        "Foo == LET (* This comment should be indented to match the LET context *)\n",
        "           (* Even if the original has extra indentation *)\n",
        "           x == 1 IN x + 1\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#variablesWithCommentBeforeFirstVariable`
#[test]
fn variables_with_comment_before_first_variable() {
    // This tests that a comment BEFORE the first variable is preserved.
    // The comment appears as preComment on the first variable node.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "VARIABLES\n",
        "    \\* type annotation\n",
        "    x\n",
        "\n",
        "Init == TRUE\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "VARIABLES\n",
        "    \\* type annotation\n",
        "  x\n",
        "\n",
        "Init == TRUE\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#tupleWithCommentOnClosingBracket`
#[test]
fn tuple_with_comment_on_closing_bracket() {
    // Comment after last element before >> is attached as preComment to >> bracket.
    // The formatter must preserve it.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "Foo == <<1, 2, 3 \\* trailing comment\n",
        ">>\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "Foo == << 1, 2, 3 \\* trailing comment\n",
        "  >>\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#tupleWithPrecedingComments`
#[test]
fn tuple_with_preceding_comments() {
    // This tests that line comments before a tuple expression are preserved.
    // The comments are attached to the opening << bracket in SANY's AST.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "Foo ==\n",
        "\\* Comment before tuple\n",
        "<<1, 2>>\n",
        "====",
    );
    // Comment is preserved but formatting puts it inline after ==
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "Foo == \\* Comment before tuple\n",
        "  << 1, 2 >>\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#constantsWithCommaFirstComments`
#[test]
fn constants_with_comma_first_comments() {
    // In comma-first style, inline comments after a constant end up as preComments
    // on the comma node (not the next constant). Comma-first formatting is preserved
    // so that SANY re-attaches comments to the same AST nodes.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "CONSTANTS\n",
        "    N \\* comment on N\n",
        ",   R \\* comment on R\n",
        ",   M\n",
        "\n",
        "Init == TRUE\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "CONSTANTS\n",
        "    N    \\* comment on N\n",
        ",   R    \\* comment on R\n",
        ",   M\n",
        "\n",
        "Init == TRUE\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#recordConstructorWithCommentOnComma`
#[test]
fn record_constructor_with_comment_on_comma() {
    let input = concat!(
        "---- MODULE Test ----\n",
        "Foo == [ a |-> 1\n",
        "  \\* comment on comma\n",
        "  , b |-> 2 ]\n",
        "====",
    );
    let formatter = fmt_default(input);
    let formatted = formatter.output();
    assert!(
        formatted.contains("\\* comment on comma"),
        "Comment on comma in record constructor should be preserved. Got:\n{}",
        formatted
    );
    // Verify semantic preservation: AST of formatted output matches original
    let reformatter = fmt_default(formatted);
    assert_ast_equals(&formatter.root, &reformatter.root);
}

/// Java: `formatter.CommentsTest#infixConjunctionWithComments`
#[test]
fn infix_conjunction_with_comments() {
    let input = concat!(
        "---- MODULE Test ----\n",
        "EXTENDS Naturals\n",
        "VARIABLES a, b, c\n",
        "Op == /\\ a = 1 \\* comment1\n",
        "        /\\ b = 2 \\* comment2\n",
        "        /\\ c = 3\n",
        "====",
    );
    let formatter = fmt_default(input);
    let formatted = formatter.output();
    assert!(
        formatted.contains("\\* comment1"),
        "Comment on infix conjunction should be preserved. Got:\n{}",
        formatted
    );
    assert!(
        formatted.contains("\\* comment2"),
        "Comment on infix conjunction should be preserved. Got:\n{}",
        formatted
    );
    // Verify semantic preservation: AST of formatted output matches original
    let reformatter = fmt_default(formatted);
    assert_ast_equals(&formatter.root, &reformatter.root);
}

/// Java: `formatter.CommentsTest#recordConstructorBracketWithPreComment`
#[test]
fn record_constructor_bracket_with_pre_comment() {
    let input = concat!(
        "---- MODULE Test ----\n",
        "Foo == { \\* comment on bracket\n",
        "    [a |-> 1, b |-> 2] }\n",
        "====",
    );
    let formatter = fmt_default(input);
    let formatted = formatter.output();
    assert!(
        formatted.contains("\\* comment on bracket"),
        "Comment on record constructor bracket should be preserved. Got:\n{}",
        formatted
    );
    // Verify semantic preservation: AST of formatted output matches original
    let reformatter = fmt_default(formatted);
    assert_ast_equals(&formatter.root, &reformatter.root);
}

/// Java: `formatter.CommentsTest#setEnumerateClosingBraceWithPreComment`
#[test]
fn set_enumerate_closing_brace_with_pre_comment() {
    let input = concat!(
        "---- MODULE Test ----\n",
        "Foo == { 1, 2 \\* comment on brace\n",
        "       }\n",
        "====",
    );
    let formatter = fmt_default(input);
    let formatted = formatter.output();
    assert!(
        formatted.contains("\\* comment on brace"),
        "Comment on closing brace should be preserved. Got:\n{}",
        formatted
    );
    // Verify semantic preservation: AST of formatted output matches original
    let reformatter = fmt_default(formatted);
    assert_ast_equals(&formatter.root, &reformatter.root);
}

/// Java: `formatter.CommentsTest#parenExprClosingParenWithPreComment`
#[test]
fn paren_expr_closing_paren_with_pre_comment() {
    let input = concat!(
        "---- MODULE Test ----\n",
        "EXTENDS Naturals\n",
        "VARIABLE x\n",
        "Foo == ( x = 1 \\* comment on paren\n",
        "       )\n",
        "====",
    );
    let formatter = fmt_default(input);
    let formatted = formatter.output();
    assert!(
        formatted.contains("\\* comment on paren"),
        "Comment on closing paren should be preserved. Got:\n{}",
        formatted
    );
    // Verify semantic preservation: AST of formatted output matches original
    let reformatter = fmt_default(formatted);
    assert_ast_equals(&formatter.root, &reformatter.root);
}

/// Java: `formatter.CommentsTest#modulePrefixWithPreComments`
#[test]
fn module_prefix_with_pre_comments() {
    let input = concat!(
        "---- MODULE Test ----\n",
        "LOCAL N == INSTANCE Naturals\n",
        "Op ==\n",
        "  \\* comment on module ref\n",
        "  N!Nat\n",
        "====",
    );
    let formatter = fmt_default(input);
    let formatted = formatter.output();
    assert!(
        formatted.contains("\\* comment on module ref"),
        "Comment on module prefix reference should be preserved. Got:\n{}",
        formatted
    );
    // Verify semantic preservation: AST of formatted output matches original
    let reformatter = fmt_default(formatted);
    assert_ast_equals(&formatter.root, &reformatter.root);
}

/// Java: `formatter.CommentsTest#constantsWithCommentBeforeFirstConstant`
#[test]
fn constants_with_comment_before_first_constant() {
    // This tests that a comment BEFORE the first constant is preserved.
    // The comment appears as preComment on the constant node.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "CONSTANTS\n",
        "    \\* Number of philosophers\n",
        "    NP\n",
        "\n",
        "ASSUME TRUE\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "CONSTANTS\n",
        "    \\* Number of philosophers\n",
        "    NP\n",
        "\n",
        "ASSUME TRUE\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.CommentsTest#blockCommentIndentationPreservedInPlusCal`
#[test]
fn block_comment_indentation_preserved_in_plus_cal() {
    let input = concat!(
        "---- MODULE Spec ----\n",
        "EXTENDS Naturals\n",
        "(**************************************************************************\n",
        "  algorithm Alg {\n",
        "    variable x = 0;\n",
        "  \n",
        "    (*********************************************************************)\n",
        "    (* Indented block comment with 4 spaces                              *)\n",
        "    (*********************************************************************)\n",
        "    macro Foo() { x := x + 1 }\n",
        "  }\n",
        "  \n",
        "  Below is the TLA+ translation.\n",
        "  **************************************************************************)\n",
        "\\* BEGIN TRANSLATION\n",
        "VARIABLES x\n",
        "\n",
        "Init == x = 0\n",
        "Next == x' = x + 1\n",
        "\\* END TRANSLATION\n",
        "====",
    );
    let formatter = fmt_default(input);
    let formatted = formatter.output();
    let reformatter = fmt_default(formatted);
    assert_ast_equals(&formatter.root, &reformatter.root);
}

//! Hand port of `test/formatter/BlockCommentFormattingTest.java` (the Java assertions, via `common`, the port of
//! `test/formatter/Utils.java`).
mod common;
#[allow(unused_imports)]
use common::*;

/// Java: `formatter.BlockCommentFormattingTest#simpleInlineBlockComment`
#[test]
fn simple_inline_block_comment() {
    // Single-line block comments should preserve their formatting.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "(* Simple block comment *)\n",
        "Init == TRUE\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "(* Simple block comment *)\n",
        "Init == TRUE\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

/// Java: `formatter.BlockCommentFormattingTest#nestedBlockComments`
#[test]
fn nested_block_comments() {
    // SANY splits multi-line block comments at nested (* markers.
    // The formatter must reassemble them correctly without inserting
    // extra newlines between the pieces.
    let input = concat!(
        "---------- MODULE Test -----\n",
        "(* outer block with\n",
        "(* inner single-line comment *)\n",
        "more content *)\n",
        "Init == TRUE\n",
        "====",
    );
    let expected = concat!(
        "---------- MODULE Test -----\n",
        "(* outer block with\n",
        "(* inner single-line comment *)\n",
        "more content *)\n",
        "Init == TRUE\n",
        "====",
    );
    assert_spec_equals(&expected, &input);
}

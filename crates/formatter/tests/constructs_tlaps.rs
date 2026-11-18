//! Hand port of `test/formatter/constructs/impl/ProofConstructTest.java` and `PickStepConstructTest.java` (they EXTEND TLAPS: `TLA_LIBRARY` is pointed at test-model/VoteProof, which has TLAPS.tla) (the Java assertions, via `common`, the port of
//! `test/formatter/Utils.java`).
mod common;
#[allow(unused_imports)]
use common::*;

/// Java runs these tests only when TLAPS is on the library path
/// (`-DTLA-Library`); here the library path is test-model/VoteProof, which
/// contains TLAPS.tla.
fn tlaps() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| std::env::set_var("TLA_LIBRARY", tlaps_library()));
}

/// `formatter.constructs.impl.ProofConstructTest`
mod proof_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.ProofConstructTest#testSimpleProof`
    #[test]
    fn test_simple_proof() {
        tlaps();
        let s = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>1. x = x OBVIOUS\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testNestedProofSteps`
    #[test]
    fn test_nested_proof_steps() {
        tlaps();
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>1. x = x\n",
            "  <2>1. x = x\n",
            "    OBVIOUS\n",
            "  <2>. QED BY <2>1\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>1. x = x\n",
            "  <2>1. x = x OBVIOUS\n",
            "  <2>. QED BY <2>1\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testProofWithBY`
    #[test]
    fn test_proof_with_by() {
        tlaps();
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x OBVIOUS\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "OBVIOUS\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testBlockCommentBeforeBY`
    #[test]
    fn test_block_comment_before_by() {
        tlaps();
        // Pattern from ReachabilityProofs.tla: block comment before BY keyword
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>1. x = x\n",
            "  (**************)\n",
            "  (* A comment. *)\n",
            "  (**************)\n",
            "  OBVIOUS\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        assert_unchanged(&input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testLineCommentBeforeBY`
    #[test]
    fn test_line_comment_before_by() {
        tlaps();
        // Line comment before BY keyword in proof step
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>1. x = x\n",
            "  \\* This step is obvious.\n",
            "  OBVIOUS\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        assert_unchanged(&input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testBlockCommentBeforeOBVIOUS`
    #[test]
    fn test_block_comment_before_obvious() {
        tlaps();
        // Block comment before OBVIOUS keyword in proof step
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>1. x = x\n",
            "  (* This is trivial. *)\n",
            "  OBVIOUS\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        assert_unchanged(&input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testLineCommentBeforeBYWithRef`
    #[test]
    fn test_line_comment_before_by_with_ref() {
        tlaps();
        // Line comment before BY <ref> in terminal proof
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>1. x = x OBVIOUS\n",
            "<1>. QED\n",
            "  \\* Use the step above.\n",
            "  BY <1>1\n",
            "====",
        );
        assert_unchanged(&input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testCommentInNestedProofBeforeBY`
    #[test]
    fn test_comment_in_nested_proof_before_by() {
        tlaps();
        // Comment before BY/OBVIOUS in nested proof steps (multiple levels)
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>1. x = x\n",
            "  <2>1. x = x\n",
            "    \\* Nested proof comment.\n",
            "    OBVIOUS\n",
            "  <2>. QED\n",
            "    \\* QED is simple.\n",
            "    BY <2>1\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        assert_unchanged(&input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testProofWithSuffices`
    #[test]
    fn test_proof_with_suffices() {
        tlaps();
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "CONSTANT S\n",
            "THEOREM S = S\n",
            "<1>. SUFFICES ASSUME S = S\n",
            "             PROVE S = S\n",
            "  OBVIOUS\n",
            "<1>. QED\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "CONSTANT S\n",
            "THEOREM S = S\n",
            "<1>. SUFFICES ASSUME S = S PROVE S = S OBVIOUS\n",
            "<1>. QED\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testDefineWithMultipleDefinitions`
    #[test]
    fn test_define_with_multiple_definitions() {
        tlaps();
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>. DEFINE P == x = x\n",
            "            Q == x # x\n",
            "<1>1. P OBVIOUS\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>. DEFINE P == x = x\n",
            "         Q == x # x\n",
            "<1>1. P OBVIOUS\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testDefineWithSingleDefinition`
    #[test]
    fn test_define_with_single_definition() {
        tlaps();
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1>. DEFINE P == x = x\n",
            "<1>1. P OBVIOUS\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        assert_unchanged(&input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testAssumeProveInLemma`
    #[test]
    fn test_assume_prove_in_lemma() {
        tlaps();
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "CONSTANT S\n",
            "LEMMA Test ==\n",
            "  ASSUME NEW f \\in S\n",
            "  PROVE f = f\n",
            "PROOF OMITTED\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "CONSTANT S\n",
            "LEMMA Test == ASSUME NEW f \\in S PROVE f = f\n",
            "PROOF OMITTED\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testAssumeProveWithMultipleAssumptions`
    #[test]
    fn test_assume_prove_with_multiple_assumptions() {
        tlaps();
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "CONSTANT S\n",
            "LEMMA Test ==\n",
            "  ASSUME NEW f \\in S,\n",
            "         NEW g \\in S\n",
            "  PROVE f = g\n",
            "PROOF OMITTED\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "CONSTANT S\n",
            "LEMMA Test == ASSUME NEW f \\in S , NEW g \\in S PROVE f = g\n",
            "PROOF OMITTED\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testAssumeProveWrapsWhenLong`
    #[test]
    fn test_assume_prove_wraps_when_long() {
        tlaps();
        // When the ASSUME/PROVE is too long, it should wrap
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "CONSTANT SomeLongVariableName\n",
            "LEMMA Test ==\n",
            "  ASSUME NEW f \\in SomeLongVariableName,\n",
            "         NEW g \\in SomeLongVariableName,\n",
            "         NEW h \\in SomeLongVariableName\n",
            "  PROVE f = g\n",
            "PROOF OMITTED\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "CONSTANT SomeLongVariableName\n",
            "LEMMA Test ==\n",
            "  ASSUME NEW f \\in SomeLongVariableName , NEW g \\in SomeLongVariableName , NEW h \\in SomeLongVariableName\n",
            "  PROVE f = g\n",
            "PROOF OMITTED\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.ProofConstructTest#testImplicitDefineNoKeyword`
    #[test]
    fn test_implicit_define_no_keyword() {
        tlaps();
        // Implicit DEFINE step (no DEFINE keyword): <1> P(b) == expr
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS\n",
            "VARIABLE x\n",
            "THEOREM x = x\n",
            "<1> P == x = x\n",
            "<1>1. P OBVIOUS\n",
            "<1>. QED BY <1>1\n",
            "====",
        );
        assert_unchanged(&input);
    }
}

/// `formatter.constructs.impl.PickStepConstructTest`
mod pick_step_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.PickStepConstructTest#testPickWithConjunctionList`
    #[test]
    fn test_pick_with_conjunction_list() {
        tlaps();
        // PICK with conjunction list body must remain parseable
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS, Naturals\n",
            "THEOREM Test == TRUE\n",
            "<1>1. PICK v \\in {1, 2} :\n",
            "         /\\ v > 0\n",
            "         /\\ v < 3\n",
            "  OBVIOUS\n",
            "<1>2. QED OBVIOUS\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS, Naturals\n",
            "THEOREM Test == TRUE\n",
            "<1>1. PICK v \\in { 1, 2 } :\n",
            "  /\\ v > 0\n",
            "  /\\ v < 3\n",
            "  OBVIOUS\n",
            "<1>2. QED OBVIOUS\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.PickStepConstructTest#testPickSimpleBody`
    #[test]
    fn test_pick_simple_body() {
        tlaps();
        // PICK with a simple (non-conjunction) body can stay on same line
        let input = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS, Naturals\n",
            "THEOREM Test == TRUE\n",
            "<1>1. PICK v \\in {1, 2} : v > 0\n",
            "  OBVIOUS\n",
            "<1>2. QED OBVIOUS\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS TLAPS, Naturals\n",
            "THEOREM Test == TRUE\n",
            "<1>1. PICK v \\in { 1, 2 } : v > 0 OBVIOUS\n",
            "<1>2. QED OBVIOUS\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }
}

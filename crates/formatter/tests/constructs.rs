//! Hand port of the tests of `test/formatter/constructs/impl` (one module per Java class; the TLAPS-dependent `ProofConstructTest` and `PickStepConstructTest` are in `constructs_tlaps.rs`) (the Java assertions, via `common`, the port of
//! `test/formatter/Utils.java`).
mod common;
#[allow(unused_imports)]
use common::*;

/// `formatter.constructs.impl.AssumptionConstructTest`
mod assumption_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.AssumptionConstructTest#testNamedAssumeWithNPrefix`
    #[test]
    fn test_named_assume_with_n_prefix() {
        // Identifiers starting with N_ must not be dropped by buildGeneric
        let s = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS Naturals\n",
            "CONSTANT N\n",
            "ASSUME N_Assumption == N \\in Nat\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.AssumptionConstructTest#testNamedAssume`
    #[test]
    fn test_named_assume() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS Naturals\n",
            "CONSTANT N\n",
            "ASSUME Foo == N \\in Nat\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.AssumptionConstructTest#testSimpleAssume`
    #[test]
    fn test_simple_assume() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS Naturals\n",
            "CONSTANT N\n",
            "ASSUME N \\in Nat\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.AssumptionConstructTest#testNamedAssumeWithNPrefixVariant`
    #[test]
    fn test_named_assume_with_n_prefix_variant() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS Naturals\n",
            "CONSTANT X\n",
            "ASSUME N_Positive == X > 0\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.AssumptionConstructTest#testConstantWithNPrefix`
    #[test]
    fn test_constant_with_n_prefix() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS Naturals\n",
            "CONSTANT N_Value\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.AssumptionConstructTest#testMultipleConstantsWithNPrefix`
    #[test]
    fn test_multiple_constants_with_n_prefix() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS Naturals\n",
            "CONSTANTS N_First, N_Second, Normal\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.AssumptionConstructTest#testVariableWithNPrefix`
    #[test]
    fn test_variable_with_n_prefix() {
        let s = concat!("----- MODULE Test -----\n", "VARIABLE N_State\n", "====",);
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.AssumptionConstructTest#testOperatorWithNPrefix`
    #[test]
    fn test_operator_with_n_prefix() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS Naturals\n",
            "N_Op(x) == x + 1\n",
            "====",
        );
        assert_unchanged(&s);
    }
}

/// `formatter.constructs.impl.BoundedQuantConstructTest`
mod bounded_quant_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.BoundedQuantConstructTest#testBoundQuantCompact`
    #[test]
    fn test_bound_quant_compact() {
        let s = concat!(
            "----- MODULE Times -----\n",
            "CONSTANTS A, B\n",
            "AVeryLongName == A \\X B\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.BoundedQuantConstructTest#testBoundQuantWrapped`
    #[test]
    fn test_bound_quant_wrapped() {
        let t = "ALongLineName == AVeryLongConstName \\X BVeryLongConstName";
        let s = [
            "----- MODULE Times -----\n",
            "CONSTANTS AVeryLongConstName, BVeryLongConstName\n",
            &*t,
            "\n",
            "====",
        ]
        .concat();
        let expected = concat!(
            "----- MODULE Times -----\n",
            "CONSTANTS AVeryLongConstName, BVeryLongConstName\n",
            "ALongLineName ==\n",
            "  AVeryLongConstName \\X\n",
            "    BVeryLongConstName\n",
            "====",
        );
        assert_spec_equals_width(&expected, &s, (t.len() as i32) / 2);
    }

    /// Java: `formatter.constructs.impl.BoundedQuantConstructTest#testBoundQuantLong`
    #[test]
    fn test_bound_quant_long() {
        let spec = concat!(
            "----- MODULE Spec -----\n",
            "EXTENDS Naturals, Sequences\n",
            "CONSTANT max\n",
            "S == \\A a \\in 1..max: \\E b \\in 1..max: a < b \n",
            "====\n",
        );
        let expected = concat!(
            "----- MODULE Spec -----\n",
            "EXTENDS Naturals, Sequences\n",
            "CONSTANT max\n",
            "S == \\A a \\in 1 .. max: \\E b \\in 1 .. max: a < b\n",
            "====\n",
        );
        assert_spec_equals(&expected, &spec);
    }
}

/// `formatter.constructs.impl.ExceptSpecConstructTest`
mod except_spec_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.ExceptSpecConstructTest#testSimpleExcept`
    #[test]
    fn test_simple_except() {
        let s = concat!(
            "----- MODULE ExceptTest -----\n",
            "VARIABLE x\n",
            "Test == x' = [x EXCEPT ![1] = 2]\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.ExceptSpecConstructTest#testChainedExceptComponents`
    #[test]
    fn test_chained_except_components() {
        // Regression test for bug where chained EXCEPT components (e.g., ![r].smoking)
        // would lose the value (FALSE) because ExceptSpecConstruct assumed exactly 4 children.
        let s = concat!(
            "----- MODULE ExceptChained -----\n",
            "VARIABLE smokers, r\n",
            "Test == smokers' = [smokers EXCEPT ![r].smoking = FALSE]\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.ExceptSpecConstructTest#testTripleChainedExceptComponents`
    #[test]
    fn test_triple_chained_except_components() {
        // Test three chained components: ![a][b].c
        let s = concat!(
            "----- MODULE ExceptTriple -----\n",
            "VARIABLE f, a, b\n",
            "Test == f' = [f EXCEPT ![a][b].c = TRUE]\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.ExceptSpecConstructTest#testExceptWithAt`
    #[test]
    fn test_except_with_at() {
        // Test EXCEPT with @ (reference to current value)
        let s = concat!(
            "----- MODULE ExceptAt -----\n",
            "EXTENDS Naturals\n",
            "VARIABLE x\n",
            "Test == x' = [x EXCEPT ![1] = @ + 1]\n",
            "====",
        );
        assert_unchanged(&s);
    }
}

/// `formatter.constructs.impl.ExtendsConstructTest`
mod extends_construct_test {
    use super::*;

    /// `assumeTlapsAvailable()`: these tests need the tlapm library
    /// (TLAPS, SequenceTheorems, FiniteSetTheorems) on `TLA_LIBRARY` and are
    /// skipped otherwise, like in Java.
    fn assume_tlaps_available() -> bool {
        if !tla_library_set() {
            eprintln!(
                "Skipping: TLAPS not available (set TLA_LIBRARY=... to include tlapm/library)"
            );
            return false;
        }
        true
    }

    /// Module names after EXTENDS should indent at ~8 chars ("EXTENDS "), not
    /// at the rendered length of any preComments on the EXTENDS keyword.
    fn assert_no_excessive_indentation(output: &str) {
        for line in output.split('\n') {
            let len = formatter::doc::jlen(line);
            assert!(
                len <= 90,
                "Line has excessive indentation ({} chars): {}",
                len,
                line.chars().take(80).collect::<String>()
            );
        }
    }

    /// Java: `formatter.constructs.impl.ExtendsConstructTest#testExtendsWithCommentsOnMultipleModules`
    #[test]
    fn test_extends_with_comments_on_multiple_modules() {
        // Comments after non-last EXTENDS modules are preserved as pre-comments
        // on the following module node. The comment after the last module goes to the
        // next construct keyword (VARIABLE), which is handled by that construct.
        let spec = concat!(
            "---- MODULE TestExtendsComments ----\n",
            "EXTENDS Naturals,\n",
            "        TLC,\n",
            "        Sequences, \\* Trace operator\n",
            "        FiniteSets\n",
            "VARIABLE x\n",
            "====\n",
        );
        assert_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.ExtendsConstructTest#testExtendsWithCommentOnEveryNonLastModule`
    #[test]
    fn test_extends_with_comment_on_every_non_last_module() {
        let spec = concat!(
            "---- MODULE TestExtendsAllComments ----\n",
            "EXTENDS Naturals, \\* basic math\n",
            "        Sequences, \\* sequence ops\n",
            "        FiniteSets\n",
            "VARIABLE x\n",
            "====\n",
        );
        assert_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.ExtendsConstructTest#testExtendsWithCommentsOnAllNonLastModulesFour`
    #[test]
    fn test_extends_with_comments_on_all_non_last_modules_four() {
        let spec = concat!(
            "---- MODULE TestExtendsFourComments ----\n",
            "EXTENDS Naturals, \\* basic math\n",
            "        Sequences, \\* sequence ops\n",
            "        FiniteSets, \\* finite set ops\n",
            "        TLC\n",
            "VARIABLE x\n",
            "====\n",
        );
        assert_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.ExtendsConstructTest#testExtendsWithBlockCommentOnModule`
    #[test]
    fn test_extends_with_block_comment_on_module() {
        let spec = concat!(
            "---- MODULE TestExtendsBlockComment ----\n",
            "EXTENDS Naturals,\n",
            "        (* utility module *)\n",
            "        TLC\n",
            "VARIABLE x\n",
            "====\n",
        );
        assert_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.ExtendsConstructTest#testExtendsWithPreCommentAndManyModulesExceedingLineWidth`
    #[test]
    #[ignore = "needs the tlapm library (TLAPS, SequenceTheorems, FiniteSetTheorems) on TLA_LIBRARY; Java skips it without -DTLA-Library"]
    fn test_extends_with_pre_comment_and_many_modules_exceeding_line_width() {
        if !assume_tlaps_available() {
            return;
        }
        // Quicksort.tla pattern: block comment before EXTENDS + >3 modules + line > 80 chars.
        // The preComment on the EXTENDS keyword inflated prefix.render().length() causing
        // massive indentation when SMART_BREAK triggered line wrapping.
        let spec = concat!(
            "---- MODULE TestExtendsPreComment ----\n",
            "(***********************************************)\n",
            "(* A block comment before EXTENDS.             *)\n",
            "(***********************************************)\n",
            "EXTENDS Integers, Sequences, FiniteSets, TLAPS, SequenceTheorems, FiniteSetTheorems\n",
            "VARIABLE x\n",
            "====\n",
        );
        let f = fmt_default(spec);
        let out = f.output();
        assert!(
            out.contains("EXTENDS"),
            "EXTENDS keyword not found in output:\n{}",
            out
        );
        assert_no_excessive_indentation(out);
    }

    /// Java: `formatter.constructs.impl.ExtendsConstructTest#testExtendsWithLineCommentAndManyModulesExceedingLineWidth`
    #[test]
    #[ignore = "needs the tlapm library (TLAPS, SequenceTheorems, FiniteSetTheorems) on TLA_LIBRARY; Java skips it without -DTLA-Library"]
    fn test_extends_with_line_comment_and_many_modules_exceeding_line_width() {
        if !assume_tlaps_available() {
            return;
        }
        // Same bug with a line comment instead of block comment before EXTENDS
        let spec = concat!(
            "---- MODULE TestExtendsLineComment ----\n",
            "\\* A line comment before EXTENDS that is long enough to trigger the bug\n",
            "EXTENDS Integers, Sequences, FiniteSets, TLAPS, SequenceTheorems, FiniteSetTheorems\n",
            "VARIABLE x\n",
            "====\n",
        );
        let f = fmt_default(spec);
        let out = f.output();
        assert_no_excessive_indentation(out);
    }

    /// Java: `formatter.constructs.impl.ExtendsConstructTest#testExtendsWithMultiplePreCommentsAndManyModules`
    #[test]
    #[ignore = "needs the tlapm library (TLAPS, SequenceTheorems, FiniteSetTheorems) on TLA_LIBRARY; Java skips it without -DTLA-Library"]
    fn test_extends_with_multiple_pre_comments_and_many_modules() {
        if !assume_tlaps_available() {
            return;
        }
        // Multiple comments before EXTENDS
        let spec = concat!(
            "---- MODULE TestExtendsMultiPreComments ----\n",
            "\\* First comment explaining the module purpose\n",
            "\\* Second comment with additional details about the specification\n",
            "(* Block comment with even more context *)\n",
            "EXTENDS Integers, Sequences, FiniteSets, TLAPS, SequenceTheorems, FiniteSetTheorems\n",
            "VARIABLE x\n",
            "====\n",
        );
        let f = fmt_default(spec);
        let out = f.output();
        assert_no_excessive_indentation(out);
    }

    /// Java: `formatter.constructs.impl.ExtendsConstructTest#testExtendsWithLargePreCommentPreservesSemantics`
    #[test]
    #[ignore = "needs the tlapm library (TLAPS, SequenceTheorems, FiniteSetTheorems) on TLA_LIBRARY; Java skips it without -DTLA-Library"]
    fn test_extends_with_large_pre_comment_preserves_semantics() {
        if !assume_tlaps_available() {
            return;
        }
        // The formatted output must still be valid TLA+ (parseable by SANY)
        let spec = concat!(
            "---- MODULE TestExtendsSemantic ----\n",
            "(***********************************************)\n",
            "(* Large block comment with many lines.        *)\n",
            "(* More text to make the prefix large.         *)\n",
            "(* Even more text for good measure.            *)\n",
            "(***********************************************)\n",
            "EXTENDS Integers, Sequences, FiniteSets, TLAPS, SequenceTheorems, FiniteSetTheorems\n",
            "VARIABLE x\n",
            "====\n",
        );
        let f1 = fmt_default(spec);
        let out1 = f1.output().to_string();
        assert_no_excessive_indentation(&out1);
        // Must be parseable (no exception)
        let f2 = fmt_default(&out1);
        let out2 = f2.output();
        // Must be idempotent
        assert_eq!(out1, out2, "Formatter should be idempotent");
    }
}

/// `formatter.constructs.impl.FairnessExprConstructTest`
mod fairness_expr_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.FairnessExprConstructTest#testSimpleWF`
    #[test]
    fn test_simple_wf() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x\n",
            "op == WF_x(x' = x)\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.FairnessExprConstructTest#testWFWithConjunctionBreaksToNewLine`
    #[test]
    fn test_wf_with_conjunction_breaks_to_new_line() {
        // When the action inside WF_() is a conjunction list that doesn't fit
        // on one line, the /\ items should be properly aligned.
        // This was causing SANY parse errors in InnerSerial.tla.
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x, y\n",
            "op ==\n",
            "  WF_x(\n",
            "    /\\ x' = x\n",
            "    /\\ y' = y\n",
            "    /\\ x' = y \\/ y' = x)\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x, y\n",
            "op == WF_x(/\\ x' = x\n",
            "           /\\ y' = y\n",
            "           /\\ x' = y \\/ y' = x)\n",
            "====",
        );
        assert_spec_equals(&expected, &s);
    }

    /// Java: `formatter.constructs.impl.FairnessExprConstructTest#testSFWithConjunctionBreaksToNewLine`
    #[test]
    fn test_sf_with_conjunction_breaks_to_new_line() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x, y\n",
            "op ==\n",
            "  SF_x(\n",
            "    /\\ x' = x\n",
            "    /\\ y' = y)\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x, y\n",
            "op == SF_x(/\\ x' = x\n",
            "           /\\ y' = y)\n",
            "====",
        );
        assert_spec_equals(&expected, &s);
    }
}

/// `formatter.constructs.impl.FcnConstConstructTest`
mod fcn_const_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.FcnConstConstructTest#testSingleBoundFunctionConstant`
    #[test]
    fn test_single_bound_function_constant() {
        let input = concat!(
            "----- MODULE Test -----\n",
            "CONSTANT Nodes\n",
            "isLeaf == [n \\in Nodes |-> TRUE]\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "CONSTANT Nodes\n",
            "isLeaf == [n \\in Nodes |-> TRUE]\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.FcnConstConstructTest#testCommentBeforeFunctionConstant`
    #[test]
    fn test_comment_before_function_constant() {
        // Comment attached to the opening [ should be preserved
        let input = concat!(
            "----- MODULE Test -----\n",
            "CONSTANT S\n",
            "op ==\n",
            "    \\* comment on fcn const\n",
            "    [s \\in S |-> TRUE]\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "CONSTANT S\n",
            "op == \\* comment on fcn const\n",
            "    [s \\in S |-> TRUE]\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.FcnConstConstructTest#testMultiBoundFunctionConstant`
    #[test]
    fn test_multi_bound_function_constant() {
        // This is the btree.tla bug - multi-bound function constants like
        // [n \in Nodes, k \in Keys |-> NIL] were losing the |-> NIL part
        let input = concat!(
            "----- MODULE Test -----\n",
            "CONSTANTS Nodes, Keys, NIL\n",
            "childOf == [n \\in Nodes, k \\in Keys |-> NIL]\n",
            "====",
        );
        let expected = concat!(
            "----- MODULE Test -----\n",
            "CONSTANTS Nodes, Keys, NIL\n",
            "childOf == [n \\in Nodes, k \\in Keys |-> NIL]\n",
            "====",
        );
        assert_spec_equals(&expected, &input);
    }
}

/// `formatter.constructs.impl.IfThenElseConstructTest`
mod if_then_else_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.IfThenElseConstructTest#testCompact`
    #[test]
    fn test_compact() {
        let s = concat!(
            "----- MODULE Times -----\n",
            "CONSTANTS A, B\n",
            "AVeryLongName == IF TRUE THEN A ELSE B\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.IfThenElseConstructTest#testWrapped`
    #[test]
    fn test_wrapped() {
        let t = "ALongLineName == IF TRUE THEN AVeryLongConstName ELSE BVeryLongConstName";
        let s = [
            "----- MODULE Times -----\n",
            "CONSTANTS AVeryLongConstName, BVeryLongConstName\n",
            &*t,
            "\n",
            "====",
        ]
        .concat();
        let expected = concat!(
            "----- MODULE Times -----\n",
            "CONSTANTS AVeryLongConstName, BVeryLongConstName\n",
            "ALongLineName ==\n",
            "  IF TRUE\n",
            "  THEN AVeryLongConstName\n",
            "  ELSE BVeryLongConstName\n",
            "====",
        );
        assert_spec_equals_width(&expected, &s, (t.len() as i32) / 2);
    }
}

/// `formatter.constructs.impl.InfixExprConstructTest`
mod infix_expr_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.InfixExprConstructTest#testCompact`
    #[test]
    fn test_compact() {
        let s = concat!(
            "----- MODULE InfixExpr -----\n",
            "CONSTANTS S, Z\n",
            "Test == S \\in Z\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.InfixExprConstructTest#testWrapped`
    #[test]
    fn test_wrapped() {
        let t = "AVeryLongTestName == AVeryLongConstantName \\in AVeryLongConstantNameThatForcesWrapping";
        let s = [
            "----- MODULE InfixExpr -----\n",
            "CONSTANT AVeryLongConstantName, AVeryLongConstantNameThatForcesWrapping\n",
            &*t,
            "\n",
            "====",
        ]
        .concat();
        let expected = concat!(
            "----- MODULE InfixExpr -----\n",
            "CONSTANT AVeryLongConstantName, AVeryLongConstantNameThatForcesWrapping\n",
            "AVeryLongTestName ==\n",
            "  AVeryLongConstantName \\in\n",
            "    AVeryLongConstantNameThatForcesWrapping\n",
            "====",
        );
        assert_spec_equals_width(&expected, &s, (t.len() as i32) / 2);
    }
}

/// `formatter.constructs.impl.MaybeBoundConstructTest`
mod maybe_bound_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.MaybeBoundConstructTest#testCompact`
    #[test]
    fn test_compact() {
        let s = concat!(
            "----- MODULE MaybeBound -----\n",
            "CONSTANT S\n",
            "Test == CHOOSE e \\in S: TRUE\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.MaybeBoundConstructTest#testWrapped`
    #[test]
    fn test_wrapped() {
        let t = "AVeryLongTestName == CHOOSE AVeryLongConstantName \\in AVeryLongConstantNameThatForcesWrapping : TRUE";
        let s = [
            "----- MODULE MaybeBound -----\n",
            "CONSTANT AVeryLongConstantNameThatForcesWrapping\n",
            &*t,
            "\n",
            "====",
        ]
        .concat();
        let expected = concat!(
            "----- MODULE MaybeBound -----\n",
            "CONSTANT AVeryLongConstantNameThatForcesWrapping\n",
            "AVeryLongTestName ==\n",
            "  CHOOSE AVeryLongConstantName \\in AVeryLongConstantNameThatForcesWrapping:\n",
            "    TRUE\n",
            "====",
        );
        assert_spec_equals_width(&expected, &s, (t.len() as i32) / 2);
    }
}

/// `formatter.constructs.impl.ModuleConstructTest`
mod module_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.ModuleConstructTest#testDashesArePreserved`
    #[test]
    fn test_dashes_are_preserved() {
        let s = concat!(
            "----- MODULE m -----------\n",
            "============================="
        );
        let f = fmt_default(s);
        assert_eq!(s.replace("\r\n", "\n"), f.output().replace("\r\n", "\n"));
    }

    /// Java: `formatter.constructs.impl.ModuleConstructTest#testModuleNamePreservedWhenSanyKeyword`
    #[test]
    fn test_module_name_preserved_when_sany_keyword() {
        // "Token" is a SANY keyword where getHumanReadableImage() returns empty string
        // The formatter should still preserve the module name using getImage() as fallback
        let s = concat!("---- MODULE Token ----\n", "VARIABLE x\n", "====");
        let f = fmt_default(s);
        assert!(
            f.output().contains("MODULE Token"),
            "Module name 'Token' should be preserved in output, got: {}",
            f.output()
        );
    }
}

/// `formatter.constructs.impl.OperatorConstructTest`
mod operator_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testLocalSimpleOperator`
    #[test]
    fn test_local_simple_operator() {
        let spec = concat!("---- MODULE Spec ----\n", "LOCAL foo == 42\n", "====\n",);
        assert_spec_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testLocalOperatorWithParams`
    #[test]
    fn test_local_operator_with_params() {
        let spec = concat!(
            "---- MODULE Spec ----\n",
            "LOCAL Bar(x, y) == x\n",
            "====\n",
        );
        assert_spec_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testLocalOperatorWithRecursive`
    #[test]
    fn test_local_operator_with_recursive() {
        let input = concat!(
            "---- MODULE Spec ----\n",
            "RECURSIVE F(_, _)\n",
            "LOCAL F(x, y) == x\n",
            "====\n",
        );
        // RECURSIVE formatting strips spaces after commas (pre-existing behavior)
        let expected = concat!(
            "---- MODULE Spec ----\n",
            "RECURSIVE F(_,_)\n",
            "LOCAL F(x, y) == x\n",
            "====\n",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testNonLocalOperatorUnchanged`
    #[test]
    fn test_non_local_operator_unchanged() {
        let spec = concat!("---- MODULE Spec ----\n", "foo == 42\n", "====\n",);
        assert_spec_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testNonLocalOperatorWithParamsUnchanged`
    #[test]
    fn test_non_local_operator_with_params_unchanged() {
        let spec = concat!("---- MODULE Spec ----\n", "Bar(x, y) == x\n", "====\n",);
        assert_spec_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testMultipleLocalOperators`
    #[test]
    fn test_multiple_local_operators() {
        let spec = concat!(
            "---- MODULE Spec ----\n",
            "LOCAL foo == 42\n",
            "LOCAL bar == 99\n",
            "====\n",
        );
        assert_spec_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testMixedLocalAndNonLocal`
    #[test]
    fn test_mixed_local_and_non_local() {
        let spec = concat!(
            "---- MODULE Spec ----\n",
            "LOCAL foo == 42\n",
            "bar == 99\n",
            "LOCAL baz == 0\n",
            "====\n",
        );
        assert_spec_unchanged(&spec);
    }

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testConjListBodyBreaksAfterEquals`
    #[test]
    fn test_conj_list_body_breaks_after_equals() {
        let input = concat!(
            "---- MODULE Spec ----\n",
            "CONSTANTS a, b\n",
            "TypeInv == /\\ a = 1\n",
            "           /\\ b = 2\n",
            "====\n",
        );
        let expected = concat!(
            "---- MODULE Spec ----\n",
            "CONSTANTS a, b\n",
            "TypeInv ==\n",
            "  /\\ a = 1\n",
            "  /\\ b = 2\n",
            "====\n",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testDisjListBodyBreaksAfterEquals`
    #[test]
    fn test_disj_list_body_breaks_after_equals() {
        let input = concat!(
            "---- MODULE Spec ----\n",
            "CONSTANTS a, b\n",
            "Next == \\/ a = 1\n",
            "        \\/ b = 2\n",
            "====\n",
        );
        let expected = concat!(
            "---- MODULE Spec ----\n",
            "CONSTANTS a, b\n",
            "Next ==\n",
            "  \\/ a = 1\n",
            "  \\/ b = 2\n",
            "====\n",
        );
        assert_spec_equals(&expected, &input);
    }

    /// Java: `formatter.constructs.impl.OperatorConstructTest#testSimpleExpressionStaysOnSameLine`
    #[test]
    fn test_simple_expression_stays_on_same_line() {
        let spec = concat!("---- MODULE Spec ----\n", "Zero == 0\n", "====\n",);
        assert_spec_unchanged(&spec);
    }
}

/// `formatter.constructs.impl.PrefixExprConstructTest`
mod prefix_expr_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.PrefixExprConstructTest#testBoxOperatorNoSpaceWithActionExpr`
    #[test]
    fn test_box_operator_no_space_with_action_expr() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x\n",
            "Next == x' = x\n",
            "Spec == [][Next]_x\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.PrefixExprConstructTest#testBoxOperatorNoSpaceWithIdentifier`
    #[test]
    fn test_box_operator_no_space_with_identifier() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x\n",
            "Inv == x = 0\n",
            "Prop == []Inv\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.PrefixExprConstructTest#testDiamondOperatorNoSpace`
    #[test]
    fn test_diamond_operator_no_space() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x\n",
            "Inv == x = 0\n",
            "Prop == <>Inv\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.PrefixExprConstructTest#testDomainHasSpace`
    #[test]
    fn test_domain_has_space() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE f\n",
            "op == DOMAIN f\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.PrefixExprConstructTest#testSubsetHasSpace`
    #[test]
    fn test_subset_has_space() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "EXTENDS Naturals\n",
            "VARIABLE x\n",
            "op == SUBSET x\n",
            "====",
        );
        assert_unchanged(&s);
    }
}

/// `formatter.constructs.impl.StringConstructTest`
mod string_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.StringConstructTest#testEscapedBackslashInString`
    #[test]
    fn test_escaped_backslash_in_string() {
        // TLA+ string "\\b" represents literal string \b (backslash followed by b)
        // The formatter should preserve the original escape sequences
        let input = concat!(
            "----- MODULE EscapedStrings -----\n",
            "A == { \"\\\\b\", \"\\\\B\" }\n",
            "====",
        );
        assert_unchanged(&input);
    }

    /// Java: `formatter.constructs.impl.StringConstructTest#testEscapedQuoteInString`
    #[test]
    fn test_escaped_quote_in_string() {
        // TLA+ string "\"" represents a literal double-quote character
        // The formatter should preserve the escape sequence
        let input = concat!(
            "----- MODULE EscapedQuote -----\n",
            "A == { \"\\\"\" }\n",
            "====",
        );
        assert_unchanged(&input);
    }

    /// Java: `formatter.constructs.impl.StringConstructTest#testMultipleEscapeSequences`
    #[test]
    fn test_multiple_escape_sequences() {
        // Test various escape sequences that might be used in TLA+ strings
        let input = concat!(
            "----- MODULE MultipleEscapes -----\n",
            "A == { \"\\\\o\", \"\\\\O\", \"\\\\h\", \"\\\\H\" }\n",
            "====",
        );
        assert_unchanged(&input);
    }
}

/// `formatter.constructs.impl.SubsetOfConstructTest`
mod subset_of_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.SubsetOfConstructTest#testSimpleSubsetOf`
    #[test]
    fn test_simple_subset_of() {
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x\n",
            "op == {y \\in x: y = y}\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.SubsetOfConstructTest#testSubsetOfWithConjunctionListWraps`
    #[test]
    fn test_subset_of_with_conjunction_list_wraps() {
        // When the predicate after : is a conjunction list and the line is too long,
        // the predicate should break to a new line with proper indentation,
        // keeping conjunction items aligned.
        // This is the InnerSerial.tla bug: conjunction items were misaligned.
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x\n",
            "op ==\n",
            "  {R \\in SUBSET ( x \\X x ):\n",
            "    /\\ \\A oi, oj \\in x: ( oi = oj ) \\/ ( oi = oj ) \\/ ( oj = oi )\n",
            "    /\\ \\A oi, oj, ok \\in x: ( oi = oj ) /\\ ( oj = ok ) => ( oi = ok )\n",
            "    /\\ \\A oi \\in x: oi = oi\n",
            "  }\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.SubsetOfConstructTest#testSubsetOfWithConjunctionNarrowWidth`
    #[test]
    fn test_subset_of_with_conjunction_narrow_width() {
        // With narrow width, but conjunction fits aligned on same line as :
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x\n",
            "op == {R \\in x: /\\ R = R\n",
            "                /\\ x = x}\n",
            "====",
        );
        assert_spec_equals_width(&s, &s, 30);
    }

    /// Java: `formatter.constructs.impl.SubsetOfConstructTest#testSubsetOfWithDisjunctionListWraps`
    #[test]
    fn test_subset_of_with_disjunction_list_wraps() {
        // Disjunction list also aligns properly
        let s = concat!(
            "----- MODULE Test -----\n",
            "VARIABLE x\n",
            "op == {R \\in x: \\/ R = R\n",
            "                \\/ x = x\n",
            "                \\/ x = R}\n",
            "====",
        );
        assert_spec_equals_width(&s, &s, 30);
    }
}

/// `formatter.constructs.impl.TimesConstructTest`
mod times_construct_test {
    use super::*;

    /// Java: `formatter.constructs.impl.TimesConstructTest#testTimesCompact`
    #[test]
    fn test_times_compact() {
        let s = concat!(
            "----- MODULE Times -----\n",
            "CONSTANTS A, B\n",
            "AVeryLongName == A \\X B\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.TimesConstructTest#testTimesChained`
    #[test]
    fn test_times_chained() {
        let s = concat!(
            "----- MODULE Times -----\n",
            "CONSTANTS A, B, C\n",
            "AVeryLongName == A \\X B \\X C\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.TimesConstructTest#testTimesChainedFour`
    #[test]
    fn test_times_chained_four() {
        let s = concat!(
            "----- MODULE Times -----\n",
            "CONSTANTS A, B, C, D\n",
            "AVeryLongName == A \\X B \\X C \\X D\n",
            "====",
        );
        assert_unchanged(&s);
    }

    /// Java: `formatter.constructs.impl.TimesConstructTest#testTimesWrapped`
    #[test]
    fn test_times_wrapped() {
        let t = "ALongLineName == AVeryLongConstName \\X BVeryLongConstName";
        let s = [
            "----- MODULE Spec -----\n",
            "CONSTANTS AVeryLongConstName, BVeryLongConstName\n",
            &*t,
            "\n",
            "====",
        ]
        .concat();
        let expected = concat!(
            "----- MODULE Spec -----\n",
            "CONSTANTS AVeryLongConstName, BVeryLongConstName\n",
            "ALongLineName ==\n",
            "  AVeryLongConstName \\X\n",
            "    BVeryLongConstName\n",
            "====",
        );
        assert_spec_equals_width(&expected, &s, (t.len() as i32) / 2);
    }
}

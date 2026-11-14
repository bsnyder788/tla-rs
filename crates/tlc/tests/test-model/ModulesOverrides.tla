--------------------------- MODULE ModulesOverrides ---------------------------
\* Rust port: semantics and error messages of TLC's Java overrides of the
\* standard modules (tlc2.module.*), as read from the Java sources.
EXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt, Bags, Randomization

VARIABLE zz
Init == zz = 0
Next == zz' = zz

\* Naturals / Integers
ASSUME AssertError("Overflow when computing 2147483647+1", 2147483647 + 1)
ASSUME AssertError("Overflow when computing 65536*65536", 65536 * 65536)
ASSUME AssertError("Overflow when computing 2^31", 2^31)
ASSUME AssertError("The second argument of \\div is 0.", 1 \div 0)
ASSUME AssertError("0^0 is undefined.", 0^0)
ASSUME AssertError("The second argument of % should be a positive number, but instead it is:\n0", 1 % 0)
ASSUME AssertError("The first argument of < should be an integer, but instead it is:\n\"a\"", "a" < 1)
ASSUME AssertError("The second argument of >= should be an integer, but instead it is:\n\"a\"", 1 >= "a")
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.Integers.Plus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue),\nbut it produced the following error:\nCannot cast tlc2.value.impl.StringValue to tlc2.value.impl.IntValue", 1 + "a")
ASSUME (-7) \div 2 = -4 /\ (-7) % 2 = 1 /\ 7 \div (-2) = -4
ASSUME AssertError("Attempted to check if the value:\n\"a\"\nis an element of Nat.", "a" \in Nat)

\* Sequences
ASSUME Len("abc") = 3 /\ Tail("abc") = "bc" /\ "ab" \o "c" = "abc" /\ SubSeq("abcd", 2, 3) = "bc"
ASSUME AssertError("Evaluating an expression of the form Append(s, v) when s is not a sequence:\n1", Append(1, 2))
ASSUME AssertError("The third argument of SubSeq must be in the domain of its first argument:\n<<1, 2>>\n, but instead it is\n3", SubSeq(<<1, 2>>, 1, 3))
ASSUME AssertError("Attempted to apply Head to the empty sequence.", Head(<<>>))
\* KNOWN GAP: Java TLC evaluates a LAMBDA argument whose body is a numeral to that
\* numeral, reporting "should be a operator, but instead it is:\n1" here. Not ported yet.
ASSUME AssertError("The second argument of SelectSeq should be a boolean-valued operator, but instead it is:\nLAMBDA", SelectSeq(<<1>>, LAMBDA x : 1))
ASSUME AssertError("Attempted to check if the value:\n1\nis an element of Seq({1}).", 1 \in Seq({1}))

\* FiniteSets
ASSUME AssertError("Attempted to compute cardinality of the value\n<<1>>", Cardinality(<<1>>))

\* TLC
ASSUME SortSeq(<<3, 1, 2>>, <) = <<1, 2, 3>>
\* KNOWN GAP: Java TLC evaluates a LAMBDA argument whose body is a numeral to that
\* numeral, reporting "should be a operator, but instead it is:\n1" here. Not ported yet.
ASSUME AssertError("The second argument of SortSeq should be a boolean function, but instead it is:\n1", SortSeq(<<3, 1>>, LAMBDA a, b : 1))
ASSUME Cardinality(Permutations({1, 2, 3})) = 6
ASSUME ToString([fld1 |-> 1]) = "[fld1 |-> 1]"
ASSUME ToString(("b" :> 1) @@ ("a" :> 2)) = "[b |-> 1, a |-> 2]"
ASSUME ToString("a b" :> 1) = "(\"a b\" :> 1)"
ASSUME RandomElement({7}) = 7 /\ RandomElement(1..3) \in 1..3
ASSUME 42 \in Any
ASSUME TLCSet(3, 7) /\ TLCGet(3) = 7
\* TLCGetEval is an @Evaluation override (EvaluatingValue), which wraps every exception.
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel),\nbut it produced the following error:\nTLCGet(4) was undefined.", TLCGet(4))

\* TLCExt
ASSUME AssertError("The argument of ModelValue should be a string, but instead it is:\n1", TLCModelValue(1))

\* Bags
ASSUME BagIn("a", EmptyBag) = FALSE /\ CopiesIn("a", EmptyBag) = 0
ASSUME CopiesIn(1, SetToBag({1, 2})) = 1
ASSUME (SetToBag({1}) (+) SetToBag({1, 2})) = (1 :> 2 @@ 2 :> 1)
ASSUME (SetToBag({1, 2}) (-) SetToBag({1})) = (2 :> 1)
ASSUME BagUnion({SetToBag({1}), SetToBag({1, 2})}) = (1 :> 2 @@ 2 :> 1)
ASSUME SetToBag({1}) \sqsubseteq SetToBag({1, 2})
ASSUME BagOfAll(LAMBDA x : x % 2, SetToBag({1, 2, 3})) = (1 :> 2 @@ 0 :> 1)
ASSUME BagCardinality((1 :> 2 @@ 2 :> 3)) = 5
ASSUME AssertError("Applying BagCardinality to the following value,\nwhich is not a bag:\n<<0>>", BagCardinality(<<0>>))
ASSUME AssertError("The first argument of (+) should be a bag, but instead it is:\n<<0>>", <<0>> (+) <<1>>)
ASSUME AssertError("Attempted to apply BagUnion to the following set, whose\nelement is not a bag:\n{1, 2}", BagUnion({1, 2}))
ASSUME AssertError("The second argument of CopiesIn should be a bag, but instead it is:\n<<\"x\">>", CopiesIn(1, <<"x">>))

\* Randomization
ASSUME Cardinality(RandomSubset(2, 1..10)) = 2 /\ RandomSubset(2, 1..10) \subseteq 1..10
ASSUME AssertError("The first argument of RandomSubset should be a nonnegative integer, but instead it is:\n\"a\"", RandomSubset("a", {1}))
ASSUME RandomSetOfSubsets(3, 1, 1..5) \subseteq SUBSET (1..5)

\* Keyword set operators (Tool.eval)
ASSUME SUBSET (1..23) \subseteq SUBSET (1..42)
ASSUME 1 \in {1, "a"}
ASSUME AssertError("Attempted to compare string \"a\" with non-string:\n1", {1, "a"} = {})
=============================================================================

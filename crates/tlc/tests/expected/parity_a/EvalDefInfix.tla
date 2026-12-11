---- MODULE EvalDefInfix ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
a ++ b == a
Init == x = 0
Next == x' = x + 1 /\ (x < 1 \/ TLCEvalDefinition("++") = 1)
====

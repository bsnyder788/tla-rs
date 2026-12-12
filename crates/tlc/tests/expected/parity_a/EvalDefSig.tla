---- MODULE EvalDefSig ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Foo(_ ++ _, -. _, _ ^#, H( _ , _ ), a) == a
Init == x = 0
Next == x' = x + 1 /\ (x < 1 \/ TLCEvalDefinition("Foo") = 1)
====

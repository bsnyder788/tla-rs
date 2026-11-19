---- MODULE SubstLevel ----
\* D is evaluated at startup in TLCState.Empty (TLCGet("level") = 1) and
\* re-evaluated in the current state at every reference to C.
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
D == Print(<<"D", TLCGet("level")>>, TLCGet("level"))
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ PrintT(C)
====

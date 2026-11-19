---- MODULE SubstError ----
\* D fails to evaluate: the error surfaces at the reference to C, with D's
\* body on the call stack.
EXTENDS Naturals
CONSTANT C
VARIABLE x
D == CHOOSE y \in {} : TRUE
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (x = 2 => C = 1)
====

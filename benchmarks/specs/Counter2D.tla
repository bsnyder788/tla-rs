---- MODULE Counter2D ----
\* Raw state-space throughput: N*N states, two integer variables.
EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x' = (x + 1) % N /\ y' = y
        \/ y' = (y + 1) % N /\ x' = x
        \/ x' = (x + y) % N /\ y' = (y * 3 + 1) % N
TypeOK == x \in 0..(N-1) /\ y \in 0..(N-1)
====

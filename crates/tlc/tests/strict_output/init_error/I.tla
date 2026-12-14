---- MODULE I ----
EXTENDS Naturals
VARIABLES a, b
Init == /\ a \in [1..2 -> 1..3]
        /\ b = TRUE
Inv == a >= 0
====

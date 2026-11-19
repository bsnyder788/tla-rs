---- MODULE S_cons ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Cons == x = 1 => \A f \in [1..2 -> 1..5] : TRUE
====

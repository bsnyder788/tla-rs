---- MODULE T_union ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => Cardinality(UNION {{i, i+100} : i \in 1..15}) > 0)
====

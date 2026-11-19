---- MODULE S_small11 ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = Cardinality({i : i \in 1..11})
====

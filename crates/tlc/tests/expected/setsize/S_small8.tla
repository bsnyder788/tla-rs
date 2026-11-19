---- MODULE S_small8 ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = Cardinality({i : i \in 1..10})
====

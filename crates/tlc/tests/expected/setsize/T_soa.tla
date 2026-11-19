---- MODULE T_soa ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => Cardinality({i * 2 : i \in 1..30}) > 0)
====

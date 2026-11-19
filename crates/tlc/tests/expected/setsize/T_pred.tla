---- MODULE T_pred ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => Cardinality({s \in SUBSET (1..5) : TRUE}) > 0)
====

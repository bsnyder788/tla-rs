---- MODULE T_scup ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => Cardinality({1, 2} \cup (3..30)) > 0)
====

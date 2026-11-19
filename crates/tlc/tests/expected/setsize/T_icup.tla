---- MODULE T_icup ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => Cardinality((1..15) \cup (16..30)) > 0)
====

---- MODULE T_print ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => PrintT([1..2 -> 1..5]))
====

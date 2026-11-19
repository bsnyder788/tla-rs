---- MODULE T_selseq ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => Len(SelectSeq([i \in 1..30 |-> i], LAMBDA e : TRUE)) > 0)
====

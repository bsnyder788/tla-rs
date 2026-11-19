---- MODULE T_fcnstore ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => LET f == [y \in [1..2 -> 1..5] |-> 1] IN DOMAIN f /= {})
====

---- MODULE S_impl ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == [][x = 1 => \A f \in [1..2 -> 1..5] : TRUE]_x
====

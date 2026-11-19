---- MODULE L5 ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == \A f \in [1..2 -> 1..5] : f[1] = 1
====

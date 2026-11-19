---- MODULE S_live2 ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == []<>(x = 2 => \A f \in [1..2 -> 1..5] : TRUE)
====

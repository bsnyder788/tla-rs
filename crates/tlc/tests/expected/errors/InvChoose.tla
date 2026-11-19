---- MODULE InvChoose ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == x < 1 \/ CHOOSE y \in {} : TRUE
====

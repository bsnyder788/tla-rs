---- MODULE InitChoose ----
EXTENDS Naturals
VARIABLE x
Init == x = 0 /\ (CHOOSE y \in {} : TRUE)
Next == x' = x + 1
====

---- MODULE ConsChoose ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x < 3
Cons == x # 2 \/ (CHOOSE y \in {} : TRUE)
====

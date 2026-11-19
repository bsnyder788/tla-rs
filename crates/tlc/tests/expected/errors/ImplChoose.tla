---- MODULE ImplChoose ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x < 3
Impl == [][x < 1 \/ ((CHOOSE y \in {} : TRUE) = 1)]_x
====

---- MODULE InvMiddle ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 10}
Next == \/ x < 5 /\ x' \in {x + 1, x + 2, x + 3}
        \/ x >= 10 /\ x < 13 /\ x' = x + 1
Inv == x # 4 \/ CHOOSE y \in {} : TRUE
Inv2 == x # 4 \/ x # 5 \/ CHOOSE y \in {} : TRUE
Impl == [][x' # 4 \/ CHOOSE y \in {} : TRUE]_x
====

---- MODULE PInstM ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Spec == Init /\ [][Next]_x
FSpec == Spec /\ WF_x(Next)
TypeOK == x \in 0..3
Small == x < 2
Live == []<>(x = 3)
Never == <>[](x = 3)
StepOK == [][x' # x]_x
A == x < 3 /\ x' = x + 1
B == x = 3 /\ x' = 0
DSpec == Init /\ [][A \/ B]_x
PS(v) == v = 0 /\ [][v' = (v + 1) % 4]_v
Spec2 == PS(x)
====

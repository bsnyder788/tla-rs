---- MODULE LiveAssert ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x < 3
Spec == Init /\ [][Next]_x
L == <>(x > 1 /\ (Assert(FALSE, "boom")))
====

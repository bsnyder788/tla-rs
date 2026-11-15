---- MODULE S1 ----
EXTENDS Naturals
VARIABLE y, z
Init == y = 0 /\ z = {"b","a"}
A(n) == y' = y + n /\ z' = z
Next == \E n \in {1,2}: A(n)
Inv == y < 3
====

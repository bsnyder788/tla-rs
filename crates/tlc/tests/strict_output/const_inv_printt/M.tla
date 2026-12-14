---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
K == PrintT("hello")
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == TRUE
====

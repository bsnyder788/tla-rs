---- MODULE Nx ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 + Cardinality({ i \in 1..30 : x = 1 })
====

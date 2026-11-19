---- MODULE As ----
EXTENDS Naturals, FiniteSets
VARIABLE x
ASSUME Cardinality({ i \in 1..30 : TRUE }) > 0
Init == x = 0
Next == x' = x
====

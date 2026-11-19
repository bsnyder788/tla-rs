---- MODULE In ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = Cardinality({ i \in 1..30 : TRUE })
Next == x' = x
====

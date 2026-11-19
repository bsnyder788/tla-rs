---- MODULE Cd ----
EXTENDS Naturals, FiniteSets
CONSTANT C
VARIABLE x
Big == { i \in 1..30 : TRUE }
Init == x = C
Next == x' = x
====

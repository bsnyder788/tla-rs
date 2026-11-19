---- MODULE InvSetSize ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == x < 1 \/ Cardinality({i * 2 : i \in 1..30}) > 0
====

---- MODULE SubsetCardinality ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 /\ Cardinality(SUBSET 3) = 0
====

---- MODULE MV ----
EXTENDS Naturals, FiniteSets
CONSTANT S
VARIABLE x
Init == x = Cardinality(S)
Next == UNCHANGED x
====

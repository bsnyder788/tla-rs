---- MODULE SubsetExists ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E y \in SUBSET 3 : x' = y
====

---- MODULE SubsetInit ----
EXTENDS Naturals
VARIABLE x
Init == x \in SUBSET 3
Next == x' = x
====

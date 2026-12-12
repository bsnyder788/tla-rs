---- MODULE SubsetNested ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \in SUBSET {1, "a"} /\ x' = {}
====

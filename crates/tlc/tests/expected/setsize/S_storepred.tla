---- MODULE S_storepred ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = {s \in SUBSET (1..5) : TRUE}
====

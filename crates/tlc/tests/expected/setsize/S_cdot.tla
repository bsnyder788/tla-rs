---- MODULE S_cdot ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
A == x' \in 1..30
B == x' = x
Next == A \cdot B
====

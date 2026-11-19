---- MODULE S_store ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = [1..2 -> 1..5]
====

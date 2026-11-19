---- MODULE S_storeinit ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = [1..2 -> 1..5]
Next == x' = x
====

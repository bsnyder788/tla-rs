---- MODULE S_cfgset ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANT C
VARIABLE x
Init == x \in C
Next == x' = x
====

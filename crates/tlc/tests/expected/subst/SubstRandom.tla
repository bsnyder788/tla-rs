---- MODULE SubstRandom ----
\* RandomElement in D: a new choice at every reference to C (SpecProcessor
\* does not cache C's value), the startup value for D itself.
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
D == RandomElement(1..1000)
Init == x = 0
Next == x < 4 /\ x' = x + 1 /\ PrintT(<<C, C, D>>)
====

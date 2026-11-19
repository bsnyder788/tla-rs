---- MODULE CaseNoArm ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ (x < 2 \/ ((CASE x = 99 -> 1) = 1))
====

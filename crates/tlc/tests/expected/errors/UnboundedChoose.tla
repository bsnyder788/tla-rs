---- MODULE UnboundedChoose ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ (x < 2 \/ ((CHOOSE y : y = 1) = 1))
====

---- MODULE SV1 ----
EXTENDS Naturals
VARIABLE x
Init == x \in 1..30
Next == x' \in 1..x
====

---- MODULE CaseGuard ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ (x < 2 \/ ((CASE x -> 1 [] OTHER -> 2) = 1))
====

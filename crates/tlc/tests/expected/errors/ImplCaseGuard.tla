---- MODULE ImplCaseGuard ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x < 3
Impl == [][x < 1 \/ ((CASE x -> 1 [] OTHER -> 2) = 1)]_x
====

---- MODULE SO4 ----
EXTENDS Naturals
VARIABLE x
RECURSIVE A(_)
A(n) == A(n + 1) \/ x' = x
Init == x = 0
Next == A(0)
====

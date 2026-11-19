---- MODULE R4 ----
EXTENDS Naturals
VARIABLE x, y, z
g[n \in 1..3] == n + 1
Init == x = g /\ y = (LET h[n \in 1..3] == IF n = 1 THEN 0 ELSE h[n-1] + 1 IN h) /\ z = (LET k[n \in 1..2] == n IN k)
Next == UNCHANGED <<x, y, z>>
Inv == x = 0
====

---- MODULE R1 ----
EXTENDS Naturals
VARIABLE x, y, z
f[n \in 1..3] == IF n = 1 THEN 1 ELSE n * f[n-1]
g == [s \in SUBSET {1, 2} |-> s]
Init == x = f /\ y = g /\ z = 0
Next == z < 2 /\ z' = z + 1 /\ x' = x /\ y' = [s \in SUBSET {1, 2} |-> z]
Inv == z < 2
====

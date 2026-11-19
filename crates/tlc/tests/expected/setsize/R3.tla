---- MODULE R3 ----
EXTENDS Naturals
VARIABLE x, z
f[n \in 1..3] == IF n = 1 THEN 1 ELSE n * f[n-1]
Init == x = f /\ z = 0
Next == z' = (z + 1) % 3 /\ x' = [s \in SUBSET {1} |-> z]
Spec == Init /\ [][Next]_<<x, z>> /\ WF_<<x,z>>(Next)
P == <>(z = 5)
====

---- MODULE R2 ----
EXTENDS Naturals, TLC
VARIABLE x, y, z, w
f[n \in 1..3] == IF n = 1 THEN 1 ELSE n * f[n-1]
Init == /\ x = f
        /\ y = [a, b \in SUBSET {1} |-> a \cup b]
        /\ z = 0
        /\ w = [r |-> [<<p, q>> \in {1} \X {2} |-> p], s |-> [k \in SUBSET {1}, j \in 1..2 |-> j]]
Next == z < 2 /\ z' = z + 1 /\ x' = [x EXCEPT ![2] = 7] /\ y' = y /\ w' = w
Inv == z < 2 /\ PrintT([n \in Nat |-> n]) /\ PrintT(f)
====

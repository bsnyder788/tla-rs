---- MODULE LazySym ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLES s, t, u, w
Init == s = {} /\ t = 0 /\ u = {} /\ w = {}
Next == \/ /\ t < 2
           /\ t' = t + 1
           /\ \E p \in P : s' = [P \ {p} -> 0..t]
           /\ u' = SUBSET (P \cup (1..(t + 5)))
           /\ \E p \in P : w' = {p} \X (1..t)
        \/ /\ t = 2
           /\ UNCHANGED <<s, t, u, w>>
Sym == Permutations(P)
Live == <>(t = 3)
Inv == t < 2
====

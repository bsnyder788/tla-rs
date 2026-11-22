---- MODULE LiteralSets ----
\* Sets of literals are built once and reused (Ir::literal_set): membership and
\* the set's value must stay TLC's (an unnormalized SetEnumValue).
EXTENDS Naturals
VARIABLES pc, n
Init == pc = "a" /\ n = 0
Next == /\ n < 3
        /\ pc \notin {"Done", "idle"}
        /\ pc' = IF pc \in {"b", "a"} THEN "c" ELSE "a"
        /\ n' = n + 1
Inv == {"z", "y"} = {"y", "z"}
====

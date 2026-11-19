---- MODULE IfNonBool ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ (x < 2 \/ ((IF x THEN 1 ELSE 2) = 1))
====

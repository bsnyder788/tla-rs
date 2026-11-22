---- MODULE LiteralSetsError ----
\* An integer tested against a set of string literals: TLC's error for the
\* unnormalized set (a linear equals), whose literal set is reused.
VARIABLE x
Init == x = 0
Next == x \in {"a", "b"} /\ x' = x
====

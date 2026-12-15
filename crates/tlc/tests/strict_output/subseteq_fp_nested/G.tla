---- MODULE G ----
\* SUBSET S \subseteq SUBSET T reduces to S \subseteq T; the failure
\* (member of 1..4 on {}) passes through the set enumeration S and then
\* SUBSET S, both with sources: two fingerprint frames.
EXTENDS Integers
VARIABLE b
Init == b = TRUE
Next == b' = (SUBSET {1, {}} \subseteq SUBSET (1..4))
====

---- MODULE Mono ----
EXTENDS Inner, Naturals
VARIABLE x
Init == x = K
Next == x' = 1 - x
====

---- MODULE Inner ----
K == 0
====

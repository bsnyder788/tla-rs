---- MODULE SubstLazyOrder ----
\* C <- D yields a fresh lazy set at each reference: it enumerates in its
\* own order (LazyOrder.tla) even after the value stored in s has been
\* fingerprinted.
EXTENDS Naturals
CONSTANT C
VARIABLES s, x, n
D == {{0}, {5}} \cup (SUBSET {1})
Init == /\ s = C
        /\ x \in C
        /\ n = 0
Next == /\ n < 1
        /\ n' = n + 1
        /\ x' \in C
        /\ UNCHANGED s
Inv == n < 1 \/ x # {5}
====

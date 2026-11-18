------------------------------ MODULE LazyOrder ------------------------------
\* The enumeration order of a lazy set: TLC enumerates a SetCupValue in
\* its own order (here {0}, {5}, {}, {1}) until it has been fingerprinted
\* (`convertAndCache`), and in normalized order from then on (`cupSet`).
EXTENDS Naturals

VARIABLES s, x, n

Init == /\ s = {{0}, {5}} \cup (SUBSET {1})
        /\ x \in s
        /\ n = 0

Next == /\ n < 1
        /\ n' = n + 1
        /\ x' \in s
        /\ UNCHANGED s

Inv == n < 1 \/ x # {5}
=============================================================================

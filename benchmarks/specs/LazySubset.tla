----------------------------- MODULE LazySubset -----------------------------
\* Benchmark: states keep a large lazily represented set (`SUBSET S`), which
\* TLC stores as is (SubsetValue), fingerprints through its (cached)
\* normalized enumeration and prints as `SUBSET (1..N)`. Half of the steps
\* create a fresh set, the other half keep it (UNCHANGED); the invariant is
\* violated in the last state, so the error trace prints it in every state.
EXTENDS Naturals

CONSTANT N, M

VARIABLES i, j, s

Init == i = 0 /\ j = 0 /\ s = {}

Next == \/ /\ i < M
           /\ i' = i + 1
           /\ UNCHANGED <<j, s>>
        \/ /\ j < M
           /\ j' = j + 1
           /\ s' = SUBSET (1..(N + (j % 2)))
           /\ UNCHANGED i

Inv == i + j < 2 * M
=============================================================================

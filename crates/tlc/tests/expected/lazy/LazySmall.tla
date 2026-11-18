------------------------------ MODULE LazySmall ------------------------------
\* `-dumpTrace json` of lazily represented sets kept in states.
EXTENDS Naturals

VARIABLES x, sub, tup, itv

Init == x = 0 /\ sub = {} /\ tup = {} /\ itv = {}

Next == /\ x < 2
        /\ x' = x + 1
        /\ sub' = SUBSET (1..(x + 6))
        /\ tup' = (1..2) \X (x..(x + 1))
        /\ itv' = x..(x + 2)

Inv == x < 2
=============================================================================

---- MODULE R2 ----
EXTENDS M3, TLC, Naturals
VARIABLE x
D == PrintT("D") /\ TRUE
E == PrintT("E") /\ 2
Init == x = C
Next == UNCHANGED x
====

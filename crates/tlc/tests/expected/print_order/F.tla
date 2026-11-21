---- MODULE F ----
EXTENDS Naturals, TLC
VARIABLE x
Rg == [i \in 1..2 |-> PrintT(<<"Rg", i>>)]
Rf[i \in 1..2] == PrintT(<<"Rf", i>>)
Rr[i \in 1..2] == RandomElement(1..100)
Init == x = 0 /\ PrintT("init")
Next == x < 2 /\ x' = x + 1 /\ PrintT(<<Rg[1], Rf[2], Rr[1], Rr[1]>>)
====

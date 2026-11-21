---- MODULE E ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ PrintT(<<"init", RandomElement(1..1000)>>) /\ x \in {0, 1}
Next == /\ PrintT(<<"next", x, RandomElement(1..1000)>>)
        /\ x' = x + 1
Inv == PrintT(<<"inv", x, RandomElement(1..1000)>>) /\ (x < 1 \/ x + "a" = 1)
Inv2 == x < 2
====

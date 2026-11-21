---- MODULE B ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ PrintT(<<"init", RandomElement(1..1000)>>) /\ x = 0
Next == /\ x < 5
        /\ PrintT(<<"next", x, RandomElement(1..1000)>>)
        /\ x' = IF x = 3 THEN x + "a" ELSE x + 1
====

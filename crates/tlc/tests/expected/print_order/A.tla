---- MODULE A ----
EXTENDS Naturals, TLC
VARIABLE x, y
Init == /\ PrintT(<<"init", RandomElement(1..1000)>>) /\ x = 0 /\ y = 0
Next == /\ x < 5
        /\ PrintT(<<"next", x, RandomElement(1..1000)>>)
        /\ x' = x + 1
        /\ y' = RandomElement(1..3)
Inv == x < 3
InvInit == x > 0
ActProp == [][x' < 3]_x
Live == <>(x = 10)
Bad == x < 3 \/ (x + "a")
Constr == x < 3
Post == PrintT(<<"post", TLCGet("level")>>)
====

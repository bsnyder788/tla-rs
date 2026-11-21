---- MODULE L ----
EXTENDS Naturals, TLC, TLCExt, Sequences
VARIABLE x, y
Init == /\ PrintT(<<"init", RandomElement(1..1000)>>) /\ x = 0 /\ y = 0
Next == /\ PrintT(<<"next", x, RandomElement(1..1000)>>)
        /\ x' = (x + 1) % 4
        /\ y' = RandomElement(1..2)
Live == <>(x = 10)
Back == [][x' # 0]_x
Inv == x < 3
Al == [x |-> x, r |-> RandomElement(1..1000), p |-> PrintT(<<"alias", x>>)]
Post == PrintT(<<"post", Len(CounterExample.state)>>) /\ TRUE
====

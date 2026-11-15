---- MODULE C1 ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x, y
Init == x = 0 /\ y \in {"a", "b"}
Inc(n) == x < 3 /\ x' = x + n /\ UNCHANGED y
Flip == y' = (IF y = "a" THEN "b" ELSE "a") /\ UNCHANGED x
Next == (\E n \in 1..2 : Inc(n)) \/ Flip
Inv == x < 2
InvInit == y = "a"
ActProp == [][x' >= x]_x
Live == <>(x = 10)
Al == [xx |-> x, yy |-> y, nxt |-> x']
Post == PrintT(CounterExample) /\ PrintT(ToTrace(CounterExample))
Post2 == CounterExample.state = {}
Post3 == ToTrace([action |-> {}, state |-> {}]) = <<>>
Post4 == PrintT(DOMAIN CounterExample) /\ PrintT(CounterExample = [state |-> {}, action |-> {}])
====

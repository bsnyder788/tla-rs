---- MODULE D1 ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Dec == [][x' < x]_x
Post == PrintT(CounterExample)
====

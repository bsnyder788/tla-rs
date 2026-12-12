---- MODULE ExceptMissing ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = [a |-> 1]
Next == x' = [x EXCEPT !.b = 2, !.a = @ + 1] /\ x.a < 3
r == [a |-> 1]
f == [i \in 1..2 |-> i]
ASSUME PrintT([r EXCEPT !.c = 3])
ASSUME PrintT([f EXCEPT ![3] = 3, ![1] = 0])
ASSUME PrintT([<<1,2>> EXCEPT ![3] = 3])
ASSUME PrintT([("a" :> 1) EXCEPT !["b"] = 3])
ASSUME PrintT([[i \in Nat |-> i] EXCEPT ![-1] = 3][2])
====

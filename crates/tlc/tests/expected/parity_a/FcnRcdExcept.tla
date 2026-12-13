---- MODULE FcnRcdExcept ----
EXTENDS Naturals, TLC
f == ("b" :> 1) @@ ("a" :> 2)
ASSUME PrintT([f EXCEPT ![1] = 1])
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====

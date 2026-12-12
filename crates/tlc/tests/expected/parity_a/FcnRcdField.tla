---- MODULE FcnRcdField ----
EXTENDS Naturals, TLC
f == ("b" :> 1) @@ ("a" :> 2)
ASSUME PrintT(f.zz)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====

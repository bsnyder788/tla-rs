---- MODULE D ----
EXTENDS Naturals, TLC, Sequences
f1 == (1 :> "a") @@ (2 :> "b")
f2 == 1 :> "a"
f3 == (2 :> "a") @@ (3 :> "b")
f4 == [x \in 1..2 |-> x]
f5 == [f4 EXCEPT ![1] = 5]
f6 == <<1, 2>>
f7 == [a |-> 1, b |-> 2]
f8 == [x \in {1, 2} |-> x]
f9 == [f1 EXCEPT ![1] = "z"]
f10 == (3 :> "a") @@ (1 :> "b") @@ (2 :> "c")
f11 == [x \in {2,3} |-> x]
f12 == [x \in 2..3 |-> x]
f13 == f1 @@ (3 :> "c")
f14 == SelectSeq(<<1,2,3>>, LAMBDA x: x > 1)
f15 == Append(f1, "c")
f16 == [x \in DOMAIN f1 |-> 0]
ASSUME PrintT(<<DOMAIN f1, DOMAIN f2, DOMAIN f3, DOMAIN f4, DOMAIN f5, DOMAIN f6, DOMAIN f7, DOMAIN f8, DOMAIN f9, DOMAIN f10, DOMAIN f11, DOMAIN f12, DOMAIN f13, DOMAIN f15, DOMAIN f16>>)
ASSUME PrintT(<<f1, f2, f3, f4, f5, f6, f8, f9, f10, f11, f12, f13, f15, f16>>)
ASSUME PrintT(<<DOMAIN [f1 EXCEPT ![2] = "q"], DOMAIN (f2 @@ f2), DOMAIN Tail(<<1,2,3>>), DOMAIN SubSeq(<<1,2,3>>, 2, 3), DOMAIN f14>>)
====

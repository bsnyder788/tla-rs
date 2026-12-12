---- MODULE LambdaNumeral ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ (x < 2 \/ Len(SelectSeq(<<1>>, LAMBDA y : 1)) = 1)
====

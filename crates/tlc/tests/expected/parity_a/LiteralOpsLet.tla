---- MODULE LiteralOpsLet ----
EXTENDS Naturals, Sequences, TLC
ASSUME PrintT(LET K(p, q) == "k" IN SortSeq(<<1, 2>>, K))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====

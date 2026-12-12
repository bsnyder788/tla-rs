---- MODULE OpValueString ----
EXTENDS Naturals, Sequences, TLC
F(a) == a + 1
G(a) == 2
ASSUME PrintT(SelectSeq(<<1>>, F))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====

---- MODULE InstSubst ----
EXTENDS Naturals, Sequences, TLC
F(a) == 1
M == INSTANCE InstSubstInner WITH Op <- F
N == INSTANCE InstSubstInner WITH Op <- LAMBDA z : "q"
ASSUME PrintT(<<M!Use, N!Use>>)
ASSUME PrintT(M!Sel)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====

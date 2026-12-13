---- MODULE LiteralOps ----
EXTENDS Naturals, Sequences, TLC
F(a) == 1
H(a) == "s"
I == INSTANCE LiteralOpsInst
Op3(G(_)) == G(PrintT("not evaluated"))
ApplyN(G(_)) == G(1) + G(2)
ASSUME PrintT(F(PrintT("not evaluated")))
ASSUME PrintT(Op3(LAMBDA z : 7))
ASSUME PrintT(Op3(F))
ASSUME PrintT(LET K(q) == 3 IN Op3(K))
ASSUME PrintT(ApplyN(F))
ASSUME PrintT(ApplyN(I!F))
ASSUME PrintT(SelectSeq(<<1>>, LAMBDA a : (1)))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====

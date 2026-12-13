---- MODULE InstSubstInner ----
EXTENDS Sequences
CONSTANT Op(_)
Use == Op(42)
Sel == SelectSeq(<<1>>, Op)
====

---- MODULE OverrideChoose ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ (x < 2 \/ (Len(SelectSeq(<<1>>, LAMBDA z : (CHOOSE y \in {} : TRUE) = 1)) = 1))
====

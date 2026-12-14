---- MODULE LevelBoundInst ----
\* An instantiated module's CONSTANT x named like the root VARIABLE x makes
\* the instance's L state-level for getLevelBound.
EXTENDS TLC
VARIABLE x
I == INSTANCE LevelBoundInstM WITH x <- 1
Init == x = 0 /\ I!L
Next == UNCHANGED x
====

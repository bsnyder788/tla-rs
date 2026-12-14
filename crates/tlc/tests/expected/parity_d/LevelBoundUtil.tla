---- MODULE LevelBoundUtil ----
\* getLevelBound's by-name check covers bound identifiers too: the bound x
\* is named like LevelBoundExt's VARIABLE x, so C is state-level (not
\* evaluated at startup).
EXTENDS TLC
C == PrintT("C evaluated") /\ \A x \in {1}: x = 1
====

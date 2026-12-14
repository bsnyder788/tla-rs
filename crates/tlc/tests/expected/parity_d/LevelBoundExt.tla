---- MODULE LevelBoundExt ----
EXTENDS LevelBoundUtil
VARIABLE x
Init == x = 0 /\ C
Next == UNCHANGED x
====

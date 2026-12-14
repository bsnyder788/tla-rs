---- MODULE LevelBoundInstM ----
EXTENDS TLC
CONSTANT x
L == PrintT("L evaluated") /\ x = 1
====

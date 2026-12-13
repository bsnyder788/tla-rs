---- MODULE JsonRecordArray ----
EXTENDS Naturals, Sequences, TLC, Json
ASSUME PrintT(ToJsonArray([a |-> 1]))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====

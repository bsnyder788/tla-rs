---- MODULE MVR ----
EXTENDS Naturals, Sequences, TLC, TLCExt
S == {TLCModelValue("v" \o ToString(i)) : i \in 1..32769}
VARIABLE x
Init == x = 0
Next == UNCHANGED x
ASSUME S # {}
====

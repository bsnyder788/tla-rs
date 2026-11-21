---- MODULE QPost ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == x < 3
Post == PrintT("post")
====

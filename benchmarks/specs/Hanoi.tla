---- MODULE Hanoi ----
\* Towers of Hanoi with sequences: 3^D states (Sequences module operators).
EXTENDS Naturals, Sequences
CONSTANT D
VARIABLE towers
Init == towers = << [i \in 1..D |-> i], <<>>, <<>> >>
\* IF (not \/): TLC enumerates disjunctions inside actions branch by branch,
\* so `towers[to] = <<>> \/ Head(...) < Head(towers[to])` would apply Head to <<>>.
CanMove(from, to) == /\ towers[from] # <<>>
                     /\ IF towers[to] = <<>> THEN TRUE
                        ELSE Head(towers[from]) < Head(towers[to])
Move(from, to) == /\ CanMove(from, to)
                  /\ towers' = [towers EXCEPT ![from] = Tail(@),
                                              ![to] = <<Head(towers[from])>> \o @]
Next == \E from, to \in 1..3 : from # to /\ Move(from, to)
NotSolved == Len(towers[3]) < D + 1
====

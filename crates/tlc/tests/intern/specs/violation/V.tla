---- MODULE V ----
EXTENDS Naturals, TLC
CONSTANTS Procs, N
VARIABLES pc, n
Init == pc = [p \in Procs |-> "idle"] /\ n = 0
Go(p) == /\ pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "busy"] /\ n' = n + 1
Done(p) == /\ pc[p] = "busy" /\ pc' = [pc EXCEPT ![p] = "idle"] /\ UNCHANGED n
Next == \E p \in Procs : Go(p) \/ Done(p)
Spec == Init /\ [][Next]_<<pc, n>>
Inv == n < N /\ TLCGet("level") < 10
Alias == [pc |-> pc, n |-> n, lvl |-> TLCGet("level")]
Sym == Permutations(Procs)
====

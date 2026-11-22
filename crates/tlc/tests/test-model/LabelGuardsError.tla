---- MODULE LabelGuardsError ----
\* A guard pc[self] = "a" whose left side is an integer for one process: TLC's
\* equality error must be reported (the guard cannot be skipped as false).
EXTENDS Naturals
VARIABLES pc
Procs == {<<"p", 1>>, <<"q", 1>>}
Init == pc = [p \in Procs |-> IF p = <<"q", 1>> THEN 7 ELSE "a"]
A(self) == /\ pc[self] = "a"
           /\ pc' = [pc EXCEPT ![self] = "b"]
Next == \E self \in Procs : A(self)
====

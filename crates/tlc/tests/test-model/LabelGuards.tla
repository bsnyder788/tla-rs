---- MODULE LabelGuards ----
\* Process steps guarded by pc[self] = "label" (actions whose guard is false are
\* skipped without being evaluated; the state space must be the same).
EXTENDS Naturals
VARIABLES pc, x
Procs == {<<"p", 1>>, <<"p", 2>>, <<"q", 1>>}
Init == pc = [p \in Procs |-> "a"] /\ x = 0
A(self) == /\ pc[self] = "a"
           /\ pc' = [pc EXCEPT ![self] = "b"]
           /\ x' = x + 1
B(self) == /\ pc[self] = "b"
           /\ pc' = [pc EXCEPT ![self] = "c"]
           /\ UNCHANGED x
Next == \/ \E self \in Procs : A(self)
        \/ \E self \in Procs : B(self)
====

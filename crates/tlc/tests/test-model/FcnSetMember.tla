---- MODULE FcnSetMember ----
\* TypeOK-style x \in [D -> R] is tested without building the set of functions
\* (eval::eval_in); a value that is not a function is TLC's error, which shows the set.
EXTENDS Naturals
VARIABLES f, g
Procs == {<<"p", 1>>, <<"p", 2>>}
Init == f = [p \in Procs |-> FALSE] /\ g = 0
Next == /\ g < 2
        /\ f' = [f EXCEPT ![<<"p", 1>>] = ~@]
        /\ g' = g + 1
TypeOK == /\ f \in [Procs -> BOOLEAN]
          /\ g \in Nat
Bad == g \in [Procs -> BOOLEAN]
====

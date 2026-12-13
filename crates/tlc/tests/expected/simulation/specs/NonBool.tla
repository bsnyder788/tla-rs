---- MODULE NonBool ----
\* Simulation: CONSTRAINT, ACTION_CONSTRAINT, INVARIANT and action PROPERTY
\* predicates that evaluate to a non-boolean (port-only test spec, see
\* tests/simulation_reporting.rs).
EXTENDS Integers
VARIABLES x
Init == x \in 1..3
Next == x' = x + 1
Spec == Init /\ [][Next]_x
F(a) == {}
ActCons == F(x')
InitInv == F(x)
Inv == IF x > 4 THEN {} ELSE TRUE
Act == IF x' > 4 THEN {} ELSE TRUE
Prop == [][Act]_x
====

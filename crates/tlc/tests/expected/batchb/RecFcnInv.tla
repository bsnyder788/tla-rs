---- MODULE RecFcnInv ----
\* The level of a recursive function definition is that of its body: Inv is
\* a state predicate, evaluated (and printing) for every state.
EXTENDS Naturals, TLC
VARIABLES x
Init == x = 2
Next == UNCHANGED x
g[i \in 0..5] == [j \in 0..i |-> IF j = 0 THEN 0 ELSE g[i][j-1]+x]
Inv == /\ Print("A", TRUE)
       /\ g[3][1] = 2
       /\ (1..2) = 1
====

---- MODULE LevelBoundRoot ----
\* Bound identifiers, operator parameters, LET definitions named like the
\* root VARIABLE x (declared later) make a definition state-level for
\* getLevelBound; y does not, nor an unreferenced bound x (K).
EXTENDS TLC, Naturals
D == PrintT("D evaluated") /\ \A x \in {1}: x = 1
E(x) == x + 1
F == PrintT("F evaluated") /\ E(2) = 3
G == PrintT("G evaluated") /\ LET x == 1 IN x = 1
H == PrintT("H evaluated") /\ {x \in {1,2} : x > 1} = {2}
K == PrintT("K evaluated") /\ (CHOOSE x \in {1} : TRUE) = 1
Y == PrintT("Y evaluated") /\ \A y \in {1}: y = 1
VARIABLE x
Init == x = 0 /\ D /\ F /\ G /\ H /\ K /\ Y
Next == UNCHANGED x
====

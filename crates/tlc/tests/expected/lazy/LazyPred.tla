---- MODULE LazyPred ----
\* SetPredValue: its toString (-terse, or when it cannot be enumerated)
\* and the error of member when deciding membership fails.
EXTENDS Naturals, TLC
VARIABLE s
Init == /\ s = {x \in 1..3 : x > 1}
        /\ PrintT(<<{<<p, q>> \in (1..2) \X (1..2) : p < q}, {x \in Nat : x > 1},
                    [a |-> {y \in SUBSET Nat : TRUE}]>>)
InitM == s = {x \in 1..3 : x > 1}
Next == s' = {x \in s : x > 2}
Inv == s # {3}
Member == 1 \notin {x \in Nat : x \div (x - 1) = 1}
====

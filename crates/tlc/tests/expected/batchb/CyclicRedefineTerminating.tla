---- MODULE CyclicRedefineTerminating ----
\* A cyclic redefinition F <- RF whose recursion leaves through a guard:
\* TLC resolves F in RF to RF again and the recursion ends at 0. I and A
\* do so in the initial predicate and the next-state action (enumerated).
EXTENDS Naturals
VARIABLE x, y
Ap(G(_), n) == G(n)
F(n) == 100
RF(n) == IF n = 0 THEN 0 ELSE F(n-1) + 1
H(n) == 100
RH(n) == IF n = 0 THEN 0 ELSE Ap(H, n-1) + 2
I(n) == y = 7
RI(n) == IF n = 0 THEN y \in {1, 2} ELSE I(n-1)
A(n) == y' = y
RA(n) == IF n = 0 THEN y' = 3 - y ELSE A(n-1)
Init == x = F(3) /\ I(2)
Next == x < 10 /\ x' = x + H(1) /\ A(2)
Inv == x \in {3, 5, 7, 9, 11}
====

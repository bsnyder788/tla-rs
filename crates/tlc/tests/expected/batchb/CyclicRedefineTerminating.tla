---- MODULE CyclicRedefineTerminating ----
\* A cyclic redefinition F <- RF whose recursion leaves through a guard:
\* TLC resolves F in RF to RF again and the recursion ends at 0.
EXTENDS Naturals
VARIABLE x
Ap(G(_), n) == G(n)
F(n) == 100
RF(n) == IF n = 0 THEN 0 ELSE F(n-1) + 1
H(n) == 100
RH(n) == IF n = 0 THEN 0 ELSE Ap(H, n-1) + 2
Init == x = F(3)
Next == x < 10 /\ x' = x + H(1)
Inv == x \in {3, 5, 7, 9, 11}
====

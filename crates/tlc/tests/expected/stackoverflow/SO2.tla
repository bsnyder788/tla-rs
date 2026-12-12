---- MODULE SO2 ----
EXTENDS Naturals
CONSTANT Mode
VARIABLE x
RECURSIVE A(_)
A(n) == A(n + 1) \/ x' = n
Ap(F(_), n) == F(n)
RECURSIVE H(_)
H(n) == Ap(H, n + 1) + 1
Init == x = CASE Mode = "let" -> (LET RECURSIVE G(_) G(n) == G(n + 1) + 1 IN G(0))
              [] Mode = "letf" -> (LET g[n \in Nat] == g[n + 1] + 1 IN g[0])
              [] Mode = "ho" -> H(0)
              [] OTHER -> 0
Next == IF Mode = "act" THEN A(0) ELSE x' = x
====

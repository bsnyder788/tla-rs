---- MODULE SO3 ----
EXTENDS Naturals
CONSTANT Mode
VARIABLE x
RECURSIVE A(_), B(_)
A(n) == B(n + 1) + 1
B(n) == A(n * 1) + 1
RECURSIVE Z
Z == Z + 1
Init == x = CASE Mode = "mutual" -> A(0)
              [] Mode = "letmutual" -> (LET RECURSIVE P(_), Q(_)
                                            P(n) == Q(n) + 1
                                            Q(n) == P(n) + 1 IN P(0))
              [] Mode = "let0" -> (LET RECURSIVE y  y == y + 1 IN y)
              [] Mode = "zero" -> Z
              [] Mode = "letfn" -> (LET h[n \in Nat] == IF n < 0 THEN 0 ELSE h[n + 1] IN h[0])
              [] OTHER -> 0
Next == x' = x
====

---- MODULE LambdaCache ----
\* TLC converts a lazily represented function (FcnLambdaValue) to an explicit
\* one once (toFcnRcd caches the FcnRcdValue): the Print in its body runs once
\* per element, however often the function is compared or printed.
EXTENDS TLC, Naturals
VARIABLE v
F == [x \in {y \in 1..3 : TRUE} |-> Print(<<"F", x>>, x)]
ASSUME LET H == [x \in {y \in 1..2 : TRUE} |-> Print(<<"H", x>>, x)]
       IN /\ H = [x \in 1..2 |-> x]
          /\ H # [x \in 1..2 |-> x + 1]
          /\ ToString(H) = "<<1, 2>>"
          /\ H = H
          /\ DOMAIN H = {1, 2}
Init == v = 0
Next == v' = (v + 1) % 3
Inv == /\ F = F
       /\ F = [x \in 1..3 |-> x]
       /\ F[v + 1] = v + 1
====

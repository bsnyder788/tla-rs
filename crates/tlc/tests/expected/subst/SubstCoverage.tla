---- MODULE SubstCoverage ----
\* Coverage counts the body of D under each reference to C (C <- D) and of
\* Bar under each reference to Foo (Foo <- Bar).
EXTENDS Naturals, FiniteSets
CONSTANT C
VARIABLE x
D == {y \in 1..4 : y > 1}
Foo == 7
Bar == {y \in 1..3 : y # 2}
Init == x = Cardinality(C) + Cardinality(Foo)
Next == x < 10 /\ x' = x + Cardinality(C) - Cardinality(Foo) + 1
====

---- MODULE SubstRecord ----
\* C <- D yields a fresh (unnormalized) record at each reference: ToString
\* prints its fields in the order D writes them; D's startup value is
\* normalized.
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
Foo(a) == a
D == [b |-> 1, a |-> {[d |-> 1, c |-> 2]}]
Init == x = 0 /\ PrintT(<<ToString(C), ToString(D)>>)
Next == x' = 1 /\ x = 0 /\ PrintT(<<ToString(C), ToString(D)>>)
====

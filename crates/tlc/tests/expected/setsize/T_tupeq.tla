---- MODULE T_tupeq ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => (1..30 \X {1}) = (1..30 \X {1}))
====

---- MODULE T_atat ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 1 => DOMAIN ([i \in 1..30 |-> i] @@ [i \in 31..32 |-> i]) /= {})
====

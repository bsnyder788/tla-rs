---- MODULE SO ----
EXTENDS Naturals
CONSTANT Mode
VARIABLE x
RECURSIVE R(_), R2(_)
R(n) == R(n + 1) + 1  R2(n) == IF n < 0 THEN 0 ELSE R2(n + 1) + 1
f[n \in Nat] == f[n + 1] + 1
Bad == IF Mode = "fcn" THEN f[0] ELSE R(0)
C == IF Mode = "const" THEN R(0) ELSE 0
ASSUME Mode = "assume" => R(0) = 0
Init == /\ x = IF Mode \in {"init", "fcn"} THEN Bad ELSE 0
        /\ C = 0
Next == x' = IF Mode = "next" /\ x = 2 THEN R(0) ELSE (x + 1) % 5
Inv == (Mode = "inv0" \/ (Mode = "inv" /\ x = 3)) => R(0) > 0
Live == Mode = "live" => <>(R2(x) > 0)
Spec == Init /\ [][Next]_x
LiveR == <>(R(x) > 0)
====

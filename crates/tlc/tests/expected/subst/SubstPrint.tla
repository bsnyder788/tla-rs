---- MODULE SubstPrint ----
\* `CONSTANT C <- D`: every reference to C evaluates D's body (Print runs
\* each time); a reference to D itself uses the value computed at startup.
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
D == Print("eval D", 1)
Init == x = C
Next == x < 3 /\ x' = x + C /\ PrintT(<<"next", D>>)
====

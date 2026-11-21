---- MODULE AssertString ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ Assert(x < 1, "a \"quoted\" word, a backslash \\ and a message longer than eighty columns in all")
====

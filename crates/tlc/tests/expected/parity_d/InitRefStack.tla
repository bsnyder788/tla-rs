---- MODULE InitRefStack ----
\* The call stack of a failed initial predicate: Java's init Actions are the
\* bodies of the definitions the specification's conjuncts name (I2's body,
\* the reference to Init), and separate predicates (no conjunction frame).
EXTENDS Naturals
VARIABLES x, y
Init == /\ x = 0
        /\ y = 0
I2 == Init
Spec == I2 /\ [][x' = x /\ y' = y]_<<x, y>> /\ 42 = "abc"
====

---- MODULE B ----
EXTENDS Naturals, Sequences, TLC, FiniteSets, TLCExt
CONSTANT P
VARIABLE x, y
I == INSTANCE Inner WITH k <- 2
Init == x = [name |-> "hello", zz |-> 1] /\ y = TLCModelValue("mv1")
Next == x' = [x EXCEPT !.zz = (@ + 1) % 3] /\ y' = IF x.zz = 2 THEN P ELSE TLCModelValue("mv2") /\ PrintT(<<"str", x>>)
Inv == I!Foo("a") # "zzz"
====

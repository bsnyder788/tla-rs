---- MODULE PostWorkers ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x \in 1..200
Next == x' = x + 1000
Inv == x < 1000
Post == PrintT(<<"post", IF "console" \in DOMAIN CounterExample
                        THEN CounterExample.console ELSE "none">>)
====

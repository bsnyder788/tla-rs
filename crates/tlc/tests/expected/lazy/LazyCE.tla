---- MODULE LazyCE ----
EXTENDS LazyState, TLC, TLCExt
Post == PrintT(CounterExample) /\ PrintT(ToTrace(CounterExample))
====

---- MODULE W ----
EXTENDS Integers, Sequences, TLC
CONSTANTS Vals, S
VARIABLES q, t
Init == q = <<>> /\ t = 0
Put == \E v \in Vals : Len(q) < 3 /\ S = "s" /\ q' = Append(q, v) /\ t' = t + 1
Take == q # <<>> /\ q' = Tail(q) /\ t' = t + 1
Next == Put \/ Take
Inv == t < 1000 /\ TLCGet("config").mode \in {"simulate", "generate"}
====

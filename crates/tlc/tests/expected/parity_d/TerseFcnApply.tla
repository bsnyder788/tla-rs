---- MODULE TerseFcnApply ----
\* -terse: the function of a failed application prints symbolically
\* (FcnLambdaValue.toString without TLCGlobals.expand), its domain converted.
EXTENDS Integers, TLC
ASSUME LET f == [ n \in (-3..0 \cup 0..3) |-> n ] IN f[99] = 1
====

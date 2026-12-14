---- MODULE TerseCupEq ----
\* -terse: SetCupValue.equals converts (enumerates) itself regardless of
\* TLCGlobals.expand, and fails before the equality error is formatted.
EXTENDS Integers, TLC
ASSUME ({0} \cup Nat) = Nat
====

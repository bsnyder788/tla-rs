---- MODULE F ----
\* SUBSET (1..3) \subseteq (1..4) fails on the element {}. In the
\* CallStackTool replay the failure leaves SubsetValue.isSubsetEq, whose
\* value has a source, as a FingerprintException: "unable to fingerprint".
EXTENDS Integers
VARIABLE b
Init == b = TRUE
Next == b' = /\ (SUBSET (1..3)) \subseteq (1..4)
Inv == b = TRUE
====

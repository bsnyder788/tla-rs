---- MODULE TerseSubsetEq ----
\* -terse: SubsetValue.equals converts itself; the SetEnumValue then reports
\* the incomparable value and prints itself enumerated.
EXTENDS Integers, TLC
ASSUME SUBSET {1, 2} = Nat
====

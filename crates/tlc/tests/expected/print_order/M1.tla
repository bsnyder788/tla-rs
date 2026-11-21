---- MODULE M1 ----
EXTENDS Naturals, TLC, M2
M1a == PrintT("M1a")
M1b == M2a + 1
====

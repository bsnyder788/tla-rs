---------------------------- MODULE XmlProofs ----------------------------
\* Theorems and proofs of all kinds, for the XML exporter tests.
CONSTANTS S, T
VARIABLE x

Def1 == S = T
Def2(a) == a = S

THEOREM Thm1 == S = S
  OBVIOUS

THEOREM Thm2 == ASSUME NEW c \in S, NEW VARIABLE v, NEW ACTION A
                PROVE  c = c
  PROOF OMITTED

THEOREM Thm3 == S = T => T = S
<1>1. SUFFICES ASSUME S = T PROVE T = S
  BY Def1
<1>2. T = S
  BY <1>1 DEF Def1, Def2
<1> DEFINE Q == 1
<1>3. CASE S = T
  BY ONLY <1>2
<1>4. HAVE S = T
<1>5. TAKE a \in S
<1>6. WITNESS 1 \in S
<1>7. PICK b \in S : b = b
  OBVIOUS
<1>8. S = T
<1>9. @ = T
<1> USE Def1 DEF Def2
<1> HIDE DEF Def2
<1>10. ASSUME NEW d \in T PROVE d = d
  <2>1. d = d
    OBVIOUS
  <2> QED BY <2>1
<1> QED
  BY <1>2, <1>8, Thm1 DEF Def1

LEMMA lem == \A z \in S : z = z
COROLLARY TRUE
AXIOM ax == TRUE
USE Thm1 DEF Def1
HIDE DEF Def2
=============================================================================

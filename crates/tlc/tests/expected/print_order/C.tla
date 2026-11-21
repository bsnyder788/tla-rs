---- MODULE C ----
EXTENDS Naturals, TLC
VARIABLE x, y
Init == /\ PrintT(<<"init", RandomElement(1..1000)>>) /\ x = 0 /\ y = 0
A1 == /\ x < 5
      /\ PrintT(<<"A1", x, RandomElement(1..1000)>>)
      /\ x' = x + 1
      /\ y' = y
A2 == /\ x = 2
      /\ PrintT(<<"A2", x, RandomElement(1..1000)>>)
      /\ x' = x + 1
Next == A1 \/ A2
====

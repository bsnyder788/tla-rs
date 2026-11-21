---- MODULE R ----
EXTENDS Naturals, TLC, M1
CONSTANT N
VARIABLE x
LOCAL INSTANCE Q
Ra == PrintT("Ra")
Rv == PrintT("Rv") /\ x = 1
Rf[i \in 1..2] == PrintT(<<"Rf", i>>)
Rg == [i \in 1..2 |-> PrintT(<<"Rg", i>>)]
Rbad == PrintT("Rbad") /\ 1 + "a"
Rn == PrintT(<<"Rn", N>>)
Rt == TLCGet(42)
Rr == RandomElement(1..1000)
Rarg(a) == PrintT(<<"Rarg", a>>)
PI == INSTANCE P WITH K <- 5
QI == INSTANCE Q
---- MODULE Inner ----
Ia == PrintT("Ia")
====
Rz == PrintT("Rz")
Init == x = Rr /\ PrintT(<<"init", Rr, Qb, Rt>>)
Next == UNCHANGED x
====

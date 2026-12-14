---- MODULE PInst ----
\* Behavior specs, invariants and properties taken from a parameterized
\* INSTANCE whose parameter stands for a state variable (suite/test61), and
\* from parameterized operators of the root module. The port used to
\* evaluate such an argument once (in the first state) and reuse its value.
EXTENDS Naturals
VARIABLE y
IM(x) == INSTANCE PInstM
JM == INSTANCE PInstM WITH x <- y
NM(w) == INSTANCE PInstN
ISpec == IM(y)!Spec
IFSpec == IM(y)!FSpec
IDSpec == IM(y)!DSpec
ISpec2 == IM(y)!Spec2
JDSpec == JM!DSpec
NSpec == NM(y)!Spec
IInit == IM(y)!Init
INext == IM(y)!Next
PSpec(v) == v = 0 /\ [][v' = (v + 1) % 4]_v
RSpec == PSpec(y)
PFSpec(v) == PSpec(v) /\ WF_v(v' = (v + 1) % 4)
RFSpec == PFSpec(y)
ITypeOK == IM(y)!TypeOK
ISmall == IM(y)!Small
NInv == NM(y)!Inv
ILive == IM(y)!Live
INever == IM(y)!Never
IStepOK == IM(y)!StepOK
LProp == LET P(a) == []<>(a = 0) IN P(y)
DNever == <>[](y = 3)
====

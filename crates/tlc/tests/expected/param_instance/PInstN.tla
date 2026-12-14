---- MODULE PInstN ----
VARIABLE w
IM2(x) == INSTANCE PInstM
Spec == IM2(w)!Spec
Inv == IM2(w)!Small
====

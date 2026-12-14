---- MODULE LazyOpArgs ----
\* An operator argument (OpDefNode or LAMBDA) is applied with lazy arguments
\* (Tool.evalAppl: getOpContext), so priming a parameter re-evaluates the
\* argument expression in the next state; the body is evaluated in the
\* caller's states (Github858).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x < 2
F(v) == v'
G(val) == F(val)
H(Op(_), val) == Op(val)
K(Op(_,_), val) == Op(0, val)
K2(Op(_,_), val) == LET o == 0 IN Op(o, val)
S(Op(_)) == Op(0)
Alias == [x |-> x, f |-> F(x), g |-> G(x), h |-> H(F, x),
  l |-> H(LAMBDA v: v', x), k |-> K(LAMBDA o, v: v', x),
  c |-> K2(LAMBDA o, v: v', x),
  d |-> K(LAMBDA o, v: [n \in {1} |-> v'], x),
  s |-> S(LAMBDA o: x' + o)]
Inv == x < 2
====

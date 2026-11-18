------------------------------ MODULE LazyState ------------------------------
\* Lazily represented sets kept in states: TLC stores SubsetValue,
\* SetOfFcnsValue, SetOfRcdsValue, SetOfTuplesValue, UnionValue, SetCupValue,
\* SetCapValue, SetDiffValue, SetPredValue and IntervalValue as they are and
\* fingerprints them through their (cached) enumeration.
EXTENDS Naturals

VARIABLES x, sub, subBig, fcns, fcnsBig, rcds, rcdsBig, tup, tupBig, uni, cup,
          cap, dif, prd, itv, nest, fcn

vars == <<x, sub, subBig, fcns, fcnsBig, rcds, rcdsBig, tup, tupBig, uni, cup,
          cap, dif, prd, itv, nest, fcn>>

Vals(n) ==
    /\ sub' = SUBSET (1..(n + 1))
    /\ subBig' = SUBSET (1..(n + 7))
    /\ fcns' = [1..(n + 1) -> BOOLEAN]
    /\ fcnsBig' = [1..(n + 11) -> BOOLEAN]
    /\ rcds' = [a : 1..(n + 1), b : {"s"}]
    /\ rcdsBig' = [a : 1..50, b : 1..(40 + n)]
    /\ tup' = (1..2) \X {n}
    /\ tupBig' = (1..50) \X (1..(40 + n))
    /\ uni' = UNION {1..2, {n, 7}}
    /\ cup' = (1..n) \cup {7}
    /\ cap' = (1..5) \cap (n..9)
    /\ dif' = (1..5) \ {n}
    /\ prd' = {i \in 1..6 : i % 2 = n % 2}
    /\ itv' = n..(n + 3)
    /\ nest' = << SUBSET (1..(n + 7)), [f |-> [1..(n + 11) -> BOOLEAN]],
                  {SUBSET (1..(n + 7))} >>
    /\ fcn' = [i \in 1..2 |-> SUBSET (1..(n + 6 + i))]

Init == /\ x = 0
        /\ sub = {} /\ subBig = {} /\ fcns = {} /\ fcnsBig = {} /\ rcds = {}
        /\ rcdsBig = {} /\ tup = {} /\ tupBig = {} /\ uni = {} /\ cup = {}
        /\ cap = {} /\ dif = {} /\ prd = {} /\ itv = {} /\ nest = {}
        /\ fcn = {}

Next == /\ x < 3
        /\ x' = x + 1
        /\ Vals(x)

\* Keeps the lazy values of the predecessor (UNCHANGED shares them).
Stutter == /\ x = 2
           /\ x' = 10
           /\ UNCHANGED <<sub, subBig, fcns, fcnsBig, rcds, rcdsBig, tup, tupBig,
                          uni, cup, cap, dif, prd, itv, nest, fcn>>

Spec == Init /\ [][Next \/ Stutter]_vars

Inv == x # 10

\* Uses the stored lazy values.
Use == x > 0 => /\ {1} \in sub
                /\ [i \in 1..x |-> TRUE] \in fcns
                /\ \E r \in rcdsBig : r.b = 40
                /\ <<50, 40>> \in tupBig
                /\ 7 \in uni
=============================================================================

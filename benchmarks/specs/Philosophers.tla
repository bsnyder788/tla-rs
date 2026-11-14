---- MODULE Philosophers ----
\* Dining philosophers with a function-valued state and set operations.
EXTENDS Naturals, FiniteSets
CONSTANT N
VARIABLES state, forks
P == 0..(N-1)
Left(p) == p
Right(p) == (p + 1) % N
Init == /\ state = [p \in P |-> "thinking"]
        /\ forks = [f \in P |-> N]
Hungry(p) == /\ state[p] = "thinking"
             /\ state' = [state EXCEPT ![p] = "hungry"]
             /\ UNCHANGED forks
TakeLeft(p) == /\ state[p] = "hungry"
               /\ forks[Left(p)] = N
               /\ forks' = [forks EXCEPT ![Left(p)] = p]
               /\ UNCHANGED state
TakeRight(p) == /\ state[p] = "hungry"
                /\ forks[Left(p)] = p
                /\ forks[Right(p)] = N
                /\ forks' = [forks EXCEPT ![Right(p)] = p]
                /\ state' = [state EXCEPT ![p] = "eating"]
Release(p) == /\ state[p] = "eating"
              /\ state' = [state EXCEPT ![p] = "thinking"]
              /\ forks' = [f \in P |-> IF forks[f] = p THEN N ELSE forks[f]]
Next == \E p \in P : Hungry(p) \/ TakeLeft(p) \/ TakeRight(p) \/ Release(p)
Exclusion == \A p \in P : state[p] = "eating" => state[Right(p)] # "eating"
Eaters == Cardinality({p \in P : state[p] = "eating"}) <= N \div 2
====

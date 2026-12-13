This prolog text precedes the module and is typeset as a comment.
It contains TLA symbols like x' = x + 1 and words.

-------------------------- MODULE Showcase --------------------------
(***************************************************************************)
(* A boxed multi-line comment.  It mentions Init and Next, the variable    *)
(* "x", a string "abc", a step <2>3a. and some `^\textbf{\TeX}^' text.     *)
(*                                                                         *)
(*   Indented paragraph with aligned columns:                              *)
(*      Foo == 1    \* first                                               *)
(*      Bar == 22   \* second                                              *)
(*                                                                         *)
(* `.  verbatim text   .'  and `~ this is thrown away ~'                   *)
(* ------------------------------------------------------------------      *)
(***************************************************************************)
EXTENDS Naturals, Sequences, TLC

CONSTANTS N,    \* the number of processes
          Procs \* the set of processes

VARIABLES x, y, \* two variables
          z

vars == <<x, y, z>>

\* A one-line comment before a definition.
Init == /\ x = 0
        /\ y \in {1, 2, 3}       \* right comment
        /\ z = [p \in Procs |-> "idle"]   (* another *)

Inc(v) == v + 1    (* a right comment that     *)
                   (* continues on two lines   *)

Next == \/ /\ x < N
           /\ x' = Inc(x)
           /\ UNCHANGED <<y, z>>
        \/ /\ x >= N
           /\ y' = y * 2
           /\ z' = [z EXCEPT ![CHOOSE p \in Procs : TRUE] = "done"]
           /\ x' = x
        \/ LET a == x
               bb == y
           IN  a = bb

Spec == Init /\ [][Next]_vars /\ WF_vars(Next) /\ SF_<<x, y>>(Next)

Sub == x^2 + y^(z) + Len(<<1, 2>>)
F[i \in 1..N] == IF i = 1 THEN 1 ELSE i * F[i-1]
G == CASE x = 1 -> "a"
       [] x = 2 -> "b"
       [] OTHER -> "c"
Nums == \b101 + \o17 + \h17 + 12 + "a string with spaces - and \" quote"

THEOREM Thm == Spec => []TRUE
<1>1. Init => TRUE
  BY DEF Init
<1>2. QED
  <2>1. TRUE
    OBVIOUS
  <2>. QED BY <2>1
-----------------------------------------------------------------------------
Inv == x \in Nat  (*************************************************)
                  (* A right-side multi-line comment block that  *)
                  (* gets shaded.                                *)
                  (*************************************************)
=============================================================================
This epilog follows the module.
\* Modification History

---------------------------- MODULE XmlExprs ----------------------------
(***************************************************************************)
(* Expressions of all kinds, for the XML exporter tests (no EXTENDS, so    *)
(* that the export stays small).                                           *)
(***************************************************************************)
CONSTANTS N, F(_), _ ** _
VARIABLES x, y

\* A record and an EXCEPT with @.
R == [a |-> 1, b |-> "two"]
RS == [a : {1, 2}, b : {"x"}]
Upd(f) == [f EXCEPT !.a = @, !.b = <<@, "y">>, ![1][2] = 3, ![1, 2] = @]

(* Numbers and strings *)
Nums == <<0, 42, \b101, \o17, \hFf, 12345678901234567890, 1.50, 000123.456000>>
Strs == <<"", "a\"b\\c", "tab\there", "line\nbreak", "<&>", "]]>">>

LOCAL Hidden == TRUE

Quant == /\ \A u \in {1, 2}, v \in {3} : u = v
         /\ \E <<p, q>> \in {<<1, 2>>} : p = q
         /\ \A w : w = w
         /\ \E z1, z2 : z1 = z2
         /\ CHOOSE c \in {1} : c = 1
         /\ CHOOSE d : TRUE
         /\ CHOOSE <<e1, e2>> : e1 = e2
         /\ {s \in {1, 2} : s = 1} = {F(t) : t \in {1}}
         /\ [k \in {1} |-> k] = [k2, k3 \in {1} |-> k2]
         /\ CASE x = 1 -> 1 [] x = 2 -> 2 [] OTHER -> 3
         /\ IF x THEN y ELSE ~y
         /\ (x => y) /\ (x <=> y) /\ (x \/ y)

RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE Fact(F(n))

fib[n \in {0, 1, 2}] == IF n = 0 THEN n ELSE fib[F(n)] ** fib[F(F(n))]

Lets == LET a == 1
            RECURSIVE g(_)
            g(m) == g(m)
            h[m \in {1}] == m
        IN <<a, g(1), h[1]>>

Apply(Op(_), v) == Op(v)
Lam == Apply(LAMBDA a : a, 1) = (1 ** 2)

Labeled(a) == \A q \in {a} : lab(q) :: (q = a /\ sub :: TRUE)
Sel == Labeled(1)!lab(2) /\ Labeled(2)!lab(3)!sub /\ Labeled(1)!1

Temporal == /\ [][x' = x]_<<x, y>>
            /\ <><<x' # x>>_x
            /\ WF_x(x' = 1) /\ SF_<<x, y>>(x' = 2)
            /\ (x ~> y) /\ ENABLED (x' = x)
            /\ \EE a1 : a1 = x
            /\ \AA a2 : a2 = x
            /\ x -+-> y
Act == UNCHANGED <<x, y>> /\ ((x' = 1) \cdot (y' = 2))

Sets == /\ (({1} \cup {2}) \cap {3}) \ {4} \subseteq SUBSET UNION {{1}}
        /\ DOMAIN R = {"a"}
        /\ {1} \X {2} \X {3} = {}
        /\ [{1} -> {2}] = {}
        /\ 1 \notin {2}

---- MODULE Inner ----
CONSTANT C
VARIABLE v
Op == <<C, v>>
IOp(a) == a = C
====

I1 == INSTANCE Inner WITH C <- 1, v <- x
I2(p) == INSTANCE Inner WITH C <- p, v <- y
InstUse == I1!Op /\ I2(3)!IOp(2)
INSTANCE Inner WITH C <- N, v <- x

ASSUME Asm == N = N
ASSUME TRUE
=============================================================================

---- MODULE E2 ----
EXTENDS Naturals, TLC, Sequences
VARIABLE x
f1 == (1 :> "a") @@ (2 :> "b")
f4 == [i \in 1..2 |-> IF i = 1 THEN "a" ELSE "b"]
f8 == [i \in {1, 2} |-> IF i = 1 THEN "a" ELSE "b"]
ASSUME PrintT(<<f1 = f4, f4 = f1, f1 = f8, {f1, f4, f8}, f1 = <<"a", "b">>, <<"a", "b">> = f1, Len(f1), f1 \o <<"c">>, Head(f1), DOMAIN Tail(f1)>>)
ASSUME PrintT(<<f1 \in [1..2 -> {"a", "b"}], f1 \in Seq({"a","b"}), {f \in [{1,2} -> {"a"}] : TRUE}, {DOMAIN f : f \in [{1,2} -> {"a"}]}, {DOMAIN f : f \in [1..2 -> {"a"}]}>>)
Init == x \in {f1, f4, f8}
Next == x' = [x EXCEPT ![1] = "c"]
====

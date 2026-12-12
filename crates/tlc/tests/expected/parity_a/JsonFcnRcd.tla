---- MODULE JsonFcnRcd ----
EXTENDS Naturals, Sequences, TLC, Json
f == ("b" :> 1) @@ ("a" :> 2)
g == "a" :> <<1>>
ASSUME PrintT(ToJsonArray(f))
ASSUME PrintT(ToJsonArray(g))
ASSUME PrintT(ToJsonArray([f EXCEPT !["a"] = 5]))
ASSUME PrintT(ToJsonArray(f @@ [c |-> 3]))
ASSUME PrintT(ToJsonArray([c |-> 3] @@ f))
ASSUME PrintT(ToJsonObject(f))
ASSUME PrintT(ToJson(f))
ASSUME PrintT(ToJson(<<f, [c |-> 1, a |-> 2]>>))
ASSUME PrintT(ToJsonArray([x \in {"p", "q"} |-> 1]))
ASSUME PrintT(f = [b |-> 1, a |-> 2])
ASSUME PrintT(JsonDeserialize("JsonIn.json"))
ASSUME PrintT(ToJson(JsonDeserialize("JsonIn.json")))
ASSUME PrintT(<<Len(JsonDeserialize("JsonIn.json").a), Len(JsonDeserialize("JsonIn.json").b[2])>>)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====

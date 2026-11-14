---- MODULE ModulesW_ValueSemanticsAssume ----
\* Rust-port wrapper: checks the assumptions of ValueSemanticsAssume (which has no behavior spec).
EXTENDS ValueSemanticsAssume
VARIABLE zz
Init == zz = 0
Next == zz' = zz
====

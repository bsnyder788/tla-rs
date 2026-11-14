---- MODULE ModulesW_EmptySetEqAssume ----
\* Rust-port wrapper: checks the assumptions of EmptySetEqAssume (which has no behavior spec).
EXTENDS EmptySetEqAssume
VARIABLE zz
Init == zz = 0
Next == zz' = zz
====

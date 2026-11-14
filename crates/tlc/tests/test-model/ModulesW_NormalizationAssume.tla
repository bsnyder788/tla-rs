---- MODULE ModulesW_NormalizationAssume ----
\* Rust-port wrapper: checks the assumptions of NormalizationAssume (which has no behavior spec).
EXTENDS NormalizationAssume
VARIABLE zz
Init == zz = 0
Next == zz' = zz
====

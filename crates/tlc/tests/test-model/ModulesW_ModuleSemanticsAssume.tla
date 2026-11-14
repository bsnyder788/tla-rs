---- MODULE ModulesW_ModuleSemanticsAssume ----
\* Rust-port wrapper: checks the assumptions of ModuleSemanticsAssume (which has no behavior spec).
EXTENDS ModuleSemanticsAssume
VARIABLE zz
Init == zz = 0
Next == zz' = zz
====

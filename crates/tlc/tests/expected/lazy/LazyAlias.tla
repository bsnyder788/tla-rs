---- MODULE LazyAlias ----
EXTENDS LazyState, TLC
Alias == [x |-> x, s |-> subBig, both |-> subBig \cup sub, t |-> tupBig, level |-> TLCGet("level")]
====

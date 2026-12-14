---- MODULE IODeserializeGzip ----
\* IOUtils!IODeserialize (CommunityModules override) errors; the directory
\* of StringDeserialize.vos comes from -DIODeserializeTest.dir.
EXTENDS TLC, IOUtils, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
ASSUME PrintT(IODeserialize(TLCGet("-DIODeserializeTest.dir") \o "/StringDeserialize.vos", TRUE))
====

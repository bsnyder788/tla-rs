# tla-rs: Rust port of the TLA+ tools (tlaplus/tlaplus)

Reference: upstream Java sources at commit `d8fb231de4e4b5d02c1b2ed1ac759c086f694021`
(checked out read-only next to this repo in `../tla-rs-ref/tlaplus`). Java source
paths below are relative to `tlatools/org.lamport.tlatools/`.

## Goal

Identical observable behaviour to Java TLC/SANY: same accepted language, same
state counts, same error codes (EC) and message text, same counterexamples, same
exit codes. Tests are ported from the Java suite so coverage matches.

## Layout

| Rust | Java counterpart |
|------|------------------|
| `crates/tla-front/src/lexer.rs`, `parser.rs`, `ast.rs` | `javacc/tla+.jj`, `tla2sany/parser/*` |
| `crates/tla-front/src/lib.rs` (module loading) | `tla2sany/modanalyzer/*`, `util/FilenameToStream` |
| `crates/tla-front/src/intern.rs` | `util/UniqueString` |
| `crates/tlc/src/ec.rs`, `mp.rs` | `tlc2/output/EC.java`, `MP.java` |
| `crates/tlc/src/config.rs` | `tlc2/tool/impl/ModelConfig.java`, `tla2sany/configuration/*` |
| `crates/tlc/src/value.rs` | `tlc2/value/impl/*` |
| `crates/tlc/src/fp64.rs` | `tlc2/util/FP64.java` |
| `crates/tlc/src/compile.rs`, `ir.rs` | SANY semantic analysis + `tlc2/tool/impl/SpecProcessor` (name resolution) |
| `crates/tlc/src/eval.rs` | `tlc2/tool/impl/Tool.java` (`eval*`) |
| `crates/tlc/src/modules.rs`, `builtins.rs` | `tlc2/module/*.java` (Java overrides of standard modules) |
| `crates/tlc/src/enumerate.rs` | `Tool.getInitStates` / `Tool.getNextStates` |
| `crates/tlc/src/checker.rs` | `tlc2/tool/ModelChecker.java`, `Worker.java`, `TLCTrace.java` |
| `crates/tlc/src/driver.rs`, `main.rs` | `tlc2/TLC.java` |
| `crates/tlc/tests/` | `test/tlc2/**` (JUnit), models in `tests/test-model` (copied from `test-model/`) |

## Parity rules that are easy to get wrong

* **String ordering** is by intern order (`UniqueString.tok`), not lexicographic.
  The lexer interns identifiers and string literals in source order. This affects
  set enumeration order, printing order, record field order and CHOOSE results.
* **Integers are 32-bit**; overflow is an error (`EC.TLC_MODULE_OVERFLOW`).
* **Cross-type comparisons** raise errors (e.g. `1 = "a"`), except untyped model
  values, which compare unequal / sort first.
* **Fingerprints** are FP64 with the exact Java byte sequence (`fingerPrint` of
  each value class); `-fp n` selects the irreducible polynomial.
* **Next-state relation** from `[][N]_v` is `N` only (stuttering is implicit).
* **State counting** follows `Worker.addElement`: every successor increments
  "generated"; constraints are checked before the fingerprint set; invariants only
  on unseen states; implied actions on every transition; deadlock = no successors.
* **Integers overrides Naturals**: when `Integers` is loaded, Java's
  `Integers.java` methods replace the `Naturals.java` ones (different error text
  for `>=`, different `\div` semantics, `tlc2.module.Integers.*` signatures).
* **@Evaluation overrides** (`EvaluatingValue`, e.g. `TLCGetEval`) wrap *every*
  exception in `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE`; `MethodValue` overrides pass
  `EvalException`s through.
* **Lazy operator arguments** (TLC `LazyValue`): arguments are thunks; caching is
  disabled while a partial state is being built.

## Status / roadmap

- [x] Lexer/parser: port of SANY's grammar incl. Unicode, proofs, subexpression
      selectors; 668/672 test-model files parse (the 4 rejects are rejected by SANY too)
- [x] SANY semantic analysis + linter wired into `tlc` (`semantic::sany_report`);
      remaining gaps listed in `docs/SANY_STATUS.md`
- [x] Values, FP64 fingerprints, ordering, normalization rules, printing, pretty-printer
- [x] Standard-module overrides with Java-identical errors (Naturals, Integers,
      Sequences, FiniteSets, TLC, TLCExt (most), Bags, Randomization)
- [x] Name resolution incl. EXTENDS, INSTANCE (params, substitution, LET-level,
      nested modules), LET, RECURSIVE, config overrides (`<-`, `[M]x <- y`, `=`),
      cyclic redefinitions, constant-definition caching
- [x] Init/Next enumeration (TLC order, all-assigned fast path, `\cdot`, lazy
      functions), BFS model checking, invariants, action properties, constraints,
      deadlock, counterexample reconstruction
- [~] Liveness checking (tableau, SCC, fairness): in progress
- [ ] Simulation mode (`java.util.Random`/`RandomGenerator` ports done), DFID
- [ ] Symmetry, VIEW, ALIAS, POSTCONDITION, `-difftrace`, `-continue`
- [ ] Multiple workers, checkpointing
- [x] Error-trace "nested expression" call stacks (`CallStackTool`, incl. freeze-on-error)
- [ ] PlusCal translator (`pcal`) — 83 ported tests ignored
- [ ] Trace-explorer spec generation (TE) — 54 ported tests ignored
- [ ] Json/TransitiveClosure modules, TLCExt Trace/PickSuccessor/TLCDefer

## Known divergences (not yet ported)

* `isNorm` tracking for sets/functions: Java binary-searches only *normalized*
  `SetEnumValue`s (e.g. deep-normalized constant definitions) and scans
  unnormalized ones with `equals`; the port always treats explicit sets as
  normalized, so error text can differ for incomparable members (`etest15`).
* A LAMBDA argument whose body is a numeral (`SelectSeq(s, LAMBDA x : 1)`) is
  passed by Java as the numeral itself (see `ModulesOverrides.tla`).
* EXCEPT on a missing key does not print `TLC_EXCEPT_APPLIED_TO_UNKNOWN_FIELD`.
* compile.rs compiles every definition eagerly, so unbounded quantifiers in
  never-evaluated definitions are rejected (suite test206/219, VoteProof).

## Benchmarks

`crates/tlc/benches/` (criterion, in-process) and `scripts/bench_vs_java.sh`
(end-to-end wall clock against `tla2tools.jar`). See `docs/BENCHMARKS.md`.

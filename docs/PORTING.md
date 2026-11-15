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
| `crates/tla-front/src/semantic.rs` | `tla2sany/semantic/*` (name resolution, generation-time errors, linter) |
| `crates/tla-front/src/generator.rs`, `gen_expr.rs`, `level.rs` | `tla2sany/semantic/Generator.java`, `levelCheck` methods of the semantic nodes |
| `crates/pcal/` (binary `pcal`) | `pcal/*` (`pcal.trans`: PlusCal translator) |
| `crates/tlc/src/ec.rs`, `mp.rs` | `tlc2/output/EC.java`, `MP.java` |
| `crates/tlc/src/config.rs` | `tlc2/tool/impl/ModelConfig.java`, `tla2sany/configuration/*` |
| `crates/tlc/src/value.rs` | `tlc2/value/impl/*` |
| `crates/tlc/src/enumerable.rs`, `ksubset.rs` | `SubsetValue`/`KSubsetValue` enumerators, `Enumerable.Ordering.RANDOMIZED` |
| `crates/tlc/src/vos.rs` | `tlc2/value/ValueOutputStream.java`, `ValueInputStream.java` (`.vos` serialization) |
| `crates/tlc/src/fp64.rs` | `tlc2/util/FP64.java` |
| `crates/tlc/src/compile.rs`, `ir.rs` | SANY semantic analysis + `tlc2/tool/impl/SpecProcessor` (name resolution) |
| `crates/tlc/src/eval.rs` | `tlc2/tool/impl/Tool.java` (`eval*`) |
| `crates/tlc/src/modules.rs`, `builtins.rs` | `tlc2/module/*.java` (Java overrides of standard modules) |
| `crates/tlc/src/enumerate.rs` | `Tool.getInitStates` / `Tool.getNextStates` |
| `crates/tlc/src/checker.rs` | `tlc2/tool/ModelChecker.java`, `Worker.java`, `TLCTrace.java` |
| `crates/tlc/src/liveness/` | `tlc2/tool/liveness/*` (tableau, behavior graph, SCC search, `LiveCheck`) |
| `crates/tlc/src/simulate.rs`, `dfid.rs` | `tlc2/tool/Simulator.java`, `DFIDModelChecker.java` |
| `crates/tlc/src/spec_te.rs` | `tlc2/output/SpecTraceExpressionWriter` & co. (trace-exploration spec generation) |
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

Last updated 2026-11-14.

- [x] Lexer/parser: port of SANY's grammar incl. Unicode, proofs, subexpression
      selectors; 668/672 test-model files parse (the 4 rejects are rejected by SANY too)
- [x] SANY semantic analysis: name resolution, a port of `Generator` (semantic graph,
      subexpression selectors, labels, LET RECURSIVE) and of `levelCheck` (all level
      errors incl. Leibniz checks). 630/632 test-model files give output identical to
      Java SANY. Details and remaining gaps in `docs/SANY_STATUS.md`
- [x] Values, FP64 fingerprints, ordering, normalization (incl. Java's `isNorm`
      tracking for set literals), printing, pretty-printer, `-terse`
      (`TLCGlobals.expand = false`)
- [x] Value APIs used by the Java unit tests: subset/k-subset enumerators and
      random enumerations (Java-identical sequences), `takeExcept`, `toRcd`,
      `elementAt`, `initialize`/`deepNormalize`
- [x] `.vos` value serialization (`ValueOutputStream`/`ValueInputStream`, gzip)
- [x] Standard-module overrides with Java-identical errors (Naturals, Integers,
      Sequences, FiniteSets, TLC, TLCExt (most), Bags, Randomization)
- [x] Name resolution incl. EXTENDS, INSTANCE (params, substitution, LET-level,
      nested modules), LET, RECURSIVE, config overrides (`<-`, `[M]x <- y`, `=`,
      also applied to references from INSTANCE'd modules), cyclic redefinitions,
      constant-definition caching
- [x] Init/Next enumeration (TLC order, all-assigned fast path, `\cdot`, lazy
      functions), BFS model checking, invariants, action properties, constraints,
      deadlock, counterexample reconstruction
- [x] Liveness checking (tableau, behavior graph, SCC search, fairness), incl.
      Java's error behaviour (`TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE`, liveness
      step after a failed next-state evaluation, `CallStackTool` re-run)
- [ ] Periodic liveness checking during model checking (`livenessThreshold`);
      liveness is checked only at the end (suspected cause of the 4
      `examples_*` liveness test failures)
- [x] Simulation mode, DFID
- [x] Symmetry, VIEW, ALIAS, POSTCONDITION, `-difftrace`, `-continue`
- [x] Error-trace "nested expression" call stacks (`CallStackTool`, incl. freeze-on-error)
- [x] PlusCal translator (`crates/pcal`): byte-identical with `pcal.trans` on all
      86 specs in `test-model/pcal` (`scripts/compare_pcal.py`); 80/83 ported tests
      pass, the other 3 are excluded by Java's own build
- [x] Trace-explorer spec generation (SpecTE): output byte-identical to Java apart
      from the timestamp; the binary `.bin` trace (`_TLCTrace`) is not written yet
- [ ] Coverage (`-coverage`): statistics, cost model, and the `coverage` fields of
      `TLCGet("spec")` (16 ported tests ignored, `tlc_set_*` tests fail)
- [ ] `TLCGet("revision")`
- [ ] Multiple workers (`-workers N > 1`), checkpoint/recover (`-recover`)
- [ ] TLC debugger (DAP), distributed TLC, SANY XML exporter
- [ ] Json/TransitiveClosure modules, TLCExt PickSuccessor/TLCDefer

## Test status

Full ported suite (`python3 scripts/run_tests.py --jobs 6 --timeout 120`):
**853 pass, 22 fail, 151 ignored**. Every ignore has a reason; see
`docs/TEST_PORTING.md` (generated) for the per-class inventory. `crates/tla-front`
tests: all pass (`semantic.rs`: 129 pass, 6 ignored).

Remaining failures:

| Area | Tests | Notes |
|---|---|---|
| Coverage / `TLCGet` | `tlc_set_test`, `tlc_set_sim_test`, `tlc_set_multi_sim_test` | need coverage fields in `TLCGet("spec")` and `TLCGet("revision")` |
| Liveness | `examples_buffered_random_access_file_test`, `examples_ewd998_chan_id_test`, `examples_mcewd687a_test`, `examples_mc_distributed_replicated_log_test` | expected temporal violation not reported; likely periodic liveness checking |
| State counts | `constant_context_tlc_cache_test`, `action_composition_b_test`, `evaluating_value_test`, `tlc_get_level_test` (+ its TTrace test), `one_bit_mutex_no_symmetry_test_t_trace_test` | not investigated yet |
| Error reporting | `eval_exception_test` | trace and counts match Java; the nested-expression call stack differs (Java shows the state constraint, Rust the liveness `ENABLED` evaluation) |
| Other | `json_test`, `github866_test`, `github1389_state_guard_test`, `user_module_override_annotation_test`, `constant_operator_configuration_test`, `do_init_functor_invariant_continue_test`, `do_init_functor_invariant_minimal_error_stack_test`, `fingerprint_exception_hang_test` | not investigated yet |

Tests that Java's own build never runs (class name not matching `**/*Test*.java`,
or excluded in `customBuild.xml`) and that fail against Java TLC as well are
ignored via `JAVA_BUILD_EXCLUDED` in `scripts/port_java_tests.py`.

## Known divergences (not yet ported)

* A LAMBDA argument whose body is a numeral (`SelectSeq(s, LAMBDA x : 1)`) is
  passed by Java as the numeral itself (see `ModulesOverrides.tla`).
* EXCEPT on a missing key does not print `TLC_EXCEPT_APPLIED_TO_UNKNOWN_FIELD`.
* Model-value fingerprints use Rust intern ids rather than Java's absolute
  `UniqueString` ids, so traces that depend on fingerprint order can differ
  (`examples/SpanningTree/SpanTree.cfg` in `diff_vs_java.py`).
* `.vos`: Rust de-duplicates by `Arc` pointer/interned string (Java by object
  identity), writes the variable-location field as -1, and its gzip output for
  larger data is valid but not zlib's exact encoding.
* `Value::to_fcn_rcd` has no per-value conversion cache (Java's `assertSame` test
  is ignored).

## Benchmarks

`crates/tlc/benches/` (criterion, in-process) and `scripts/bench_vs_java.sh`
(end-to-end wall clock against `tla2tools.jar`). See `docs/BENCHMARKS.md`.

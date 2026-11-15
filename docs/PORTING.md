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
| `crates/tlc/src/coverage.rs` | `tlc2/tool/coverage/*` (cost model, coverage report) |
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

Last updated 2026-11-15.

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
      Sequences, FiniteSets, TLC, TLCExt (all but CounterExample/ToTrace), Bags,
      Randomization, Json (`json.rs`: Gson-identical output and lenient parser incl.
      error messages), TransitiveClosure!Warshall)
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
- [x] Periodic work during BFS (`AbstractChecker.runTLC`/`doPeriodicWork`):
      progress report and liveness check of the partial behavior graph 3s after
      the start and then every 60s (`livenessThreshold`, `livenessRatio`,
      `-lncheck final|seqfinal|off`), and `AddAndCheckLiveCheck` (unit-test mode
      `LIVENESS_TESTING_IMPLEMENTATION`). The test harness sets the threshold to
      infinity (Java: `Double.MAX_VALUE`) so results never depend on run time.
- [x] Simulation mode, DFID
- [x] Symmetry, VIEW, ALIAS, POSTCONDITION, `-difftrace`, `-continue`
- [x] Error-trace "nested expression" call stacks (`CallStackTool`, incl. freeze-on-error)
- [x] PlusCal translator (`crates/pcal`): byte-identical with `pcal.trans` on all
      86 specs in `test-model/pcal` (`scripts/compare_pcal.py`); 80/83 ported tests
      pass, the other 3 are excluded by Java's own build
- [x] Trace-explorer spec generation (SpecTE): output byte-identical to Java apart
      from the timestamp; the binary `.bin` trace (`_TLCTrace`) is not written yet
- [x] Coverage (`-coverage N`, `crates/tlc/src/coverage.rs`): port of
      `CostModelCreator`/`ActionWrapper`/`OpApplNodeWrapper` over the IR (one wrapper
      per IR node that is an `OpApplNode` in SANY, plus SANY's `$Pair` nodes of
      CASE/records and function definitions), the counting of `Tool.eval*`,
      `getInitStates`/`getNextStates`, `Worker`/`SimulationWorker`, constraints and
      properties, variable statistics (`SyncedHyperLogLog`), the report, and the
      `coverage` fields of `TLCGet("spec")`. Output identical to Java for all
      `test-model/coverage` specs. Like Java's test harness, the ported tests run with
      `-coverage 1` unless the test overrides `doCoverage()`. Gaps: secondary costs
      are only tracked for values created by set constructors (no per-value cost
      model in `Value`); periodic (interval) reports are not printed; invariants are
      not counted in simulation mode; see `COVERAGE_GAPS` in the generator
- [x] `TLCGet("revision")` (as a development build: tag "development", count 0),
      `TLCGet("stats")` in model checking
- [ ] Multiple workers (`-workers N > 1`), checkpoint/recover (`-recover`)
- [ ] TLC debugger (DAP), distributed TLC, SANY XML exporter
- [x] Json/TransitiveClosure modules, TLCExt PickSuccessor/TLCDefer/TLCEvalDefinition
- [ ] TLCExt CounterExample/ToTrace (POSTCONDITION counterexample graph), `-dumpTrace`

## Test status

Full ported suite (`python3 scripts/run_tests.py --jobs 6 --timeout 120`):
**887 pass, 5 fail, 141 ignored**. Every ignore has a reason; see
`docs/TEST_PORTING.md` (generated) for the per-class inventory. `crates/tla-front`
tests: all pass (`semantic.rs`: 129 pass, 6 ignored).

Remaining failures:

| Area | Tests | Notes |
|---|---|---|
| Java override classes | `evaluating_value_test`, `user_module_override_annotation_test` | need user-supplied Java classes (`@Evaluation` in the test class, `test-model/tlc2/overrides/*.class`); not portable as such |
| Multiple workers | `github866_test` | `TLCGet("all")[r][w]` reads per-worker registers |
| `-dumpTrace json` | `do_init_functor_invariant_minimal_error_stack_test` | CLI output is identical to Java; the Java harness always passes `-dumpTrace json`, which loads Integers (via `_JsonTrace`) and changes the `>=` error text |
| Error reporting | `eval_exception_test` | trace and counts match Java; the nested-expression call stack differs (Java shows the state constraint, Rust the liveness `ENABLED` evaluation) |

Ignored because of coverage gaps (`COVERAGE_GAPS` in the generator; they
passed before only because the coverage asserts were no-ops): `github648_test`,
`github648w_n_test`, suite `e_test6`, `test17`, `test52`, `test56`, `test63`,
`test216`.

Tests that Java's own build never runs (class name not matching `**/*Test*.java`,
or excluded in `customBuild.xml`) and that fail against Java TLC as well are
ignored via `JAVA_BUILD_EXCLUDED` in `scripts/port_java_tests.py`.

## Known divergences (not yet ported)

* A LAMBDA argument whose body is a numeral (`SelectSeq(s, LAMBDA x : 1)`) is
  passed by Java as the numeral itself (see `ModulesOverrides.tla`).
* EXCEPT on a missing key does not print `TLC_EXCEPT_APPLIED_TO_UNKNOWN_FIELD`.
* Model-value fingerprints use the `UniqueString` token. Like Java (whose
  `ModelConfig.parse()` runs before SANY), the configuration's model values are
  interned first, with tokens starting at 1; model values created otherwise
  (e.g. `TLCModelValue`), or a second TLC run in the same process, can still
  get tokens that differ from Java's.
* `PERIODIC` (config) is parsed but not evaluated by the periodic work; no
  checkpointing.
* `.vos`: Rust de-duplicates by `Arc` pointer/interned string (Java by object
  identity), writes the variable-location field as -1, and its gzip output for
  larger data is valid but not zlib's exact encoding.
* Json: a string-keyed function built with `:>`/`@@` is a `Value::Record` in the
  port, so `ToJsonArray` rejects it like a record literal (Java: FcnRcdValue ->
  JSON object). Unpaired UTF-16 surrogates in JSON strings become U+FFFD.
* `TLC!PrintT`/`Print` do not deep-normalize records as Java does (records
  print in construction order); visible e.g. for records from `JsonDeserialize`.
* `TLCEvalDefinition` of an operator with parameters prints its signature as
  `Op(_, _)` (Java: the parameter names).
* `Value::to_fcn_rcd` has no per-value conversion cache (Java's `assertSame` test
  is ignored).

## Benchmarks

`crates/tlc/benches/` (criterion, in-process) and `scripts/bench_vs_java.sh`
(end-to-end wall clock against `tla2tools.jar`). See `docs/BENCHMARKS.md`.

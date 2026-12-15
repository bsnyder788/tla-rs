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
| `crates/tla-front/src/intern.rs`, `intern_java.rs` (generated) | `util/UniqueString`, `util/InternTable`; the strings Java's class initializers intern (see "UniqueString tokens") |
| `crates/tla-front/src/st.rs`, `st_kinds.rs` | `tla2sany/st/SyntaxTreeConstants`, the tree-building actions of `javacc/tla+.jj`, `OperatorStack` (SANY's concrete tree: the formatter, and the order in which SANY interns token images) |
| `crates/tla-front/src/semantic.rs` | `tla2sany/semantic/*` (name resolution, generation-time errors, linter) |
| `crates/tla-front/src/generator.rs`, `gen_expr.rs`, `level.rs` | `tla2sany/semantic/Generator.java`, `levelCheck` methods of the semantic nodes |
| `crates/tla-front/src/xml.rs`, `xsd.rs`, `xml/sany.xsd` | `tla2sany/xml/*` (`XMLExporter`, `SymbolContext`, `XMLExporterExitCode`, `XMLExportingException`, `sany.xsd`), the `export`/`exportDefinition`/`getLevelElement`/`getSymbolElement` methods of `tla2sany/semantic/*`, the JDK `Transformer` output and the schema validation |
| `crates/pcal/` (binary `pcal`) | `pcal/*` (`pcal.trans`: PlusCal translator) |
| `crates/pcal/src/validator.rs` | `pcal/Validator.java` (`validate`: the PlusCal-translation check SANY runs while loading modules; used by `tlc SANY`, TLC and the formatter) |
| `crates/formatter/src/st.rs`, `kinds.rs` | `tla2sany/parser/SyntaxTreeNode.java` and the tree-building actions of `javacc/tla+.jj` (with `OperatorStack`, `JunctionListContext`, `belchDEF`), `tla2sany/st/SyntaxTreeConstants.java`, `TLAplusParserConstants` |
| `crates/formatter/src/doc.rs` | `com.opencastsoftware.prettier4j.Doc` 0.3.2 (the subset the formatter uses: combinators, `flatten`, `toString`, renderer) |
| `crates/formatter/src/builder.rs`, `config.rs`, `compare.rs`, `format.rs`, `cli.rs`, `log.rs` | `formatter/*` (`TlaDocBuilder`, `constructs/*`, `FormatConfig`, `AstComparator`, `TLAPlusFormatter`, `SANYWrapper`, `Main`, java.util.logging output) |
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
| `crates/tlc/src/checker.rs` | `tlc2/tool/ModelChecker.java`, `Worker.java`, `TLCTrace.java`/`ConcurrentTLCTrace.java` |
| `crates/tlc/src/parallel.rs` | `tlc2/tool/queue/StateQueue.java`, `tlc2/tool/fp/*` (concurrent fingerprint set) |
| `crates/tlc/src/liveness/` | `tlc2/tool/liveness/*` (tableau, behavior graph, SCC search, `LiveCheck`) |
| `crates/tlc/src/coverage.rs` | `tlc2/tool/coverage/*` (cost model, coverage report) |
| `crates/tlc/src/simulate.rs`, `dfid.rs` | `tlc2/tool/Simulator.java`, `DFIDModelChecker.java` |
| `crates/tlc/src/spec_te.rs` | `tlc2/output/SpecTraceExpressionWriter` & co. (trace-exploration spec generation) |
| `crates/tlc/src/ce.rs` | `tlc2/value/impl/CounterExample.java`, `TLCExt.error`/`lassoOrdinal` (`TLCExt!CounterExample`, `ToTrace`) |
| `crates/tlc/src/dump.rs` | `tlc2/util/StateWriter.java`, `DotStateWriter.java` (`-dump`) |
| `crates/tlc/src/checkpoint.rs` | `ModelChecker.checkpoint`/`recover`, `CheckpointSettings`, `FileUtil.makeMetaDir`, the `beginChkpt`/`commitChkpt`/`recover` of `DiskStateQueue`, `Worker`/`ConcurrentTLCTrace`, `DiskFPSet`, `InternTable`, `AbstractDiskGraph` |
| `crates/tlc/src/debug/` | `tlc2/debug/*` (TLCDebugger, AttachingDebugger, the stack frames, DebugTLCVariable, TLCSourceBreakpoint, TLCDebuggerExpression) and the hooks of `tlc2/tool/impl/DebugTool.java`; `dap.rs`: the Debug Adapter Protocol server (lsp4j's `DSPLauncher`) |
| `crates/tlc/src/distributed/` | `tlc2/tool/distributed/**`: `server.rs` (`TLCServer`, `DistributedFPSetTLCServer`, `TLCServerThread`, the server's `TLCTrace`/`StateQueue`), `worker.rs` (`TLCWorker`, `TLCWorkerRMI`, `TLCWorkerSmartProxy`, `NextStateResult`, `TLCTimerTask`, `TLCWorkerAndFPSet`), `app.rs` (`TLCApp`/`DistApp`), `fp.rs` (`fp/*`: `FPSetRMI`, `IFPSetManager`, `FPSetManager`, `DynamicFPSetManager`, `NonDistributedFPSetManager`, the callables, `DistributedFPSet`), `selector.rs` (`selector/*`), `wire.rs` (the TCP protocol replacing RMI) |
| `crates/tlc/src/overrides.rs` | `tlc2/overrides/*` (`ITLCOverrides`, `@TLAPlusOperator`, `@Evaluation`, `@TLAPlusCallable`), `SpecProcessor.processModuleOverrides`, `TLAClass`, `MethodValue`/`EvaluatingValue`/`PriorityEvaluatingValue`/`CallableValue` for user classes |
| `crates/tlc/src/pretty.rs` | `tlc2/pprint/*` (`PrettyPrint` incl. its `main`, `Parse`, `Format`, `Node`), `Values.ppr` |
| `crates/tlc/src/repl.rs` | `tlc2/REPL.java` and what it observably uses of jline 3.25 (dumb terminal, `LineReaderImpl.readLine`/`acceptLine`/`finish`, `DefaultExpander.expandHistory`, `DefaultHistory`) |
| `crates/tlc/src/driver.rs`, `main.rs` | `tlc2/TLC.java` |
| `crates/tla2tex/` (binary `tla2tex`) | `tla2tex/*` (TLATeX: `TLA`, `TeX`, `TokenizeSpec`, `TokenizeComment`, `FindAlignments`, `FormatComments`, `LaTeXOutput`, `WriteTLAFile`, `BuiltInSymbols`, `Misc`, `Parameters`, `ExecuteCommand`, `OutputFileWriter`, `Debug`, the resources `help.txt`, `info.txt`, `texhelp.txt`, `texinfo.txt`, `tlatex.sty`, `words.all`) |
| `crates/tlc/src/stack.rs` | the JVM's `java.lang.StackOverflowError` (stack guard for runaway recursion) |
| `crates/tlc/tests/` | `test/tlc2/**` (JUnit), models in `tests/test-model` (copied from `test-model/`) |

## Parity rules that are easy to get wrong

* **String ordering** is by intern order (`UniqueString.tok`), not lexicographic,
  and a model value's fingerprint is its token. The port interns every string
  Java interns, in Java's order, so that every string gets Java's token (see
  "UniqueString tokens"). This affects set enumeration order, printing order,
  record field order, CHOOSE results and the exploration order of specs with
  model values. A new `intern(...)` call (or a removed one) on a path Java does
  not intern on shifts the tokens of every later string:
  `scripts/intern_tokens.py compare` shows the first difference.
* **Integers are 32-bit**; overflow is an error (`EC.TLC_MODULE_OVERFLOW`).
* **Cross-type comparisons** raise errors (e.g. `1 = "a"`), except untyped model
  values, which compare unequal / sort first.
* **Fingerprints** are FP64 with the exact Java byte sequence (`fingerPrint` of
  each value class); `-fp n` selects the irreducible polynomial.
* **Next-state relation** from `[][N]_v` is `N` only (stuttering is implicit).
  Found inside an INSTANCE (`WITH` or parameterized), it is one unnamed
  action located at the outermost INSTANCE (Java's `SubstInNode` action,
  `Tool.getActions` does not split it).
* **Arguments of operators inlined while the spec and properties are
  processed** (`Spec == PSpec(y)`, `SPECIFICATION IM(y)!Spec` with
  `IM(x) == INSTANCE M`, `LET P(a) == .. IN P(y)` in a property) are bound
  to uncachable LazyValues (`getOpContext(.., cachable=false)`,
  `Liveness.astToLive`'s `getVal(.., false)`): the resulting environments of
  Init, Next, fairness and properties are evaluated in every state, so the
  argument thunks never cache (`eval::nocache_thunk`), and a liveness
  action's subscript `v` gets a fresh environment for each of its two
  states. (The port used to cache `x` = `y` in the first state:
  `suite/test61` found 2 states instead of 5, and `WF_v` with `v` such a
  parameter saw every step as stuttering.) Tests:
  `tests/param_instance.rs`.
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
  disabled while a partial state is being built. This includes applying an
  operator *parameter* bound to a user-defined operator, a LET definition or
  a LAMBDA (`Tool.evalAppl` on an `OpDefNode`: `getOpContext`): its
  arguments stay lazy and its body is evaluated in the caller's states, so
  `v'` of a parameter `v` re-evaluates the argument expression in the next
  state (`H(Op(_), val) == Op(val)`, `F(v) == v'`: `H(F, x)` is `x'`;
  Github858). An operator applied to *values* (by a builtin or override,
  `OpLambdaValue.eval(Value[])`) still evaluates in the states captured with
  it. Tests: `tests/op_args_io.rs`, `github858_test`, `github1161*_test`.
* **Operators whose body is a numeral or a string are that value.** Java's
  `lookup` of a user-defined operator returns its body's tool object, which
  `SpecProcessor.processConstants` sets for `NumeralNode`s and `StringNode`s,
  whatever the operator's arity. So `F` with `F(a) == 1` (also a LAMBDA, a
  LET or an instance's operator) passed as an argument is the value `1`, not
  an operator (`SelectSeq(s, LAMBDA x : 1)`: "should be a operator, but
  instead it is:\n1"), and applying an operator parameter bound to such a
  value yields it without evaluating the arguments (`compile::literal_body`,
  `eval::call_local`). A configuration substitution `F <- G` stays an
  operator (its tool object is `G`'s `OpDefNode`). Operator values print as
  `<Operator F>` (`OpLambdaValue.toString`; a LAMBDA is `<Operator LAMBDA>`).
  Tests: `tests/parity_batch_a.rs`.
* **String-keyed functions built with `:>`/`@@`** (Java `FcnRcdValue`s) are
  `Value::Record`s with `Record::fcn` set: they print, compare and
  fingerprint like records, but Json treats them as functions
  (`ToJsonArray` gives an object, a record literal fails), errors are the
  function's (`Attempted to apply function: ... not in the domain`, a
  non-string argument fails in the domain search, equality with a
  non-function, `tlc2.value.impl.FcnRcdValue` in ClassCastExceptions), and
  EXCEPT keeps the flag. Their `.vos` form is still a `RecordValue`.
* **FingerprintExceptions of lazy sets.** `elements()` and `size()` of a lazy
  set (and the enumeration of a quantifier bound) that fail inside the
  `CallStackTool` replay become a FingerprintException when the set has a
  source, so `x' \in SUBSET 3` (next state, initial predicate, quantifier
  bounds) reports "TLC was unable to fingerprint" with the call stack plus
  the sources of the sets. A Java override (`MethodValue`, `@Evaluation`)
  wraps a FingerprintException, whose trace is then lost (nested
  expressions). The same holds for `isSubsetEq` (every Java implementation
  catches and rethrows with `getNewHead(this, e)`): `SUBSET (1..3)
  \subseteq (1..4)` fails on `{} \in 1..4` and reports "unable to
  fingerprint" with the source of `SUBSET (1..3)` as the last frame
  (`EmptySubsetEq`), and the `SUBSET S \subseteq SUBSET T` reduction adds
  the source of `S` too. The type errors of `equals`/`compareTo`
  ("Attempted to compare the set {} with the value: 1") add the receiver's
  source (`non_eq_err`/`non_cmp_err`); a failure that only passes through
  a nested value's `equals`/`compareTo` does not add that value's frame.
* **Lazily represented sets stay lazy in states.** TLC binds a variable to the
  value exactly as evaluated (`TLCStateMut.bind`): `SubsetValue`,
  `SetOfFcnsValue`, `SetOfRcdsValue`, `SetOfTuplesValue`, `UnionValue`,
  `SetCupValue`/`SetCapValue`/`SetDiffValue`, `SetPredValue`, `KSubsetValue`
  and `IntervalValue` are kept (also nested in tuples, records, functions and
  sets) and print with their `toString` (`SUBSET (1..20)`,
  `[1..11 -> {FALSE, TRUE}]`, `[a: 1..50, b: 1..40]`, `(1..50 \X 1..40)`,
  `0..3`; small ones enumerated, see `expand_lazy`). Their `fingerPrint` and
  `.vos` `write` use `convertAndCache()` (the normalized `SetEnumValue`,
  cached in the object), so fingerprints and `.vos` bytes are those of the
  enumeration; `deepNormalize` only normalizes their operands. A converted
  set enumerates (`elements()`, e.g. `x' \in s`) in normalized order, an
  unconverted one in its enumerator's order (`Value::convert_and_cache`
  records the conversion; `LazyOrder` test). What the port
  converts when storing (`eval::state_value`): an unnormalized enumerated
  set (`SetEnumValue.fingerPrint` normalizes it in place) and records (field
  order, see `NormalizedPrint`); a function constructor is already a
  `FcnRcdValue` unless its domain is not `Reducible` (`EvalControl.KeepLazy`)
  and the port stores the explicit function (Java the `FcnLambdaValue`,
  which prints the same; for `-terse` see below). The enumeration is cached per
  allocation (`lazy_cache`, sharded, as Java's `pset`/`fcnSet`/... fields) and the
  fingerprint contribution of a lazy set in the per-thread fingerprint cache
  (an UNCHANGED `SUBSET S` is not re-enumerated). Tests:
  `tests/lazy_state_values.rs` (traces, `-terse`, `-difftrace`, ALIAS,
  CounterExample, symmetry, liveness, simulation, `-dump`, `-dump dot`
  fingerprints, `-dumpTrace json` against Java's output in
  `tests/expected/lazy`, `.vos` bytes against Java's `ValueOutputStream`).

* **`-maxSetSize` (`TLCGlobals.setBound`, default 1000000)** is enforced
  where Java's is: a `ValueVec` created with capacity `c` holds at most
  `max(c, setBound)` elements (`ensureCapacity` doubles up to the bound and
  then throws `util.WrongInvocationException`: "Attempted to construct a set
  with too many elements (>N)."; `value::vv_limit`/`vv_push`). Capacity 10
  (`new ValueVec()`): `{x \in S : P}` over an enumerated set/interval,
  `{e : x \in S}`, eager `UNION`, `SetEnumValue`/`IntervalValue`
  `cup`/`cap`/`diff`, the `toSetEnum` of `SetOfFcnsValue`, `SetOfRcdsValue`,
  `SetOfTuplesValue`, `UnionValue`, `SetCupValue`, `SetCapValue`,
  `SetDiffValue`, `SetPredValue` (counting `elements()`, duplicates
  included, the enumeration stops there), `SelectSeq`, `@@`, `BagUnion`,
  `BagOfAll`, `TransitiveClosure`'s `Warshall`, and set literals in the
  configuration (parsed before SANY: exit 255). Presized (never fail): set
  literals, `SubsetValue`/`KSubsetValue`, intervals, `Permutations`,
  `RandomSubset`... `StateVec.grow` (same growth) fails with
  `TLC_TOO_MNY_POSSIBLE_STATES` (a `TLCRuntimeException`) for the initial
  states of simulation and DFID, the successors of an action in simulation
  and DFID (and DFID's successor stack) and the intermediate states of
  `A \cdot B`; breadth-first model checking uses none. A
  `WrongInvocationException` is not a `StatefulRuntimeException`
  (`EvalError::java_class`): `ECGeneralMsg` names its class, `CallStackTool`
  does not freeze the call stack for it (empty stack) unless a value method
  with a source wraps it into a FingerprintException
  (`SetEnumValue.cup`/`cap`/`diff` in the replay), `CONSTANT C <- D` (now
  evaluated at startup like `evalConstantDefn`) and the liveness tableau let
  it escape to TLC's top-level handler (exit 255), `toString()` swallows it
  (lazy sets print symbolically, `check_to_string_swallow`) while
  `toStringUnchecked()` (Print, ToString) does not. The port also mirrors the
  startup evaluations of Java's `astToLive` for formulas of level <= action
  (constant subformulas, bounds of quantifiers), unrolls `\A x \in S` in a
  PROPERTY in `elements()` order (`Ordering.UNDEFINED`) naming the conjuncts
  by location, and replaces a value's source on every `setSource` (e.g.
  `DOMAIN f`) while copies of `SetPredValue`/`FcnLambdaValue` made by
  `CallStackTool.eval` have none. Tests: `tests/max_set_size.rs`.
* **`-terse` and `FcnLambdaValue`s in states.** A function over a
  non-`Reducible` domain (`SUBSET S`, `[S -> T]`, `Nat`, ...) or a recursive
  function stays a `FcnLambdaValue` in Java's states; the port stores the
  explicit function (fingerprints, `.vos`, equality are those of `toFcnRcd`)
  and remembers, under `-terse`, its `toString`
  `[x \in S |-> <expression line .. of module M>]` (`FcnParams.toString`:
  only the first name of `a, b \in S`) by allocation
  (`value::register_terse`), so states, traces, `-difftrace`, the TE spec and
  `-dump` print it like Java. Simulation (without liveness) never
  fingerprints, so an EXCEPT on such a function keeps that form (Java's
  `FcnLambdaValue` with excepts, whose string ignores them). Without
  `-terse`, a lazy function whose `toFcnRcd` fails (infinite domain) prints
  symbolically too, also with `Print`/`ToString`.
* **`-terse` in error messages.** `FcnLambdaValue.toString` tries
  `toFcnRcd` only `if (TLCGlobals.expand || params == null)`: with `-terse`
  the function of a failed application ("In applying the function ...")
  prints symbolically, its domain as evaluated (`-3..0 \cup 0..3` prints
  `{-3, ..., 3}`). The lazy sets whose `equals`/`compareTo` delegate to
  `convertAndCache()` (`SetCupValue`, `SetCapValue`, `SetDiffValue`,
  `UnionValue`, `SubsetValue`, `KSubsetValue`, `SetPredValue`, the
  `SetOf{Fcns,Rcds,Tuples}Value` against other kinds) enumerate themselves
  whatever `-terse` says, so `({0} \cup Nat) = Nat` fails with "Attempted to
  enumerate S \cup T ..." and an incomparable value is reported by the
  resulting `SetEnumValue`, which prints itself enumerated (`SUBSET {1, 2}`
  prints `{{}, {1}, {2}, {1, 2}}`, also without `-terse` for sets whose own
  `toString` would print symbolically) (`value::converted_lazy`). Tests:
  `tests/parity_batch_d.rs` (`Github696`, `ValueSemanticsAssume` with
  `-terse`).
* **Liveness successors are deduplicated by state, not fingerprint.**
  `Worker.doNextCheckLiveness` collects the successors in a `SetOfStates`,
  which compares the states (`TLCStateMut.equals`; a comparison that fails on
  incompatible values counts as different): with SYMMETRY (or a VIEW),
  distinct successors sharing a canonical fingerprint are all kept and each
  adds its transition and action checks to the behavior graph
  (`liveness::SetOfStates`; the state comparison only runs when two
  fingerprints are equal and fingerprints are not plain). A transition to
  a successor already in the graph is then added once per node, as
  `transExists` decides (the port's shortcuts for new nodes apply only to
  plain fingerprints). This decides which
  SCCs, lassos and counterexamples TLC finds under SYMMETRY (`symmetry/NQ`,
  `TableauSymmetryMC`, `ChooseTableauSymmetryMC`,
  `SymmetryLivenessTableauMC`, and the violations of `April22MC` and
  `April29dMC`, whose Java tests are `@Ignore`d as "symmetry is incorrectly
  handled by TLC with liveness checking": the port reproduces that output).
  Tests: `tests/parity_batch_d.rs`. Any change to liveness checking under
  SYMMETRY must rerun `lazy_state_values::symmetry_and_liveness` and the
  `symmetry/*` specs of `scripts/diff_vs_java.py` (e.g.
  `scripts/diff_vs_java.py crates/tlc/tests/test-model/symmetry`).
* **`FcnLambdaValue.toFcnRcd` is computed once.** Java stores the
  converted `FcnRcdValue` in the lazy function (`fcnRcd`) and uses it for
  every later equality, comparison, fingerprint, `toString` and
  `toFcnRcd`; the conversion iterates the domain and evaluates the body
  without `apply`'s per-element domain checks. The port does the same: a
  lazy function (`eval::LambdaFcn`) memoizes `Value::to_explicit_fcn`
  (`value::FcnCache`; a failed conversion is not cached), equality and
  `compareTo` sort the cached conversion's parts, `to_fcn_parts` takes them
  from it, and `FcnFn::fcn_parts` evaluates the body directly for the
  domain's elements (excepts, debugger memo and tuple parameters go through
  `apply`). So the `Print` in such a body runs once per element, as in Java
  (`parity_batch_a::lambda_cache`), and `LambdaDef = LambdaDef` in a
  per-state invariant (Github1445g) no longer re-evaluates the function.
  `apply` of a converted function still evaluates the body (Java:
  `fcnRcd.apply`), see "Known divergences".
* **Configuration substitutions `c <- d` re-evaluate `d`.** TLC sets the
  tool object of `c` (a constant, or a definition for `Foo <- Bar` and
  `[M] Foo <- Bar`) to `d`'s `OpDefNode`, and `Tool.evalAppl` evaluates
  `d`'s *body* at every reference to `c`, in the current states and with
  the reference's cost model. `processConstantDefns` evaluates a zero-arity
  `d` of a constant at startup, once for every module whose context lists
  the constant (`evalConstantDefn`, in `TLCState.Empty`:
  `TLCGet("level")` is 1; a failure is swallowed unless `d` is genuinely
  non-constant, `TLC_CONFIG_SUBSTITUTION_NON_CONSTANT`) and caches that
  deep-normalized value for references to `d` itself only (the
  `aggressiveConstantCaching` property, which would cache it for `c`, is
  off). So `Print`/`TLCSet`/`RandomElement`/`TLCGet` in `d` act at every
  reference, coverage counts `d`'s body under each reference, an error
  shows `d`'s body on the call stack, each reference yields a fresh value
  (an unnormalized record keeps its field order for `ToString`; a fresh lazy
  set enumerates in its own order although an earlier one was
  fingerprinted, see `LazyOrder` above). The port compiles a reference to
  `c` into a call of an alias of `d` (`compile::SubstAlias`) that evaluates
  `d`'s body. Performance: when re-evaluating is invisible -- no coverage, no
  debugger, a body free of side effects and varying results
  (`compile::subst_pure`: an allow-list of builtins, no Java overrides or
  operator values) whose result holds no lazily represented set or function
  (`Value::is_stateless`; the port's values are immutable, so sharing one
  fresh value is the same as computing it again) -- the alias keeps its first
  result (records keep their field order; enumerated sets are kept
  normalized, as Java's `SetEnumValue` normalizes itself in place at its
  first use), so the common `c <- d` with an explicit value (e.g. a set of
  model values) costs a lookup as before (measured: no slowdown). Tests:
  `tests/config_substitution.rs`.
* **Simulation error reporting** (`Simulator.simulate`, `SimulationWorker`).
  Without `-continue` the workers keep generating behaviors for a while after
  the first violation (see "Known divergences" for Java's racy counts).
  `SimulationWorker.getTrace` drops
  finite stuttering by comparing each state with its predecessor
  (`TLCStateMutExt.equals`, from the last state back), which throws for
  incomparable values (e.g. FALSE vs 1): such an exception, thrown while the
  error trace of a violation or failed evaluation is built, replaces that
  error ("TLC threw an unexpected exception", the behavior up to the current
  state, no summary). Printing a state can throw too: `curState.toString()`
  normalizing a set of differently-typed model values in the handling of an
  initial state, or an ALIAS `_format` while the behavior is printed. Both
  escape `Simulator.simulate` to `TLC.process` (EC.GENERAL, no summary, no
  postcondition; with `-continue` too). Property conjuncts are named by their
  location (`processConfigProps(conj.toString(), ..)`, e.g. "Action property
  line 20, col 8 to line 20, col 21 of module SingleUser"; `TLCGet("spec")`
  names them by the PROPERTY, `new Action(.., configName)`), and an initial
  predicate inside an INSTANCE with substitutions is located at that
  INSTANCE (the SubstInNode of `Specs.addSubsts`; the simulator's initial
  state label). CONSTRAINT / ACTION_CONSTRAINT (`Tool.isInModel` /
  `isInActions`, on the definition's body), INVARIANT and implied-action
  predicates (`Tool.isValid`) that are not booleans fail with
  EC.TLC_EXPECTED_VALUE ("TLC expected a boolean value, but did not find
  one. <location>") as in model checking (`checker::eval_pred`), e.g.
  `DoInitFunctorEvalException.cfg`. `[A]_e` / `<A>_e` with a non-boolean A
  is Tool's OPCODE_sa/aa `Assert.fail` ("Attempted to evaluate an expression
  of form [A]_e, but A was not a boolean.", in both modes). Tests:
  `tests/simulation_reporting.rs` (port-only specs in
  `tests/expected/simulation/specs`).
* **Evaluation errors are `TLCRuntimeException`s.** Tool's own failures
  (`Assert.fail(msg, expr, c)`: CHOOSE without a witness, CASE without a
  true guard, non-boolean IF/CASE conditions, unbounded CHOOSE, ...) are
  `TLCDetailedRuntimeException`s, not `EvalException`s (only the modules'
  overrides, `Assert` & co. throw those): `ModelChecker.doNextFailed`,
  DFID and the simulator report them with "TLC threw an unexpected
  exception ... java.lang.RuntimeException" (`MP.printTLCRuntimeException`
  of an exception without parameters), the replay's exit status is
  `TLC_NESTED_EXPRESSION`'s, `MethodValue` wraps them into
  `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE`, and `TLC.process` prints an
  `EvalException` escaping at startup (e.g. from `astToLive`) with
  `ECGeneralMsg` naming `tlc2.tool.EvalException` (exit 255). DFID's
  call-stack replay re-enters `setErrState` (`done` is reset after every
  level), so its `printTrace`, called from the main thread, throws (the
  `IdThread` cast) and the call stack is printed also for a failed implied
  action. Java object identities (`tlc2.tool.impl.FastTool@6b2fad11` after
  DFID fails to compute the initial states) are random; the port prints a
  random identity hash too, and `scripts/diff_vs_java.py` masks
  `<class>@<hex>`. Tests: `tests/error_reporting.rs`.
* **Outdegree after a failed invariant.** A failure inside
  `Worker.addElement` (any check of a successor) goes through
  `ModelChecker.doNextFailed`, which returns normally, so the worker still
  records the state's outdegree sample. `printSummary(success)` prints the
  outdegree when the result is `NO_ERROR`, which is the case after a
  `keepCallStack` error whose `CallStackTool` replay does not fail -- e.g. an
  invariant whose evaluation failed (the replay skips the invariants of
  states it has seen).

* **Error traces regenerate states like `TLCTrace.printTrace`.** Java
  regenerates the prefix of a trace (`getTrace`: the states before s1,
  with `RandomEnumerableValues.reset()` and the thread's generator restored
  afterwards) *before* it prints "The behavior up to this point is:", then
  prints s1's predecessor, regenerates s1 from it (`Tool.getState(fp, s0)`),
  prints s1, finds s2's action (`Tool.getState(s2, s1)`, also for an
  incompletely specified s2) and prints s2; a trace to an initial s1 is not
  regenerated. `Worker.doPostCondition` then regenerates the whole
  counterexample once more after every violation reported through
  `doNextSetErr` (invariants, implied actions, deadlock -- also the
  deadlock a worker finds after a failed next-state evaluation, whose
  report is suppressed; with several workers also the violations other
  workers find after the first one was reported, inside `synchronized
  (tlc)` with `isConsole` false, i.e. `CounterExample.console = FALSE`:
  `Checker::claim_set_err`), with or without POSTCONDITIONs, evaluating the
  ALIAS on every state; if a state cannot be regenerated (different random
  draws) the postconditions are not checked (Java's NullPointerException).
  `Print` output and random draws follow from Java's random generators,
  which the port mirrors exactly (`modules::RandState`): one per thread
  (`RandomEnumerableValues.RANDOMS`), re-seeded with `fp ^ seed` whenever
  the *current state object* (`IdThread.getCurrentState`) differs from the
  one it was initialized for -- objects, not fingerprints: explored states
  are identified by their trace index, regenerated ones get fresh
  identities (`modules::CurState`); `setErrState` clears the current state
  (`-continue` does not), `Tool.getState` and `evalAlias` (with an ALIAS)
  set it. The main thread's generator (initial states, `processConstantDefns`)
  is parked while workers run (`park_main_rand`; the single worker runs on
  the main thread with its own) and used by ModelChecker's and DFID's
  call-stack replay and the simulator's printing (`with_main_rand`). A
  state that cannot be regenerated while printing ends TLC like Java
  (`TLC_FAILED_TO_RECOVER_INIT`, `TLC_BUG`, exit 1), also a successor that
  `getTrace` cannot regenerate (`TLC_BUG` "2 <fp>": e.g. `Github866` without
  `-deadlock`, whose `Next` differs per worker). Error paths only: no
  cost while exploring. Tests: `tests/java_order.rs`,
  `tests/parity_batch_d.rs`.
* **Constant definitions are evaluated at startup**
  (`SpecProcessor.processConstantDefns`). SANY's semantic graph
  (`tla_front::ConstPlanEntry`, from the generator) lists, for each module
  in `ExternalModuleTable` order (semantic order) that is not an
  instantiated module with parameters, its constants (a configuration
  substitution `c <- d` evaluates `d`'s body, again for every module whose
  context lists `c`), then its zero-arity definitions in `getOpDefs()`
  order (context insertion order; a named instance's copies in the
  instancee's `Hashtable` order) whose module of origin qualifies, then its
  inner modules. Each definition without a value yet that is constant-level
  for TLC (`getLevelBound`: `TLCGet`, `CounterExample`, `Trace` count as
  state-level, and so does any opcode-0 application whose operator's
  *name* is a variable of the root module, `getVarLoc() >= 0` being looked
  up by name: in an instantiated module, a definition named like a root
  variable makes the instance's definitions that use it state-level
  (`compile::call_named_like_var`, Github362); so does a reference to a
  bound identifier (`\A`/`\E`/`CHOOSE`/set-builder/function variable),
  an operator parameter, a LET definition or an instantiated module's
  CONSTANT named like a root variable, in any module, also the root one
  before `VARIABLE x` (`ir::mark_named_like_var`; `\A x \in S : x = 1`
  is state-level, `CHOOSE x \in S : TRUE` is not; tests
  `parity_batch_d` `level_bound_*`). Such definitions are neither
  evaluated here nor cached, nor evaluated early as constant-level
  properties) is
  evaluated in that order (`evalConstantDefn`: no state, no
  cost model, not in the debugger) and its deep-normalized value cached;
  function definitions and constructors over `Reducible` domains are made
  explicit then (their range evaluated, so `Print`s happen and random
  values are fixed: `Rr[i \in 1..3] == RandomElement(S)` has one value per
  element). Failures are swallowed (evaluated again in every later module
  listing the definition, and where it is used); the definitions of
  `-dumpTrace`/`-loadTrace` modules are skipped (their file constants are
  not defined yet, so Java's fail). The compiler resolves the plan after
  compiling the spec (`Compiler::finish_with_const_plan`), compiling
  definitions nobody references (a definition that does not compile is
  skipped; modules with declarations get no new context). Since TLC's
  `defns` then map such a name to its value, a POSTCONDITION naming one
  "cannot be a constant" (`TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT` from
  `Spec.getPostConditionSpecs`: an unexpected exception at the end of model
  checking, the error itself in simulation, swallowed after a violation).
  `TLCGet("level")` is 0 in a POSTCONDITION (`EvalControl.Const`).
  The configuration is processed afterwards (`processConfig`), so its
  warnings (e.g. a constant-level invariant) and errors follow the output
  (`PrintT`) of the startup evaluation (test: `tests/strict_output.rs`,
  case `const_inv_printt`).
  Startup cost: what Java pays as well (measured: no measurable change on
  the test-model specs and benchmarks). Tests: `tests/java_order.rs`.
* **Functions keep TLC's domain representation.** A `FcnRcdValue` has an
  interval domain (`intv`) only if it was built over an `IntervalValue`
  (`[x \in 1..2 |-> e]`, its EXCEPTs, `[1..2 -> S]`'s elements,
  `toFcnRcd` of a lambda over an interval); `:>`, `@@`, a constructor over
  a set (`{1, 2}`), the Bags operators, `Permutations`, `RandomElement`
  of a set of functions keep an explicit domain array also for
  consecutive integers (`value::make_fcn`, `make_fcn_over`), so `DOMAIN`
  prints `{1, 2}` vs `1..2`; both fingerprint, compare and work as
  sequences alike (`FcnRcdValue.isTuple`/`toTuple` of an explicit
  `1..n`). Tests: `tests/java_order.rs`.
* **Wrong-kind errors use Tool's messages**: `P /\ Q` / `P \/ Q`
  ("Attempted to evaluate an expression of form P /\ Q when P was\n<kind>."),
  junction lists ("A non-boolean expression (<kind>) was used as a formula
  in a conjunction."; a two-item list is told from an infix operation by
  its layout), `~`, `=>`, `<=>` (both sides evaluated first), bounded
  `\A`/`\E`/CHOOSE bodies (`TLC_EXPECTED_VALUE`), `{x \in S : P}`
  (eager filter; a lazy `SetPredValue` reports "Evaluating predicate .. /
  The evaluation of predicate .. yielded non-Boolean value."), quantifier
  bounds that are not `Enumerable` (`getNonEnumerableErrorMsg`; CHOOSE's
  own message), tuple patterns (`TLC_ARGUMENT_MISMATCH` for a non-tuple
  in `\A`/`\E`/`{e : ..}`, CHOOSE's "not a set of N-tuples"), `x \in S`
  in the initial predicate / next-state relation ("the right side of \IN
  is not enumerable"), `DOMAIN`, `r.a` on a non-record, EXCEPT on a
  non-function, `UNION` of a non-set (the enumerator's `Object.toString`),
  `{x \in S : P}` over a non-set (a lazy `SetPredValue` failing when
  enumerated), equality of a lambda (`toFcnRcd` first), unbounded `\A`/`\E`
  (with the location), and an EXCEPT clause whose path leaves the
  function's domain is skipped with Tool's warning
  (`TLC_EXCEPT_APPLIED_TO_UNKNOWN_FIELD`, e.g. at startup for constant
  definitions). A lambda whose `toFcnRcd` fails while formatting
  its own application error prints symbolically (Java recurses until a
  StackOverflowError it swallows). Tests: `tests/java_order.rs`
  (`wrong_kind`).

* **Batch-B model-checking details** (`tests/divergences_b.rs`, against
  Java output recorded in `tests/expected/batchb`):
  - Out-degree statistics: a worker's `FixedSizedBucketStatistics(32)`
    counts out-degrees above 31 in the last bucket, so the summary's
    maximum is at most 31 (and the mean/percentile use the capped values).
  - `processConfigProps` names each conjunct of a split property after its
    location (`conj.toString()`), and a property reached through an
    operator parameter (`x1(def_arg(_)) == def_arg(..)`) or a LET
    definition after the name applied (`def_arg`, `x2`). `P(3)!Op` of a
    parameterized INSTANCE is an application of arity 1 for TLC, inlined
    (like any parameterized operator, in the behavior spec too) only
    outside a SubstInNode (`subs.isEmpty()`: a nested `IM2(w)!Spec` inside
    `P(y)!Spec` is not inlined); a reference to another definition of the
    current instance is zero-arity (the port's passed-through instance
    parameters do not count: `Proc::prefix`). TLC's own `getLevelBound` (the level of an application is at
    least each argument's, even of an argument the body ignores) decides
    `processConstantDefns` and the property/spec classification
    (`Leveler::new_bound`); SANY's `getLevel` stays for invariants and
    `[]S`. The level of a recursive function definition is its body's (an
    invariant using one is not evaluated at startup).
  - `Liveness.processLiveness` returns before TLC_LIVE_IMPLIED for a
    formula that simplifies to FALSE (`<>[]TRUE => TRUE`). The
    `SubscriptCollector` ignores a constant definition (its startup value)
    substituted for a variable (no "could not determine" warning).
  - An exception of `liveCheck.addInitState` is the initial state's failure
    (TLC_INITIAL_STATE with the state, replay, statistics); an undefined
    primed variable is located without the prime. The `CallStackTool`
    replay of the initial states keeps the initial predicate's frames when
    the functor (a constraint) throws a `StatefulRuntimeException` (not
    for a FingerprintException, which the functor stores). `CallStackTool`
    records a `SubstInNode` as a frame of its own: the body of every
    definition of an INSTANCE'd module with declarations, and every
    property predicate found inside one (`Specs.addSubsts`), is preceded by
    a frame at the INSTANCE (`callstack::set_inst_frames`, consulted only
    while the call stack is recorded).
  - `IntervalValue.equals`/`compareTo` convert to a `SetEnumValue`, which
    reports the failure (`{1, 2}`, not `1..2`). A missing field in `r.a` is
    Tool OPCODE_rs's error ("Attempted to select nonexistent field "a"
    from the record ... <location>"); `r["a"]` keeps `RecordValue.apply`'s.
  - The ALIAS is looked up whenever it is evaluated (`Spec.getAliasSpec`):
    an undefined ALIAS gives every printed state an `_ALIASEvalError`
    field instead of a startup error, so e.g. an undefined SPECIFICATION is
    reported first.
  - Cyclic redefinitions (`CONSTANT F <- RF` where RF's definition refers
    to F): with `-Dtlc2.tool.impl.SpecProcessor.allowCyclicRedefinitions=true`
    (the environment variable of that name) F inside RF is the original
    definition; by default TLC resolves it to RF again and recurses until
    a `StackOverflowError`. The port compiles that reference to
    `IrKind::StackOverflow`, a recursive call of RF that raises the error
    when these calls nest deeper than `eval::CYCLIC_REDEFINITION_DEPTH`
    (1000; Java's limit is its thread stack, ~850-900 levels of a simple
    RF on the main thread), so a recursion that leaves through a guard
    (`RF(n) == IF n = 0 THEN 0 ELSE F(n-1) + 1`) terminates as in Java.
    The initial-state and next-state enumerators (enumerate.rs) expand that
    call like any operator application under the same depth counter, so a
    terminating cyclic redefinition in Init or Next generates states.
    Passes over the IR structure (action splitting, subscript collection)
    treat it as a leaf that overflows, as Java's recursion through them
    does unconditionally. The error is reported as
    (EC.SYSTEM_STACK_OVERFLOW: GENERAL plus an empty call stack for the
    initial predicate, the trace without replay in the next-state
    relation, exit 255 at startup when it is part of the behavior spec's
    subscript). The ported tests that set the property pass it with
    `Setup::system_property` (the generator reads literal
    `System.setProperty` calls of test constructors).

## Console output line for line (strict differential)

`scripts/diff_vs_java.py --strict` compares TLC's console output with Java's
line for line, blank lines included. It masks only what differs between two
runs of the same TLC or between the JVM and a native binary: timestamps,
durations, rates, the fingerprint-collision probabilities, Java identity
hashes, Java's temporary directories in "Parsing file" lines and the location
of tla2tools.jar, the version and revision in the version banner, and the
seed (when not fixed by `-seed`), cores, heap, offheap, pid, OS version and
JVM vendor/version in the "Running ..." line. The default (lenient) mode
also drops the banner, SANY's output, "Starting..."/"Finished in" and all
blank lines, which hid the differences below. `--java-cache DIR` reuses
Java's outputs between runs. Periodic progress reports (every minute) are
timing-dependent, so long-running specs can differ in strict mode
(`SingleLaneBridge/MC`, `nbacg_guer01` under load).

* **SANY's output inside TLC** (`SpecProcessor.processSpec`,
  `driver::front_end`, `tla_front::sany::{tlc_parse_phase,
  semantic_phase_output}`): "Parsing file ..." for every module parsed, the
  PlusCal translation checks' output (the root module's right after it is
  parsed), "Semantic processing of module ..." with each module's warnings
  and errors, "Linting of module ...", then SANY's error blocks.
  "Starting SANY..."/"SANY finished." (2220/2219) are printed only in
  `-tool` mode, and "SANY finished." also when SANY fails (before
  "Starting..." and "Parsing or semantic analysis failed."). With
  `-suppressMessages 2220` Java logs SANY's output to a `DelayedPrintStream`
  that is released only on a `FrontEndException`, i.e. SANY's output
  (including its error blocks) is not shown; so does the port.
* **"Parsing file" path forms** (`ParseUnit.parseFile`, shared with
  `tlc SANY`): a user module is printed with its real path (plus
  `(file:<path as looked up>)` if that differs). Java extracts bundled
  standard modules from its jar into `Files.createTempDirectory("tlc-")`
  and prints `<tmp>/tlc-<random>/M.tla
  (jar:file:<jar>!/tla2sany/StandardModules/M.tla)`; a module defined after
  the root module in its file is written by `MonolithSpecExtractor` to
  `<tmp or -metadir>/<random>/M.tla` and printed with ` (<root file>)`. The
  port prints the same forms with the real path of `$TMPDIR` (or the
  `-metadir`), Java's random-name format (an unsigned long; one `tlc-`
  directory per process, a new directory per monolith module) and the
  executable's real path as the jar. What cannot be identical: the random
  names (random in Java too), the jar's location, and the files themselves
  (the port has the modules built in and does not create the temporary
  files Java writes and deletes on exit).
* **Configuration errors before SANY.** `new Spec(...)` runs
  `ModelConfig.parse()` before SANY, so a configuration error is reported
  right after the "Running ..." line, followed by "Finished in" (except for
  an unreadable file: `System.exit`, no "Finished in").
* **-tool mode.** `ModelChecker.printSummary` repeats the final statistics
  as a progress line (`printProgresStats(startTime, true)`, rates over the
  whole run since TLC started). The loopback state of a liveness
  counterexample is printed as a state (`MP.printState`, message class 4:
  `StatePrinter.printBackToState`). An exception's message is built by
  `MP.getMessage(code, params)`, which in -tool mode wraps it in its own
  `@!@!@STARTMSG code:0`/`ENDMSG` lines: so the `EC.GENERAL` error of a
  failed initial-state computation nests the coded message's wrapper
  (LL's StackOverflowError text has none), and the `_ALIASEvalError` of an
  undefined ALIAS contains the wrapper.
* **Model values.** Java numbers model values with a short and fails the
  32769th (`new ModelValue`: `TLC_FEATURE_UNSUPPORTED`, "TLC supports at most
  32768 model values, but model value m exceeds this limit."), from the
  configuration (reported before SANY, exit 255) or from `TLCModelValue`
  (an `Assert.fail` inside the override: "Attempted to apply the operator
  overridden by the Java method ..."). The port enforces the same limit
  (`config.rs`, `value::Mv::try_new`), so the 16-bit `.vos` index cannot wrap.

Tests: `tests/strict_output.rs` (the cases in `tests/strict_output`, with and
without `-tool`, against Java's output recorded by
`scripts/record_strict_output.py` in `tests/expected/strict`).

Strict totals on `tests/test-model` (same/diff/java-timeout): 2026-12-14
before the cfg-less specs were added, default 517/32/3, `-tool` 516/32/4,
`-simulate num=100 -depth 50 -seed 1` 517/26/9, `-terse` 510/39/3; rerun of
the default mode on main d1f0a65 (615 specs, `--jobs 3 --timeout 300`)
585/25/5. The strict differences are exactly the lenient ones plus
timing-dependent periodic progress lines. Remaining differences of the
default mode, by class: periodic progress lines and periodic liveness checks
of long runs, whose position depends on speed (the port explores more
before the first one; a liveness violation found by a periodic check then
reports other counts): `Github1445`, `Github1445e`, `Github1445g`,
`EWD840/MC06`, `EWD998/EWD998`, `EWD998/EWD998Chan`, `VoteProof/MC`,
`SingleLaneBridge/MC`, `SpanningTree/SpanTreeRandom`, `acp/ACP_SB_TLC`,
`nbacg_guer01`, `pcal/Detlefs`, `pcal/MacroQuicksort`,
`pcal/MacroRealQuicksort`, `pcal/PcalPaxos`; unseeded
`RandomElement`/`RandomSubset` (`RandomElement*`, `RandomSubset*`,
`Github648`); Java `.class`
overrides (`UserModuleOverride`); the recursion depth of a
StackOverflowError (`CyclicRedefineSubAction`); Java timeouts (`Github602`, `EWD840/MC`,
`checkpoint/InfiniteStateSpace`, `debug/Debug05`,
`SpanningTree/SpanTreeTest5Nodes`). The SYMMETRY liveness counterexamples
(`symmetry/*`) are identical now. In `-simulate` (earlier run): the number of
generated states of some runs and the AliasLasso/AliasStuttering NPE (see
"Intentional divergences"); in `-terse`: `LazySetPredDiskStateQueueb` (rechecked on d1f0a65;
`Github696`, `ValueSemanticsAssume` and `ModulesW_ValueSemanticsAssume` are
identical now).

## Status / roadmap

Last updated 2026-12-14.

- [x] Lexer/parser: port of SANY's grammar incl. Unicode, proofs, subexpression
      selectors; every test-model file that SANY accepts parses (the 4 rejects,
      `SANY_REJECTS` in `crates/tla-front/tests/test_model.rs`, are rejected by
      SANY too)
- [x] SANY semantic analysis: name resolution, a port of `Generator` (semantic graph,
      subexpression selectors, labels, LET RECURSIVE) and of `levelCheck` (all level
      errors incl. Leibniz checks). All test-model files but 2 give output
      identical to Java SANY (686 of 688, `scripts/compare_xml.py`). Details and remaining gaps in
      `docs/SANY_STATUS.md`
- [x] Values, FP64 fingerprints, ordering, normalization (incl. Java's `isNorm`
      tracking for set literals), printing, pretty-printer, `-terse`
      (`TLCGlobals.expand = false`)
- [x] Value APIs used by the Java unit tests: subset/k-subset enumerators and
      random enumerations (Java-identical sequences), `takeExcept`, `toRcd`,
      `elementAt`, `initialize`/`deepNormalize`
- [x] `.vos` value serialization (`ValueOutputStream`/`ValueInputStream`, gzip)
- [x] Standard-module overrides with Java-identical errors (Naturals, Integers,
      Sequences, FiniteSets, TLC, TLCExt (incl. CounterExample/ToTrace), Bags,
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
      from the timestamp; the binary `<TE spec>.bin` trace (Java's `_TLCTraceSilent`
      postcondition) is not written yet, see "Known divergences"
- [x] `TLCExt!CounterExample` / `ToTrace` (`ce.rs`), `-postCondition Module!Op`,
      `-dumpTrace <format> <file>` and `-loadTrace json|tlc <file>`, see
      "Counterexamples, -dumpTrace and -loadTrace" below
- [x] Fixes that came with them: SANY's module resolution order
      (`SpecObj.findNextUnresolvedExtention`: identifiers are interned in Java's
      parse order), the next-state action of a SPECIFICATION defined in an INSTANCE
      with substitutions is unnamed (`<Action ...>`, Java's `SubstInNode` action),
      the reconstruction of error traces counts coverage like `Tool.getState`,
      `TLCGet("spec")` reports the current coverage counts (and with coverage the
      constraints as actions), `Print`/`PrintT` deep-normalize their values,
      `FiniteSetsExt!FoldSet` is native (element order of Java's override)
- [x] `-dump file` (`StateWriter`) and `-dump dot[,colorize,actionlabels,stuttering,strict,snapshot] file`
      (`DotStateWriter`, `dump.rs`) for breadth-first model checking: files
      byte-identical to Java's (incl. the `HashMap`/`HashSet` iteration order of
      the rank and legend sections)
- [x] Coverage (`-coverage N`, `crates/tlc/src/coverage.rs`): port of
      `CostModelCreator`/`ActionWrapper`/`OpApplNodeWrapper` over the IR (one wrapper
      per IR node that is an `OpApplNode` in SANY, plus SANY's `$Pair` nodes of
      CASE/records and function definitions), the counting of `Tool.eval*`,
      `getInitStates`/`getNextStates`, `Worker`/`SimulationWorker`, constraints and
      properties, variable statistics (`SyncedHyperLogLog`), the report, and the
      `coverage` fields of `TLCGet("spec")`. Secondary counts (costs) of values
      (`Value.cm`, `crates/tlc/src/covcost.rs`): a thread-local side table, filled
      only with coverage on, maps a value's allocation to the cost model of the
      expression that created it and to the state of TLC's per-value caches
      (`SetOfFcnsValue.fcnSet`, `UnionValue.realSet`, `SetEnumValue.isNorm`,
      `FcnLambdaValue.fcnRcd`); TLC's enumerators (`SetEnumValue`,
      `SetOfFcnsValue` DomIV/Enumerator, `UnionValue`, `ContextEnumerator`'s
      prefetch), conversions (`toSetEnum`, `convertAndCache`, `toFcnRcd`,
      `toTuple`), the binary insertion sort of `SetEnumValue.normalize` and
      `equals`/`compareTo` are replayed on the Rust values to count only. Also
      ported for coverage: the `CallStackTool` replay after an error counts,
      substitutions of an INSTANCE are LazyValues cached per SubstInNode
      evaluation, `EvalControl.KeepLazy` (function constructors over Reducible
      domains are converted at once otherwise), TLC's `x' = e`/`x' \in S` of an
      assigned variable, and properties inside INSTANCEs with substitutions are
      `SubstInNode` actions. Output identical to Java for all
      `test-model/coverage` specs and the coverage-asserting tests. Like Java's
      test harness, the ported tests run with `-coverage 1` unless the test
      overrides `doCoverage()`. Gaps: costs of the other lazy values
      (`SubsetValue`, `SetOfTuplesValue`, `SetOfRcdsValue`, `SetCupValue`, ...)
      and of values stored in states (Java keeps `Value.cm` until a state is
      serialized; here it is dropped per action) are not counted; periodic
      (interval) reports are not printed; invariants are not counted in
      simulation mode
- [x] Fixes found with the coverage gaps: an error trace whose last state is
      initial is printed from that state, not recreated (`TLCTrace.printTrace`
      with `s1.isInitial()`: the initial predicate is not re-evaluated, so its
      `Print`s are not repeated); a CONSTRAINT / ACTION-CONSTRAINT defined as a
      constant is dropped if TRUE and otherwise rejected
      (`TLC_CONFIG_ID_HAS_VALUE`, `processModelConstraints`); an implicit
      INSTANCE substitution (`x <- x`) is located at the INSTANCE; a
      subexpression name in a property (`Thm!:`) is processed as the selected
      expression, not as a constant definition (OPCODE_nop)
- [x] `TLCGet("revision")` (as a development build: tag "development", count 0),
      `TLCGet("stats")` in model checking
- [x] Multiple workers (`-workers N`, `-workers auto`) for BFS model checking, see
      "Multiple workers" below
- [x] Checkpoints and recovery (`-checkpoint`, `-recover`, `-gzip`), 1 and N
      workers, with liveness; files compatible with Java TLC in both
      directions, see "Checkpoints and recovery" below
- [x] TLC debugger (`-debugger [nosuspend][,port=N][,nohalt]`, Debug Adapter
      Protocol), see "Debugger" below
- [x] Distributed TLC (`tlc TLCServer`, `tlc TLCWorker`, `tlc DistributedFPSet`,
      `tlc TLCWorkerAndFPSet`) with its own TCP protocol instead of RMI, see
      "Distributed TLC" below
- [x] SANY XML exporter (`tlc XMLExporter`, `tla_front::xml`): output
      byte-identical to `java tla2sany.xml.XMLExporter` for all 622 test-model
      specs Java exports (also with `-t`, `-r`, `-u`), see "SANY XML exporter"
      below
- [x] TLA+ formatter (`tlc formatter.Main`, crate `crates/formatter`): output
      byte-identical to `java formatter.Main` on all test-model specs (also
      with other widths/indents and `--skip-ast-verification`), including the
      AST-verification failures and the CLI's messages, see "Formatter" below
- [x] TLA+ REPL (`tlc tlc2.REPL`) and `tlc tlc2.pprint.PrettyPrint`: output
      byte-identical to the jar's for the sessions and arguments of
      `scripts/compare_repl.py`, see "REPL and PrettyPrint" below
- [x] TLATeX (`tlc tla2tex.TLA`, `tlc tla2tex.TeX`, crate `crates/tla2tex`):
      output byte-identical to the jar's, see "TLATeX (tla2tex)" below
- [x] Java's `UniqueString` tokens (string order, record field order,
      model-value fingerprints), see "UniqueString tokens" below
- [x] Java's `StackOverflowError` for runaway recursion (`tlc::stack`), with
      each handler's report, see "Runaway recursion (StackOverflowError)" below
- [x] Json/TransitiveClosure modules, TLCExt PickSuccessor/TLCDefer/TLCEvalDefinition
- [x] User operator overrides (Java: override classes on the classpath,
      `tlc2.overrides`): a Rust API for programs embedding the `tlc` crate, with
      Java's matching rules, messages, precedence, levels and error wrapping,
      see "User overrides" below

## Test status

Full ported suite (`python3 scripts/run_tests.py --jobs 6 --timeout 300`):
**1673 pass, 0 fail, 90 ignored** (2026-12-14), every single-worker test running under
`-debugger nosuspend,port=N,nohalt` like Java (including `tests/debugger.rs`, 23 tests,
and `tests/debugger_cases.rs`, 13 hand-ported `TLCDebuggerTestCase` tests;
`tests/distributed.rs`, 48 tests: distributed TLC, see "Distributed TLC";
`tests/java_order.rs`, 70 tests: error-trace regeneration order, startup
evaluation of constant definitions, function domains and wrong-kind error
texts against Java's output, see "Parity rules";
`tests/lazy_state_values.rs`, 15 tests: lazily represented sets kept in
states against Java's output, see "Parity rules";
`tests/max_set_size.rs`, 40 tests: `-maxSetSize` at every growth site and
`-terse` printing of `FcnLambdaValue`s against Java's output in
`tests/expected/setsize`;
`tests/param_instance.rs`, 12 tests: behavior specs, invariants and
properties taken from parameterized INSTANCEs and operators (`suite/test61`)
against Java's output in `tests/expected/param_instance`;
`tests/parity_batch_d.rs`, 20 tests: SYMMETRY liveness counterexamples,
`-terse` error messages, an unrecoverable trace, the by-name level of
definitions named like variables and init call stacks against Java's output
in `tests/expected/parity_d`;
`crates/tlc/tests/xml_exporter_cli.rs`, 4 tests of the `tlc XMLExporter` command;
`crates/tlc/tests/formatter_cli.rs`, 5 tests of the `tlc formatter.Main` command;
`crates/tlc/tests/repl.rs`, 6 tests: `tlc2.REPLTest`, REPL sessions and
`PrettyPrint` runs against the jar's output in `tests/expected/repl`;
`tests/parity_batch_a.rs`, 23 tests, and `tests/divergences_b.rs`, 24
tests: the batch-A and batch-B parity fixes against Java's output in
`tests/expected/parity_a` and `tests/expected/batchb`;
`tests/simulation_reporting.rs`, 16 tests: simulation error paths and
counts against Java's output in `tests/expected/simulation`;
`tests/stack_overflow.rs`, 3 tests: the StackOverflowError reports of every
handler against `tests/expected/stackoverflow`; `tests/intern_tokens.rs`, 5
tests: Java's `UniqueString` tokens (see "UniqueString tokens");
`tests/strict_output.rs`, 3 tests: console output line for line (see
"Console output line for line");
`tests/error_reporting.rs`, 20 tests: outdegree after a failed invariant,
evaluation-error classes and DFID call-stack replays against Java's output;
`tests/config_substitution.rs`, 7 tests: `CONSTANT C <- D` against
`tests/expected/subst`; `tests/op_args_io.rs`, 5 tests: lazy operator
arguments and IOUtils against Java's output; `tests/pretty.rs`, 13 tests of
`PrettyPrint`/`Values.ppr`; `tests/tla2tex_dispatch.rs`, 2 tests of the
`tlc tla2tex.TLA`/`tla2tex.TeX` commands (the byte-for-byte TLATeX checks are
`crates/tla2tex/tests/java_fixtures.rs`, 2 tests over the fixtures recorded
from the jar in `crates/tla2tex/tests/fixtures`); `tests/liveness_hand.rs`, 13
hand-ported liveness tests; `tests/model_value_vos.rs`, 3 tests
(`ModelValueSerializationTest`); small regression tests in
`tests/fcn_set_member.rs`, `tests/label_guards.rs`, `tests/literal_sets.rs`,
`tests/modules_assume.rs` and `tests/smoke.rs`;
`crates/tlc/tests/workers.rs`, 8 tests of
our own for multiple workers; `tests/user_overrides.rs`, 12 tests of the
user-override API; `checkpoint.rs`, 27 tests: hand ports of
`CheckpointSettingsTest`, `CheckpointRecoverySettingsTest`,
`DiskStateQueueCheckpointTest`, `FileUtilTest` and our checkpoint/recovery
round trips and Java-interoperability tests; `counterexample.rs`, 18 tests comparing
`CounterExample`/`ToTrace` and the `-dumpTrace` files with Java's output recorded in
`tests/expected/ce`; `dump_states.rs`, the `-dump` tests; `dump_load_trace.rs`, the
port of `DumpLoadTraceTest`). Every ignore has a reason; see
`docs/TEST_PORTING.md` (generated) for the per-class inventory. `crates/tla-front`
tests: all pass (`semantic.rs`: 132 pass, 3 ignored; `xml_exporter.rs`: 37 tests,
the hand-ported `tla2sany.xml` tests and a comparison with Java's output for the
specs of `tests/xml/manifest.txt`). `crates/formatter` tests (`cargo test -p tla-formatter`):
174 pass, 4 ignored (all 172 Java formatter tests hand-ported, plus 6 unit
tests; the 4 ignored `ExtendsConstructTest` cases need the tlapm library on
`TLA_LIBRARY` and are skipped by Java without it too).

Remaining failures: none. (`evaluating_value_test` and
`user_module_override_annotation_test`, which need Java override classes, pass
with the Rust ports of those classes, see "User overrides".)

Error call stacks after a failed next-state step follow Java's exception
types: in the `CallStackTool` re-run, a failure inside a method of a value that
has a source (`member`, `equals`) is a `FingerprintException`, which the
liveness step (`Worker.doNextCheckLiveness`) does not catch, so no liveness
call stack is printed and ModelChecker replays the step instead
(`eval_exception_test`). Constraints named in the configuration are evaluated
as their definition's body (`SpecProcessor` stores `def.getBody()`). The
re-run of a failed initial predicate evaluates Java's init `Action`s: each
conjunct of the specification's initial predicate that names a zero-arity
definition is that definition's body (so the reference is no frame), and the
conjuncts are separate predicates (the port's synthesized conjunction has no
location and is no frame; `checker::java_init_preds`, `EWD840/Error02`).

No test is ignored because of coverage gaps any more (`COVERAGE_GAPS` in the
generator is empty): `github648_test`, `github648w_n_test` and suite `e_test6`,
`test17`, `test52`, `test56`, `test63`, `test216` assert TLC's full coverage
report.

Java tests that read TLC's values are translated, too: `TLCStateInfo.state.getVals()`
of a `TLC_STATE_PRINT2` record (`IntValue.val`, `TupleValue.elems`, `BoolValue`,
`IValue.equals`) is read back from the printed state (`tests/common/values.rs`),
`TLCGlobals.mainChecker.getAllValue(i)` from the workers' `TLCSet` registers at the
end of the run (`tlc::modules::get_all_value`), `Values.ppr` of values the test
builds (`IntervalValue`, `SubsetValue`) with the `tlc::value` API. The generator also
inlines helpers returning an expression, translates `x++`, `instanceof IntValue`,
`X.class.getCanonicalName()`, a `beforeSetUp()` that picks the n-th run's model
from a static counter (Github432Test: JUnit's MethodSorters.DEFAULT order;
`Setup::replace_in_model_file` rewrites a copy of the model), a `getStateWriter()`
override observing `writeState` flags (DotConstrainedTest:
`Setup::record_state_writer_flags`, `tlc::dump::set_write_listener`) and a
`ToolIO.out = new TestPrintStream()` `beforeSetUp()` (ElevatedSanyWarning).
`April29Test`/`April29dTest` (ignored in Java) read
Java's liveness `DiskGraph`, which has no Rust counterpart. The
`TraceExpressionSpec*Test`s are hand-ported in `tests/te_spec.rs` (all 5 pass;
the lasso test keeps TLC's default liveness threshold, `getLivenessThreshold()`,
via `Setup::default_liveness_threshold`).

Behavior differences these tests revealed (fixed): `-suppressMessages` /
`-messagesAsErrors` were accepted but ignored (now classified as TLC or SANY codes
like `TLC.classifyMessageCode`; SANY warnings are filtered/elevated as in
`SANY.reportMessages`, "Warning treated as error", exit 150); `-dump dot,constrained`
did not write the successors excluded by a state/action constraint or an
unsatisfied conjunct (`Worker.addElement` / `addUnsatisfiedState`, lightyellow
nodes); `${metadir}` in `-dump` named the metadir's parent instead of the run's
(timestamped, created) metadir; an invariant or implied-action violation with an
initial predecessor recreated the initial state (`printTrace(curState, succState)`
does not), which failed when ASSUMEs had drawn random numbers first; a
POSTCONDITION after an error read a stale `TLCGet("generated")`; the
TLC_SYMMETRY_SET_TOO_SMALL warning named a CONSTANT by its location instead of its
name; `TLCSet` registers survived into the next run in the same process.

Hand-ported TLC unit tests (`crates/tlc/tests/unit_*.rs`): `unit_modules.rs`
(`SequencesTest`, `RandomizationTest`, `tlc2.module.TLCTest`, against
`tlc::modules::eval_builtin`), `unit_mp.rs` (`MPTest`, `WarningControlTest`),
`unit_tlc.rs` (`tlc2.TLCTest`: `TLC.handleParameters` is `driver::parse_args`;
`AbsoluteSpecPathTest`), `unit_config.rs` (`Github1455ModelConfigTest`,
`MonolithSpecExtractorTest`), `unit_simulation.rs` (`tlc2.tool.SimulationWorkerTest`
via `simulate::get_trace`, `tlc2.tool.SimulatorTest` via
`simulate::print_behavior_with_exception`, `simulation.SimulationWorkerTest` via
`simulate::run_simulation_worker` (a worker reporting its results like Java's
result queue; the random behaviors are Java's), `simulation.SimulatorTest` and
`SimulatorMultiThreadTest` as in-process `-simulate` runs) and `unit_model.rs`
(`MCStateTest#testSimpleRecordPrinter`). Classes left unported carry their reason
in `docs/TEST_PORTING.md` (`EvalControl` bitmask, the Toolbox APIs of
`tlc2.model`/`SpecTraceExpressionWriter`, `SimpleFilenameToStream`, Java I/O and
JVM classes). Differences they revealed (fixed): in simulation an incompletely
specified successor (`TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT`) was missing from
the printed behavior (Java prints it with `null` values; with it, the TE spec is
now written as in Java); `-simulate -continue` stopped at the first violation
(now each violation is printed and simulation goes on, ending on
`Simulator.isNonContinuableError` codes and exceptions, exit 0 otherwise);
`-fpmem`, `-fpbits`, `-maxSetSize`, `-fp`, `-userFile` and `-config` were not
validated like `handleParameters` (Java's messages; `-fpmem` above 1 prints the
deprecation note; `-maxSetSize` sets `value::set_bound`); `-config X` reads
`X.cfg` unless `X` ends with `.cfg`/`.tla` (`MonolithSpecExtractor.getConfig`:
`-config MC.txt` is `MC.txt.cfg`); `convertRuntimeToHumanReadable` used `>=`
thresholds and zero-padded days (Java: `1d 23h`, exactly 60s is `00s`); with
`-tool` the `TLC_FINISHED` runtime is in milliseconds (`278ms`).

Tests that Java's own build never runs (class name not matching `**/*Test*.java`,
or excluded in `customBuild.xml`) and that fail against Java TLC as well are
ignored via `JAVA_BUILD_EXCLUDED` in `scripts/port_java_tests.py`.

Generated tests that needed more than the converter knew are now translated
(no `port:` ignore is left except for the classes hand-ported elsewhere):
* `IStateQueue.Factory.sq` latches (Github971d/e force an interleaving of
  two workers): `tlc::parallel::set_queue_hook` installs a `QueueHook`
  whose `s_dequeue`/`s_enqueue` the workers call around each dequeue and
  enqueue (one state per dequeue while a hook is installed; without one the
  checker only tests an `Option` per enqueue). The harness's
  `latch_queue_hook` emulates the tests' `CountDownLatch`.
* `-Dtlc2.tool.Simulator.experimentalLiveness=true`
  (`EXPERIMENTAL_LIVENESS_SIMULATION`, LiveCheckExample1/2,
  LiveCheckSimulationTest2/2a): each simulation worker checks every
  generated trace with its own `LiveCheck` (`LiveCheck::new_like`,
  `check_trace`, Java's `checkTrace`); the reports are Java's byte-for-byte.
* `System.setProperty` / `extraArguments` / `TLC.OUTPUT = writer` in a
  constructor or `beforeSetUp()`, `Files.deleteIfExists` before the run,
  `assertState`, `actualExitStatus` and `assertExitStatus` overrides,
  `Files.exists`. Single assertions that check a documented divergence are
  emitted as comments via `KNOWN_ASSERT_DIFFERENCES` (Github1476: the CBOR
  override).
* Hand-ported: `InliningTest`, `MonolithSpecTest` (`tests/hand_ported_mc.rs`;
  the JFR inlining check and SANY's `Parsing file` regexes are JVM/console
  details), the liveness internals `TBParTest`, `LiveExprNodeTest`,
  `DiskGraphTest` and `TableauDiskGraphTest` (`tests/liveness_internals.rs`,
  against `liveness::{tableau, expr, graph}`; `GraphNodeTest` and
  `TableauNodePtrTableTest` test Java's packed storage, see
  `docs/TEST_PORTING.md`).

Differences they revealed (fixed): an operator parameter's application
evaluated its arguments eagerly (see "Lazy operator arguments");
`IOUtils!IODeserialize` was not overridden (an unbounded CHOOSE);
`TableauDiskGraph.isDone` is also true once the state's first recorded
tableau node is written (`BGraph::add_node`; the checker writes only nodes of
states already set done, so model checking was not affected).

## User overrides

Java TLC replaces TLA+ definitions by Java methods found on the classpath
(`SpecProcessor.processModuleOverrides`). The port does not run Java classes;
a program embedding the `tlc` crate registers Rust functions instead, per run,
in `driver::Options::user_overrides` (`crates/tlc/src/overrides.rs`; usage in
README.md). Nothing is registered by the `tlc` binary: a run without user
overrides compiles exactly as before (the hot paths only gained match arms for
the new `Bi` variants; single-worker benchmark times are unchanged, see below).

| Java | Rust (`tlc::overrides`) |
|---|---|
| the index classes: `tlc2.overrides.TLCOverrides` on the classpath, or `-Dtlc2.overrides.TLCOverrides=a:b:...` (each an `ITLCOverrides`, after TLC's own `TLCBuiltInOverrides`) | `UserOverrides` (its `OverrideSet`s in order) |
| a class returned by `ITLCOverrides.get()` | `OverrideSet::new(<class name>)`, `.resource(<class file URL>)`; methods in `getDeclaredMethods()` order |
| `@TLAPlusOperator(identifier, module, minLevel, warn)` static method on `Value`s | `TlaPlusOperator::new(identifier, module, arity, Fn(&[Value]) -> Result<Value, EvalError>)` `.min_level()`, `.warn()`, `.signature()` |
| `@Evaluation(definition, module, minLevel, warn, silent, priority)` method `(Tool, ExprOrOpArgNode[], Context, TLCState s0, TLCState s1, int control, CostModel)` | `Evaluation::new(definition, module, Fn(&mut EvalContext) -> Result<Option<Value>, EvalError>)` `.min_level()`, `.warn()`, `.silent()`, `.priority()`, `.signature()` |
| `@TLAPlusCallable(definition, module, minLevel, warn)` returning a `Callable` | `TlaPlusCallable::new(definition, module, Fn(&[Value]) -> Result<Callable, EvalError>)` |
| a class named like a module (`TLAClass.loadClass(name)`: `<Module>.class` next to the spec, on the library path or the classpath) | `ModuleOverride::new(module).method(name, arity, signature, f)`, `.resource(url)` |
| `tool.eval(args[i], c, s0, s1, control, cm)` | `EvalContext::eval_arg(i)` |
| `tool.evalPure(opDef, args, ...)`; returning `null` | `EvalContext::eval_definition()`; returning `Ok(None)` |
| `s0.lookup(x)`, `s1.lookup(x)`, `s1.bind(x, v)` (`s0.bind` of the partial initial state) | `s0_value("x")`, `s1_value("x")`, `bind("x", v)` |
| `control` (`EvalControl`) | `control()` (`eval_control::INIT`, `PRIMED`, `ENABLED`, ...) |
| a Java exception (`RuntimeException`), an `EvalException` | `overrides::runtime_error(msg)` / `EvalError::new`, `overrides::eval_exception(msg)`; errors of TLC's value operations keep their kind; panics are caught like exceptions |

Matching and messages (`processModuleOverrides`, with Java's parameters and
message classes, printed after "Starting..."):

* Module classes first, in SANY's module order: each method is matched by
  name and arity against the definitions the root module sees that the module
  defines (`opname2arity`); `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE_LOADED`
  (message) or `_MISMATCH` (warning), with the class file's URL and `<Java
  Method: sig>`.
* Then the sets in order. `@Evaluation`/`@TLAPlusCallable`: unknown module
  `_MODULE_MISMATCH`, unknown definition (`ModuleNode.getOpDef`: the module's
  definitions and those it EXTENDS) `_IDENTIFIER_MISMATCH` (messages, if
  `warn`), with `Module!definition`, the resource URL and `<Java Method: sig>`;
  `_LOADED` unless `silent` (callables: always). `@TLAPlusOperator`: unknown
  module / definition are warnings with `identifier, module, sig`; an arity
  different from the definition's is `_MISMATCH` (warning, `name, class name,
  <Java Method: sig>`) and the override is not loaded; `_LOADED` (message) if
  `warn`.
* A later override of the same definition replaces an earlier one, except
  that `@Evaluation`s are combined into a `PriorityEvaluatingValue`: tried by
  increasing priority (Java's stable order: the newest first for the first
  pair, then in registration order) until one returns a value, then the TLA+
  definition. A user `@Evaluation` of a definition that has one of TLC's
  built-in `@Evaluation`s (`TLCGet`, `Trace`, `TLCDefer`, `TLCCache`,
  `PickSuccessor`, `AssertError`, `TLCEval`, `CounterExample`, `_TLCState`,
  `TLCEvalDefinition`) is combined with it (priority 100). Different
  `minLevel`s in one chain fail like Java (`Assert.fail(EC.GENERAL)`).
  Errors are wrapped with the signature of the method that created the chain.
* User overrides take precedence over TLC's built-in overrides (Java loads
  `TLCBuiltInOverrides` first) and apply wherever the definition is used,
  including through INSTANCE (Java sets them on the definition's body and
  looks through `SubstInNode`s).

Semantics:

* `@TLAPlusOperator` and module methods are `MethodValue`s: arguments are
  evaluated first; errors that are `EvalException`s pass through, all others
  become `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` (signature, message). They can
  be passed as operator arguments.
* `@Evaluation`: the arguments are unevaluated (`eval_arg`); every error,
  including those of `eval_arg` and of the TLA+ fallback, is wrapped in
  `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` (`EvaluatingValue.eval`).
* State binding: where TLC computes states (`getInitStatesAppl` /
  `getNextStatesAppl`: the override is a conjunct/disjunct of the initial
  predicate or of an action, also in the "all variables assigned" mode), the
  override receives the state under construction (`s1`, or the partial
  initial state as `s0`, control `INIT`) and `bind` sets a variable in it.
  Like Java, the binding is not undone when TLC backtracks: it stays for the
  rest of the action (and, for the initial predicate, is still there for the
  next initial state); a later `x' = e` compares. The value must be a
  boolean (`TLC_EXPECTED_EXPRESSION_IN_COMPUTING` text with the location).
  Under ENABLED, `s1` is a `TLCStateFun` and `bind` fails with Java's
  "TLCStateFun.bind: This is a TLC bug.". Elsewhere (invariants, a value
  position such as `x' = IF A THEN ...`) binding fails (Java would mutate
  whatever state it was given).
* Levels: an override application has level max(arguments, `minLevel`)
  (`getLevelBound`): with `minLevel` 0, definitions using it are constant
  and evaluated once (Java: `processConstantDefns`), so overrides that read
  or bind states should declare `min_level(1)` or `min_level(2)` (as Java's
  `PickSuccessor` does).
* An action that is an override application is named after the definition
  (`new Action(this, next, con, (OpDefNode) opNode)`: coverage prints
  `<A line .. (l c l c)>`); coverage counts the application like TLC's own
  Java-implemented operators.
* `@TLAPlusCallable`: arguments evaluated, the function's callable attached
  to `s1`, value TRUE. Only the simulator runs the callable of the successor
  it selects, and only if `s1` was a complete state (an action constraint or
  implied action evaluated on the successor; TLC's work state does not carry
  callables over to the successor's copy), as for `TLCExt!TLCDefer`; other
  modes drop it. (`TLAPlusExecutor`, the Java API for which callables exist,
  is not ported.)
* Thread safety: functions are `Send + Sync` and run on the worker threads
  (`-workers N`), concurrently. The debugger treats overrides like TLC's own
  Java-implemented operators.

Tests: `ported_tool.rs` runs `EvaluatingValueTest`,
`UserModuleOverrideAnnotationTest`, `UserModuleOverrideTest` and
`UserModuleOverrideFromJarTest` with the Rust ports of the classes on Java's
test classpath (`tests/common/overrides.rs`: `TLCTestOverrides` =
`EvaluatingValueTest.action` + `UserModuleOverrideAnnotationImpl`, the
`UserModuleOverride` and `UserModuleOverrideFromJar` module classes; the
harness extracts `UserModuleOverrideFromJar.jar`, whose `.tla` Java resolves
from the classpath). The generator adds `.java_overrides()` to the tests in
`JAVA_OVERRIDE_TESTS` (Java's build sets these classes for every test; the
port only for these four). Their console output (messages, statistics,
coverage) equals Java's run with the real classes (`java
-Dtlc2.overrides.TLCOverrides=tlc2.overrides.TLCOverrides:tlc2.overrides.TLCTestOverrides
-cp tla2tools.jar:<classes>`), apart from the order of the methods
(`getDeclaredMethods()` is unordered and varies between Java runs) and
differences that every run has (final progress line, run time format).
`tests/user_overrides.rs` tests the API: messages, `warn`/`silent`,
precedence over built-ins (`Naturals!+`), module classes, `@Evaluation`
bindings with 1 and 4 workers, initial-state bindings and fallbacks,
priorities and the combination with `TLCGet`, `minLevel` and constant
caching, errors (wrapping, pass-through, panics, binding outside state
computation), non-boolean values, ENABLED, callables in model checking and
simulation; the expected behavior was checked against Java with equivalent
Java override classes.

Not ported / differences: loading overrides at run time (Java's classpath
discovery; a `dlopen`-based plugin would need a stable C ABI for values and
for the `@Evaluation` context and is not provided: embed the crate instead);
a user class named like a standard module replaces TLC's own class for that
module in Java (its other operators revert to their TLA+ definitions), while
the port only replaces the definitions the user provides; unnamed `INSTANCE`
imports are not searched by `ModuleNode.getOpDef`-style lookups;
configuration names (`INIT`, `NEXT`, `INVARIANT`, ...) that name an
overridden definition use the override (Java reports the value);
`PriorityEvaluatingValue`'s fallback evaluates the definition with its
arguments (Java evaluates the body in the caller's context); an
`@Evaluation` falling back to its definition inside a parameterized INSTANCE
fails; final static zero-arity `MethodValue`s (evaluated once at load time in
Java) are evaluated per use; `TLAPlusExecutor`; distributed TLC (no API to
pass overrides to `TLCServer`/workers).

## Debugger

`-debugger [nosuspend][,port=N][,nohalt]` (`crates/tlc/src/debug/`) ports
`TLCDebugger`/`AttachingDebugger` and `DebugTool`. Option parsing, the
`Debugger is listening on 0.0.0.0/0.0.0.0:<port>` line (again after a
front-end disconnected; `port=0` prints the chosen port; an unusable port is
ignored like Java's swallowed `BindException`), and the output a front-end
receives (TLC's output as `output` events, buffered until `launch`) follow
Java.

* DAP server (`dap.rs`): `std::net`, `Content-Length` framing, JSON with
  `json.rs` (Gson's HTML-safe escaping, lsp4j's field order: subclass fields
  first, e.g. `ctxtId` of `TLCStackFrame`, `supportsGotoState`,
  `__vscodeVariableMenuContext`; null fields omitted). Requests: initialize,
  launch, attach, configurationDone, setBreakpoints, setExceptionBreakpoints
  (filters Exception, Unsatisfied, Spec with conditions, Invariant in
  simulation, the multi-worker warning), threads, stackTrace (paging),
  scopes, variables, evaluate (hover `tlaplus://` URIs, repl/watch/clipboard,
  `variables`), continue, next, stepIn, stepOut, stepBack, reverseContinue,
  pause, `tlaplus/gotoState`, disconnect, terminate; `AbstractDebugger`'s
  stubs print their name. Events: stopped, output, capabilities,
  initialized, terminated.
* Threading: like Java's `synchronized` methods, requests are handled on
  the client's thread while TLC runs; while TLC is halted they are handed to
  the halted TLC thread (which evaluates frames with its thread-local state,
  e.g. the trace of the current state).
* Hooks (DebugTool): `eval` (`DebugTool.eval`/`evalImpl` with its
  Const/State/Action/Debugger mode machine; frames are skipped for numerals
  and strings, inside primes and ENABLED, for liveness (`noDebug`), the
  debugger's own evaluations, constant definitions and configuration names),
  the operator applications of the initial predicate and next-state relation
  (`getInitStatesAppl`/`getNextStatesAppl`, incl. no frame for Java-implemented
  operators applied as conjuncts), the init-/next-states frames, the frame of a
  completed initial state (`WrapperStateFunctor`), exception frames
  (`setKnown`), violated assumptions/invariants, LABEL frames, eager
  predecessor/action of successors, the Java `Context` of a frame (computed
  lazily from the environment and the actions' contexts), synthetic trace
  frames, hit counts, conditions (`TLCDebuggerExpression`: the expression is
  compiled in a module `__DebuggerModule__<ms>` extending the root module,
  sharing the running spec's constant values), step in/over/out (syntax
  level from the AST), step back (`ResetEvalException` as an `EvalError`
  mark), goto state.
* Simulation with `-debugger` uses `ExplorationWorker` like Java (all
  successors, the initial states regenerated per behavior and appended to
  the simulator's list).
* Several workers: like Java, only the first worker (and the main thread for
  the initial states) runs with the debugger.
* Gating: without `-debugger`, `eval::HOOKS` is 0 (one relaxed load and
  branch per evaluation, shared with the call-stack replay). Without a
  front-end and with nothing that can halt (`nosuspend,nohalt`, no
  breakpoints), frames do not copy states (`Debugger::need_states`).

The test harness runs every single-worker test with `-debugger
nosuspend,port=<free port>,nohalt` like `ModelCheckerTestCase` (Java picks a
random port; the harness binds port 0 to find a free one; tests whose Java
class overrides `runWithDebugger()` are in `NO_DEBUGGER`).
`tests/debugger.rs` holds the ports of `TLCDebuggerTest`,
`DebugTLCVariableTest`, `GetScopedIdentifiersTests` and an end-to-end DAP
session with the `tlc` binary (messages compared with what Java sends; TLC
binds `port=0` and the test reads the port from TLC's output);
`tests/debugger_cases.rs` the hand ports of `TLCDebuggerTestCase` tests,
driven through `common/dbg.rs` (`Session`, the counterpart of
`TestTLCDebugger`). The frames were checked against Java by stepping both TLCs over DAP
and comparing the stacks after each step.

All 13 `TLCDebuggerTestCase` tests are hand-ported (`EchoDebuggerTest`,
`EWD998ChanDebuggerTest` and `Debug05SimTest` included). Their stacks were
compared with Java's after every step (`DBG_DUMP=1`/`DBG_DUMP_EACH=1` make
`common/dbg.rs` print each stack like an instrumented copy of Java's
`TestTLCDebugger`): frames, locations, kinds, contexts, levels and unassigned
variables are identical. What this needed (all gated on `-debugger`):

* `C <- D` (configuration): every reference to `C` evaluates `D`'s body
  (frames), even if `D`'s value is cached (`compile::DEBUG_SUBST`).
* Contexts like Java's `Context`: the body of an operator (also an operator
  argument such as a LAMBDA) has the caller's context plus the parameters
  (`getOpContext`); a LET's zero-arity definitions are `LazyValue`s (shown
  evaluated), its operators are not in the context, and while a definition's
  body is evaluated its context lacks it and the later definitions; the LETs
  the initial predicate/next-state enumerator goes through bind nothing
  (`Tool.getInitStates`/`getNextStates`); an INSTANCE with substitutions
  applied from outside gets its `SubstInNode` frame whose children see the
  substitutions (`OpInfo::inst_subst`), the substitutions being evaluated in
  the caller's context; operator arguments show their definition's image or
  a LAMBDA's location; `TLCExt!Trace` is bound in the ALIAS of an error trace.
* Arguments of user-defined operators are `LazyValue`s (a frame when forced),
  operator arguments get lazy arguments, function constructors are converted
  eagerly (their body's frames are children of the constructor's frame).
* Synthetic (trace) frames have their action's context; states of the
  initial predicate have its action (location and label), partially
  generated ones `Action.UNKNOWN`; VIEW and POSTCONDITION frames are
  state/constant frames; the ALIAS frame of a trace's last state shows its
  predecessor; no invariant-violated frame in model checking (only in
  simulation, like Java); step over/out from an `Exit:` frame.
* Debug expressions: LET definitions (also with parameters, and at the LET
  itself) refer to the definitions; identifiers in scope in modules other
  than the root; semantic errors carry the location; modules the spec does
  not load are loaded (`resolveDependencies`: `INSTANCE Bags`, `Json`,
  `_TLCTrace`, ...); `CounterExample` is bound in state frames (simulation:
  the behavior up to the frame's state); REPL strings print escaped
  (`StringValue.toString`) and REPL values can be expanded; hovering over a
  parameter or bound variable declaration, a record field or an INSTANCE
  substitution; the constants view shows declared constants with a value.
* Stack variables are named by the node's image (`getHumanReadableImage`),
  `@` has the location of its EXCEPT clause.

Remaining differences: records print their fields in intern order, which is
Java's for a TLC run, but the ported tests run many specs in one process
(whose intern table keeps the strings of the specs before; Java runs each in a
fresh JVM), so they compare such values modulo field order; the location of `@` for a
`!.field` clause is the `@` itself; trace reconstruction for an error trace
does not push frames (Java's `getState` does).

## Multiple workers

`-workers N` (N > 1) runs N OS threads (`std::thread::scope`, named
`TLCWorkerThread-NNN`) after the initial states were computed on the main thread,
like `ModelChecker.runTLC`; `-workers 1` keeps the unsynchronized single-threaded
loop (no overhead). The shared structures (`Shared` in `checker.rs`,
`parallel.rs`):

* state queue: one FIFO under a mutex with Java's `StateQueue` protocol (a worker
  waiting on an empty queue; the search is done when all wait; `suspendAll` /
  `resumeAll` for the periodic liveness check; `finishAll` on errors and
  `TLCSet("exit")`). Workers take up to 64 states at once (at most
  `len/(2*workers)`) and buffer successors (up to 64) until their batch is
  done, then push them and take the next batch under one lock
  (`exchange_batch`). Java enqueues every successor at once, so a worker
  woken by it runs while its producer is still busy; to keep that
  observable property (a one-state frontier still reaches every worker,
  e.g. Github866, which only ends once all workers evaluated `Next`; Java
  gives 4 generated / 3 distinct with 2 workers) a worker flushes its
  successors right away while another worker waits, and a returning worker
  leaves one state for each *hungry* worker (one that found the queue empty,
  or pushed no successors since its last take, and has not got a state
  since), wakes it and waits itself if nothing remains. Workers that waited because they left
  their own successors to others are woken when the frontier widens (more
  states than the producer takes back), or else after returning workers
  took states 64 times (a hand-off per state would cost a thread wake-up
  per state on a chain); a woken worker always takes states. All workers
  are created before they start (`ModelChecker`); worker 0 takes the first
  states, and until every worker has made its first dequeue, states are
  left to the ones not started yet (Java starts the workers in order and
  its first states take long enough that the others are waiting: otherwise
  one worker would explore alone for a while, and another worker than the
  first exploring the initial states changes what `TLCGet("all")` shows,
  e.g. Github866 with 2 workers generates 3 states instead of 4). The search ends exactly when
  the queue is empty and every worker waits;
* fingerprint set: 256 mutex-protected shards;
* trace: one record vector per worker (`Worker.raf`); a trace index holds the
  worker id in its top 16 bits (worker 0, which also holds the initial states,
  has plain indices, so a single worker is unchanged). Counterexamples, `TLCExt!Trace`
  and `PickSuccessor` follow records across workers;
* behavior graph (`LiveCheck`) behind a mutex; the final check runs after the
  workers terminated, periodic checks with the workers suspended;
* errors: Java's `setErrState` under `synchronized (tlc)`: the first worker that
  reports an error takes an error lock (held until it terminates), stops the
  queue and prints the error and trace; later errors of other workers are dropped
  (with `-continue`, violations are printed under the same lock). Statistics are
  per worker and summed (`generated`, out-degree), the depth is the maximum.

Run-wide state that the port keeps in thread-locals is handed to the workers
(`mp::ThreadCtx`: output capture, thread recorders, fixed timestamp, printing
switches). Per-thread like in Java: `TLCGet("level")` (`eval::ThreadLevel`), the
random generator of `RandomElement` & co. (`RandomEnumerableValues.RANDOMS`), the
call-stack/fingerprint-source recorders and evaluation caches. Per worker: the
`TLCSet` registers and named registers (`IdThread.localValues`; `TLCGet("all")`,
`"all:named"`, `TLCGet("stats").worker`; the main thread writes all workers' and
reads worker 0's), and the `_POSSIBLE` counts (summed by `_Counts`). The simulator
runs each worker on its own thread like Java's `SimulationWorker`s
(`simulate.rs`, `std::thread::scope`), each with its own register set and
random generator. Model values are interned and never freed
(`value::Mv`), avoiding contended reference counts.

With several workers, as in Java, the exploration order is nondeterministic: after
an error the counts and the counterexample vary, and so can the depth and the
out-degree statistics (a state's level is that of the path that reached it
first). `-dfid` with several workers is rejected like in Java. Simulation workers
run concurrently with Java's per-worker seeds: each worker's behaviors are
deterministic, but which worker reports a violation first (and the counts at
that point) depends on scheduling, as in Java.

`TLC_TEST_WORKERS=n python3 scripts/run_tests.py ...` runs every ported test with
at least n workers (a stress test, not a Java setting). With n = 4 the tests that
fail do so for expected reasons: their specs assume one worker (`ASSUME
TLCGet("config").worker = 1`, POSTCONDITIONs reading only worker 1's `_POSSIBLE`
register), `-dfid` rejects several workers, simulation results depend on the
number of workers, or they assert counts/traces of an error run, which vary.

## Counterexamples, -dumpTrace and -loadTrace

`ParameterizedSpecObj`: `-postCondition M!Op`, `-dumpTrace <format> <file>`
and `-loadTrace <format> <file>` add a module to the spec. The port loads it
with the spec (`tla_front::load_with_extra`: parsed like an extendee of the
root module, after its syntactic extendees, and its strings are interned in
SANY's order) without merging it into the root namespace; its operator is
compiled in the module's own context (`Compiler::module_op`) and its file
constant gets a per-module value (`Overrides::mod_values`). Configuration
substitutions (`c <- d`) are not applied inside such modules. The
postconditions of the command line are checked first, then `_POSSIBLE`, then
the configuration's POSTCONDITIONs (`SpecProcessor.getPostConditionSpecs`).
`-loadTrace` adds a CONSTRAINT and (unless the configuration has a VIEW) a VIEW
of `_JsonTrace`/`_TLCTrace`; `_TLCState` and `_TLCTraceSerialize`/`Deserialize`
are native (`Bi::TLCTraceState` & co.).

`TLCExt!CounterExample` is the counterexample bound while the postconditions
are checked after a violation (`Tool.checkPostConditionWithCounterExample`),
otherwise the empty one; `ce::build` ports `new CounterExample(trace, action,
loopOrdinal, isConsole)`: `[action |-> {<<<<i, s>>, a, <<j, t>>>>}, state |->
{<<i, s>>}]` with `s` the state (or its ALIAS) as a record and `a` the action
record of `t` (`RecordValue(Action)`: name, location of the action, and
`context`/`parameters` for parameterized actions; the action of a trace state
is found from its printed label). Where Java builds it:

* safety violation, deadlock, violated action property (`Worker.doPostCondition`,
  after the error trace): the trace is reconstructed again and each state's
  ALIAS is evaluated on its successor (like Java, the reconstruction counts
  coverage and repeats the side effects of the next-state relation);
* violation by an initial state: that state only, no ALIAS;
* liveness (`LiveWorker.printTrace`): prefix and cycle as reconstructed (no
  ALIAS) plus the edge closing the lasso (to the cycle start, or the
  stuttering step labelled with the last state's action);
  `AddAndCheckLiveCheck` (finite trace): the ALIAS'd states;
* simulation: the behavior with ALIAS (`SimulationWorkerError.getTrace`), the
  liveness lasso of `LiveCheck1` (stuttering closed by `Action.UNKNOWN`), or a
  violating initial state;
* `-continue`, DFID and a successful run: no counterexample.

`ToTrace` accepts only TLC's counterexample values (Java: `instanceof
CounterExample`). `-dumpTrace` formats: `json` and `tlc` are self-contained;
`tla`, `tlcplain`, `tlcTESpec` and `tlcaction` need the CommunityModules
(`IOUtils!Serialize` with format "TXT", `SequencesExt!ReplaceFirstSubSeq` on
strings and `FiniteSetsExt!FoldSet` are native, the first two falling back to
the TLA+ definition like the Java overrides); without the CommunityModules on
`TLA_LIBRARY` TLC stops with Java's error. `IOUtils!IODeserialize` is native
too (`IOUtils.ioDeserialize`: a `.vos` file read like `ValueInputStream`,
Java's error texts; `tests/op_args_io.rs`, `string_deserialize_tlc_test`). Output files of `json`, `tla`,
`tlcplain`, `tlcTESpec`, `tlcaction` are byte-identical to Java's
(`tests/counterexample.rs`); `tlc` files are equivalent (see below).

Values read by `readExternal` (`-loadTrace tlc` via `_TLCTraceDeserialize`;
the port also reads recovered queue states this way, where the recovered
intern table makes the check a no-op) and over the distributed wire carry
strings re-interned under this process's tokens, so the order in which the
writer listed a set's elements (or a function's domain) as normalized need
not be sorted here. Java's `SetEnumValue.createFromExternal` and
`FcnRcdValue.createFromExternal` trust the writer's flag anyway (only
`RecordValue.createFromExternal` drops it); a port `Value::Set` /
`FcnDomain::Values` must be sorted (merge-based `\cap`/`\cup`/`\`,
`find_in_sorted`, equality and fingerprints rely on it), so `vos.rs` checks
the order of such a set or domain (one comparison per element) and reads it
as unnormalized when it is not sorted. Before, `vars \cap DOMAIN
_TLCState(level)` in `_TLCTraceConstraint` could drop variables when the
dump and load runs interned the variable names in different orders, so the
replay pinned only some variables (`dump_load_trace::
load_trace_tlc_with_different_intern_order`; this also made
`test_safety_die_hard_alias_sup_dump_load_trace_tlc_auto_workers` fail ~2%
of runs). Java avoids that particular case because its `SetEnumValue.cap`
iterates the read set and binary-searches the local one; see "Intentional
divergences" for what Java gets wrong instead.

The test harness passes `-dump dot <tmp>/<test>.dot` and `-dumpTrace json
<tmp>/<test>.json` like `ModelCheckerTestCase` (unless the test overrides
`doDump()`/`doDumpTrace()`) and deletes both files after the run (writing the
state graph costs time: about 15% for the largest model, `pcal` Detlefs, ~110 s);
arguments
`states/...` (Java's `TLCGlobals.metaRoot`) are redirected to a directory under
the target directory.

## Checkpoints and recovery

`checkpoint.rs` ports `ModelChecker.checkpoint`/`recover` and
`TLCGlobals.doCheckPoint`: `-checkpoint n` sets the interval to n minutes
(`Integer.parseInt(n) * 60000` in int arithmetic, 0 disables); without
`-checkpoint` the interval is Java's default of 30 minutes (+42 ms), or the
system property `tlc2.TLCGlobals.chkpt` (ms). A checkpoint is taken by the
periodic work (first after 3 s, then every 60 s) once the interval has passed,
with the workers suspended (`suspendAll`; with one worker between two
states), after the periodic liveness check, and by `ModelChecker.cleanup` when
checkpoints are explicitly enabled, states are left and the run stopped
because of an error (`errState`) or a time bound. Messages and their order are
Java's: `Checkpointing of run <metadir>` / `Checkpointing completed at (...)`,
`Starting recovery from checkpoint <dir>/`, `AAAAAA` per behavior graph
(`LiveCheck.recover`), `Recovery completed. <fpset size> states examined.
<queue size> states on queue.`, and the `CheckpointSettings` warnings
(`TLC_CHECKPOINT_RECOVER_SETTINGS_MISMATCH`, `..._UNVERIFIABLE`,
`..._REVISION_MISMATCH`; the port's revision is "development").

The metadata directory is `FileUtil.makeMetaDir`'s:
`<-metadir or specDir/states>/<yy-MM-dd-HH-mm-ss.SSS>` named after the start
time, or the `-recover` directory (printed with Java's trailing separator).
After a successful run it is deleted (`FileUtil.deleteDir(metadir, true)`),
after a failed one only if empty, unless `tlc2.tool.ModelChecker.vetoCleanup`
is true. Recovery follows `modelCheckImpl`: no ASSUME/tautology check and no
initial states (they are regenerated only for the behavior graphs);
"states generated" starts at the size of the recovered fingerprint set
(`numberOfInitialStates = theFPSet.size()`), the depth counts the levels of the
states explored after the recovery (the queued states keep their level), so
the final distinct states, depth, violation and counterexample equal those of
an uninterrupted run with one worker, while "states generated" is
`distinct at the checkpoint + generated after it`. Exception, as in Java: a
liveness violation can be lost by recovery (see "Liveness after `-recover`"
below).

Files (Java's names and formats; Java and the port recover each other's
checkpoints, see `tests/checkpoint.rs`):

| File | Java | Interoperable |
|---|---|---|
| `vars.chkpt` | `InternTable.beginChkpt` (token counter, `UniqueString.write`) | yes; recovered first (`TLC.process`), so runtime-created strings keep their tokens. The tokens are Java's (see "UniqueString tokens"), the strings are written in the order of Java's hash table (`intern::java_table_order`, checked against a Java checkpoint), and variable locations are written as -1 (Java assigns them again) |
| `<root>-<w>.st`, `<root>-<w>.chkpt`, `<root>.st.chkpt` | `Worker.raf` trace files (`LongNat` predecessor pointer, `ShortNat` worker, fingerprint), `Worker.beginChkpt` | yes, byte-identical to Java's for the same run. The port keeps the trace in memory and appends the records added since the previous checkpoint (Java writes them as the states are found) |
| `queue.chkpt`, pool files `<n>` | `DiskStateQueue` (`len`, `loPool`, `hiPool`, buffers; 8192 states per pool file; `TLCState.write` with Java pointers into the trace files, `.vos` values) | yes (also with `-gzip`). The port's queue is in memory: each checkpoint writes all queued states (the first 8192 in the dequeue buffer, full pool files numbered after the previous checkpoint's, the rest in the enqueue buffer) |
| fingerprint set | `DiskFPSet.recover(TLCTrace)` | nothing is written; recovery re-inserts the trace's fingerprints (a duplicate is `SYSTEM_CHECKPOINT_RECOVERY_CORRUPT`) |
| `nodes_<i>`, `ptrs_<i>`, `dgraph_<i>.chkpt` | `AbstractDiskGraph` (`GraphNode.write`, node-pointer file) | yes. Java appends nodes as they are added; the port rewrites the files from its in-memory graph at each checkpoint (one record per node, in first-write order). Recovery rebuilds the graph like `makeNodePtrTbl`, including Java's loss of the tableau nodes that were only recorded and its "done" flags |
| `settings.chkpt` | `CheckpointSettings` | yes (revision `development`, so Java warns about a revision mismatch, and vice versa) |

Liveness after `-recover` (Java's behaviour, kept): the recovered behavior
graph holds only the nodes written before the checkpoint (`makeNodePtrTbl`
reads `ptrs_<i>` up to the checkpointed length) plus the initial states, which
`ModelChecker.recover` adds again (`liveCheck.addInitState`, i.e.
`recordNode`). The `(state, tableau node)` pairs that were only recorded in
memory for successors (`TableauDiskGraph.recordNode`) are lost, so a queued
non-initial state has no tableau node after recovery: `setDone` returns an
entry without nodes and exploring the state adds nothing to the graph (nor
does anything below it, unless it is reached again from a state that still
has nodes). A checkpoint taken after the last initial state left the queue
but before the violating cycle was written therefore loses a liveness
violation, and the recovered run reports "No error has been found". This was
verified against tla2tools.jar (an `AbstractDiskGraph.addNode` copy
instrumented to log every write, compiled against the jar): for
CodePlexBug08's `EWD840MC2`/`FalseLiveness2` with one worker, stopped by
`TLCSet("exit", TRUE)` at a given number of distinct states in time-bound
mode (so `cleanup` checkpoints), Java's recovered run from 1155 distinct /
125 queued exits 0 with no error and writes no graph node. From 1165 / 92 the
cycle is already in the checkpoint and it reports the violation. From 1152 /
163 (initial states still queued) it writes 18269 nodes and also reports the
violation. The port gives the same results at the same checkpoints
(`checkpoint::round_trip_liveness_lost_after_recovery`). With several workers
the last periodic checkpoint is timing-dependent, so either verdict can occur,
in Java as well (Java 2.20 recovering the same checkpoint files gives the same
verdict); `checkpoint::periodic_liveness_checkpoints_workers_repeated` checks
that every recovered run ends with the full run's distinct states and a
verdict that depends only on the checkpoint.

Model values are serialized as their creation index (`ModelValue.index`),
like Java. Java system properties are read from environment variables of the
same name: `tlc2.TLC.stopAfter` (seconds; time-bound model checking,
`AbstractChecker.scheduleTermination`), `tlc2.TLCGlobals.chkpt`,
`tlc2.tool.ModelChecker.vetoCleanup`.

Determinism in tests: Java's tests force checkpoints with `-checkpoint
35791` (`Integer.MAX_VALUE / 60000`, never reached) and an error or a time
bound (`CheckpointOnViolationTest`, `CheckpointWhenTimeBoundTest` with
`stopAfter`, translated by the generator to `.stop_after(5)`), or recover a
pre-made checkpoint (`CodePlexBug08EWD840FL2FromCheckpointTest`, whose
`setUp()` extracts `checkpoint.zip`: `.unzip_checkpoint(...)`). The port's own
round-trip tests use test hooks (not Java settings):
`checkpoint::set_test_stop_after_distinct(n, time_bound)` stops the search at
a deterministic point (checked every 64 states),
`checkpoint::set_test_stop_after_checkpoint` delays that stop until a
periodic checkpoint was completed (with several workers the first tick can
come after the stop point), and `checkpoint::set_test_periodic_ms` shortens
the periodic work's schedule.

Not ported: checkpoints of DFID (`DFIDModelChecker`, `-dfid` ignores
`-recover` apart from the intern table); JMX-forced
checkpoints (`checkpoint::force_checkpoint` is the port's equivalent). When
recovering with fewer workers than the checkpoint, Java ignores the other
workers' trace files; the port too, but it stops with
`SYSTEM_CHECKPOINT_RECOVERY_CORRUPT` if a queued state's trace record is in
one of them (Java fails later, when printing a trace). With more workers both
fail with `FileNotFoundException` for the missing `<root>-<w>.chkpt`.

## Distributed TLC

`crates/tlc/src/distributed/` ports `tlc2.tool.distributed` (server, workers,
distributed fingerprint sets, block selectors, smart proxy). The processes are
subcommands of the `tlc` binary named after Java's main classes (the fully
qualified names are accepted too):

| Command | Java |
|---|---|
| `tlc TLCServer [-config f] [-deadlock] [-tool] [-recover dir] [-checkpoint n] [-metadir dir] [-fp n] [-fpbits n] [-fpmem x] [-maxSetSize n] [-terse] [-nowarning] [-coverage n] Spec` | `java tlc2.tool.distributed.TLCServer ...` (`TLCApp.create`'s options and errors) |
| `tlc TLCWorker host` | `java tlc2.tool.distributed.TLCWorker host` |
| `tlc DistributedFPSet host` | `java tlc2.tool.distributed.fp.DistributedFPSet host` |
| `tlc TLCWorkerAndFPSet host` | `java tlc2.tool.distributed.fp.TLCWorkerAndFPSet host` |

Java's system properties are environment variables of the same name:
`tlc2.tool.distributed.TLCServer.port` (10997), `.expectedFPSetCount` (0:
the server holds the fingerprint set; n > 0: `DistributedFPSetTLCServer`
waits for n `DistributedFPSet`s), `.report` (progress interval, ms),
`.vetoCleanup`; `tlc2.tool.distributed.TLCWorker.threadCount` (worker
threads per worker process, default: the number of cores; each registers as
a worker of its own, like Java's `TLCWorkerRunnable`s);
`tlc2.tool.distributed.TLCTimerTask.timeout`;
`tlc2.tool.distributed.selector.bsf.staticselector` / `unlimitingselector` /
`limitingselector` and `tlc2.tool.distributed.TLCServerThread.BlockSize`;
`tlc2.TLCGlobals.chkpt`; `java.rmi.server.hostname` (the address a
fingerprint-set server advertises). Not a Java setting:
`TLC_DISTRIBUTED_BIND` (the address the server and the fingerprint-set
servers listen on, default all interfaces).

**Protocol** (`wire.rs`; not interoperable with Java's processes). Java ships
object graphs (`TLCState`s, `NextStateResult`, the `IFPSetManager` with its
RMI stubs) with RMI and Java serialization, which the port does not
reproduce. Instead, every connection carries length-prefixed frames
(big-endian `u32` length, then the payload). A client's first frame is a hello
(`"TLCD"`, protocol version 1, a role, role data), answered by a status:
OK, *not bound* (the server is still computing its initial states, Java's
`NotBoundException` for `TLCServerWORKER`; the worker prints "reachable but
not ready yet" and retries after √i seconds like Java), or an error. Then
requests (a tag byte and arguments) and replies (OK and a result, or an
error message) alternate. Roles and their requests:

* *control* (a worker process → server; Java's `TLCServerRMI` and `InternRMI`):
  the fingerprint polynomial, the spec's name/configuration/deadlock flag,
  the spec's files (`getFile`; the worker writes them into a temporary
  directory like `RMIFilenameToStreamResolver`, standard modules come from
  the worker's own copy), `intern(string)` (see below), the fingerprint-set
  manager (blocks until all `DistributedFPSet`s registered) and `isDone`;
* *worker* (`registerWorker`): after the hello (which carries the worker's
  URI, `rmi://host:port/threadId` with the connection's local port), the
  server sends `TLCWorkerRMI` calls on the connection: `getNextStates`
  (states → per fingerprint set: the new states and their fingerprints, the
  computation time and the number of successors; or a `WorkerException`
  with its states), `isAlive`, `getCacheRateRatio`, `exit`;
* *fpset* (`FPSetRMI` calls: put/contains, their block forms with bit
  vectors, size, statesSeen, checkFPs, checkInvariant, checkpoint/recover,
  close, exit) served by a `DistributedFPSet` (on a port of its own, like an
  exported remote object) or by the server for its own fingerprint set
  (`NonDistributedFPSetManager`: workers call `containsBlock` on the server);
* *fpset register* (`registerFPSet`): host name and address.

States are serialized with `.vos` (`ValueOutputStream`) in a wire variant
(`ValueOutputStream::wire`): UTF-8 strings and model values by name, so the
receiving process re-interns them. Workers obtain the tokens of all strings
they intern from the server (`UniqueString.setSource(InternRMI)`,
`tla_front::intern::set_source`), so all processes order strings and model
values (and thus fingerprint sets, records, symmetric states) identically.

Behaviour (Java's): the server parses the spec, recovers or computes the
initial states (`DoInitFunctor`: constraints, fingerprint, invariants and
implied inits of new or out-of-model states) without checking ASSUMEs, then
prints `TLC server at <host> is ready`; each worker thread registers;
`TLCServerThread`s hand out blocks of states chosen by the block selector
(default `StatisticalBlockSelector`: by the `TLCWorkerSmartProxy`'s measured
network overhead, at most 8192), the worker computes successors, drops those
hitting its `SimpleCache`, sorts them by fingerprint (`TreeSet<Holder>`),
partitions them by fingerprint set (`(fp & mask) % n`, the least significant
bits; `DynamicFPSetManager` rounds the expected count up to a power of two
for the mask), asks the sets which are new (`containsBlock`), checks
invariants and implied actions (before the constraints, as Java) and returns
them; the server adds them with `putBlock` and writes the trace. The main
thread prints progress every report interval and checkpoints. Errors are a
`WorkerException` (invariant/implied action/deadlock/incomplete successor, or
an evaluation error): the server prints **only the error trace** (Java's
`TLCServerThread` does not print the exception's message), the statistics
without the depth, and finishes. Worker failures: a call that fails while
the reply is read is "recoverable" (Java's `EOFException`):
`TLC_DISTRIBUTED_EXCEED_BLOCKSIZE`, the states go back to the queue and the
maximum block size is halved; any other failure is
`TLC_DISTRIBUTED_WORKER_LOST`, the worker is deregistered and its states
are re-queued; the keep-alive timers of server and workers (10 s, then
every 60 s) detect silent peers. At the end the server prints each worker's
statistics, exits the workers (`..., work completed at: <Date> Computed: n
and a cache hit ratio of r, Thank you!`; the worker replies to the exit
call before it counts its process latch down. Java counts down inside the
RMI call but `awaitTermination()` then sleeps 10 s, so the reply always
arrives; the port doesn't sleep, and replying first keeps the last worker
thread from ending the process before its reply is written, which would
make the server print "Ignoring attempt to exit dead worker"), reports success
(`reportSuccess(distinct, checkFPs(), statesSeen)`), the summary, and exits
the fingerprint sets (`<host>, work completed. Thank you!`). "States
generated" is Java's `workerStatesGenerated + statesSeen`, where each call
adds `statesComputed - nextStates.length` (the number of fingerprint sets,
as in Java); the depth is `TLCTrace.getLevelForReporting()`, the length of
the path to the last trace record written (approximate with several
workers). The server's exit status is 0 (Java: "TODO Implement exit status
for distributed TLC").

Like Java, distributed TLC does not check liveness (temporal properties are
ignored), coverage (`-coverage` prints a warning), ASSUMEs or
POSTCONDITIONs; `TLCGet`/`TLCSet` have no registers or statistics (no
`IdThread`, `mainChecker` or `simulator`): during the initial states the
server reports `TLC_FEATURE_UNSUPPORTED` ("TLCSet & TLCGet operators not
supported by distributed TLC."), on a worker the error ends the run with a
trace. Checkpoints (`-checkpoint`, `tlc2.TLCGlobals.chkpt`) are taken by the
server's main loop: `queue.chkpt` and pool files (`DiskStateQueue`, as for
TLC), `<spec>.st` and `<spec>.st.chkpt` (the single-file `TLCTrace` with
Java's record format), `vars.chkpt`; the server's own fingerprint set is
recovered from the trace, a `DistributedFPSet` writes `<name>.fp.chkpt` in
its temporary metadata directory (Java's `FPSet<millis>` directory: a new
process cannot recover it, as in Java).

**Java reference.** At the reference revision Java's distributed TLC does
not run: fingerprint sets are no longer RMI-exported (`FPSet.unexportObject`
is a no-op, "RMI not used"), so a worker fails with
`NotSerializableException: tlc2.tool.fp.MultiFPSet` when it fetches the
`FPSetManager`, and a `DistributedFPSet` fails the same way when it
registers; `DistributedTLCTestCase` skips its tests (`assumeTrue(false)`,
"broken with OffHeapDiskFPSet"). What can be compared (the server's output up
to "ready", init errors, option errors, the worker's start-up) is identical
apart from version strings and the temporary paths in SANY's `Parsing file`
lines; the rest follows Java's code.

Not ported / differences: the in-jar model (`ModelInJar`), mail
(`MailSender`), JMX (`TLCServerMXWrapper`, `TLCStatisticsMXBean`), custom
block-selector factories (`tlc2.tool.distributed.selector.factory`),
`tlc2.tool.distributed.TLCWorker.unsorted`; worker URIs use the worker
connection's port; values are transferred in their `.vos` form, except
that lazily represented sets keep their structure like Java serialization
keeps `SubsetValue`, `SetOfFcnsValue`, `SetOfRcdsValue`, `SetOfTuplesValue`,
`UnionValue`, `SetCupValue`/`SetCapValue`/`SetDiffValue` and `KSubsetValue`
(the wire format alone uses those classes' tags; `SetPredValue` and
`FcnLambdaValue` arrive enumerated as their `writeObject` sends them; operator
values and infinite sets cannot be sent, like `.vos`), so a violating state a
worker computed from a transferred state prints `SUBSET (1..8)` as in Java
(`lazy_sets_in_transferred_states`); the worker-side error message of a lost server
(`TLC_DISTRIBUTED_SERVER_NOT_RUNNING`) carries the port's I/O error text.

Tests: `tests/distributed.rs` ports `DieHardDistributedTLCTest`,
`EWD840DistributedTLCTest`, `EWD840DistributedWithFPSetTLCTest`,
`TSnapShotDistributedTLCTest` (the server in-process with a recorder, workers
and fingerprint sets as `tlc` processes on a free port of 127.0.0.1; the
DieHard and TSnapShot ports use one worker thread and `BlockSelector` so
that the search is breadth-first and the result deterministic),
`TLCSetTest`, `DistributedDoInitFunctorEvalExceptionTest`
(`TLCServerTestCase`), `TLCWorkerSmartProxyTest`, `DynamicFPSetManagerTest`,
`FPSetManagerTest`, and our own tests: equal distinct-state counts with 1-3
workers, 1-3 threads and 0-3 fingerprint sets, a trace with several
workers, deadlock, ignored liveness, a worker killed mid-run, a checkpoint of
a killed server recovered by a new one, `TLCWorkerAndFPSet`.
`DistributedDoInitFunctorInvariant(Continue)Test` are `ModelCheckerTestCase`s
in Java (plain TLC) and stay generated ports.

## SANY XML exporter

`crates/tla-front/src/xml.rs` ports `tla2sany.xml.XMLExporter`; the command
is `tlc XMLExporter [-o] [-t] [-r] [-u] [-I dir]... FILE` (also
`tlc tla2sany.xml.XMLExporter ...`), with Java's usage text, error messages
(`ERROR: ...`, SANY's error output) and exit codes (`XMLExporterExitCode`:
0 ok, 1 arguments, 2 SANY failure, 3-6 exporter bugs, 7 a character XML 1.0
cannot represent). As in Java, modules are looked up in the current
directory, then the `-I` directories, then the standard modules (not in the
spec's directory, and `TLA_LIBRARY` is not used); the root file too.

The export walks the semantic graph of `generator.rs` like the Java `export`
methods build their DOM, and `Elem::serialize` writes it like the JDK's
`Transformer` (declaration, two-space indentation, `&#13;`, `&#127;`-`&#159;`
and supplementary characters as character references, `]]>` split in CDATA,
empty elements as `<x/>`). What makes the output byte-identical:

* **uids**: every node gets `SemanticNode.myUID` in Java's creation order
  (`Graph::next_uid`): uid 0 is `nullSN`, the built-ins are created twice
  (static `Context` initialization, then `Context.reInit`), each file module's
  `Generator` creates `InAssumeDummyNode` (once) and four null nodes, and the
  generator allocates (or skips) uids where Java creates nodes, including
  nodes Java drops (the template `SubstInNode` of an INSTANCE, RECURSIVE's
  `OpDeclNode`) and nodes created before their children
  (`AssumeProveNode`). File modules are generated in
  `semanticAnalysisVector` order.
* **Hashtable orders**: `Context.getByClass` enumerates a module's
  `java.util.Hashtable` (keyed by `String.hashCode` of the symbol names,
  including the built-ins `Context.duplicate` copies first and the module
  names); this decides the order in which INSTANCE creates its definitions
  and implicit substitutions, and the order of `getConstantDecls` /
  `getVariableDecls` (`java_hashtable_order`).
* **The context table** is a `java.util.HashMap<Integer, Element>` filled when
  definitions finish exporting; its iteration order (bins by uid, resizes) is
  emulated (`java_hashmap_order`).
* **Locations** of the nodes are those of SANY's syntax nodes (parameters,
  bound identifiers, record fields, EXCEPT specs, CASE arms, `@`, proof steps
  ...), **levels** are exported where `getLevel()` would not throw (the
  `levelChecked` flags of `level.rs`), **pre-comments** are the JavaCC special
  tokens before the first token of a definition (`lexer::tokenize_with_comments`).
* The schema validation (skipped with `-o`) is done by `xsd.rs`, a validator
  for the subset of XML Schema that `sany.xsd` uses.

`scripts/compare_xml.py` runs Java's and the Rust exporter on every
test-model spec (`--args=...` for options, `--java-cache` to reuse Java's
results) and compares exit codes, stdout and stderr: 686 of 688 identical (all
622 exported by Java, also with `-t`, `-r` and `-u`); the two others are SANY
divergences listed in `docs/SANY_STATUS.md` (`IllegalOperatorTest`,
`sany/NestedModuleLetInstance`). On the semantic corpora of
`crates/tla-front/tests` all 38 specs Java exports are identical; the error
corpus differs only in SANY's error messages (also listed there).
`python3 scripts/compare_xml.py --write-fixtures` regenerates the Java
outputs of `crates/tla-front/tests/xml/expected`.

## Formatter

`crates/formatter` ports the TLA+ formatter of tla2tools (`formatter.*`,
upstream tlaplus-formatter). The command is `tlc formatter.Main [OPTIONS]
<FILE> [OUTFILE]` (also `tlc Formatter`), with Java's options (`-i/--indent`,
`-w/--width`, `-v/--verbosity ERROR|WARN|INFO|DEBUG`,
`--skip-ast-verification`, `-h/--help`), help text, exit codes and messages:
log records in java.util.logging's console format on stderr (`Nov 18, 2026
4:24:01 AM formatter.Main mainWrapper` / `SEVERE: ...`, local time), the
original spec on stdout plus the diagnostic on stderr when the AST check
fails, and, for exceptions Java does not catch (SANY errors,
`IllegalArgumentException` of `FormatConfig`), the JVM's `Exception in
thread "main" ...` report with Java's stack frames. Like Java, the default
indentation is 2 (the help text says 4), the formatted spec is printed with
an extra newline, and an output file is written as is.

How it is put together:

* **Syntax tree** (`st.rs`): the formatter works on SANY's concrete tree
  (`SyntaxTreeNode`: node kinds, `zero`/`one` heir arrays that may be `null`,
  token images, pre-comments, locations), which tla-front's parser does not
  build. `st::parse` is a second, independent port of the tree-building
  actions of `tla+.jj` (heir lists, `OperatorStack` reductions into
  `N_InfixExpr`/`N_PrefixExpr`/`N_PostfixExpr`/`N_FcnAppl`/`N_Times`,
  junction lists, `belchDEF`, proof-step images, `isFieldNameToken`,
  `T_IN`/`T_EQUAL`), reusing tla-front's lexer
  (`lexer::tokenize_with_comments`) and operator table. It only runs on
  modules tla-front has accepted, mirrors the lookahead decisions of
  tla-front's parser, and leaves the parser that TLC uses untouched. It lives
  in tla-front (`tla_front::st`), because TLC also runs it on every module it
  parses, for the order in which SANY interns token images (see
  "UniqueString tokens"). `Tree::dump` and the `dump_st` example print the
  tree in the format of `scripts/DumpST.java`; `scripts/compare_format.py
  --tree` compares the two: the trees of all 654 test-model/tla-front specs
  SANY accepts are identical to Java's.
* **Pretty printer** (`doc.rs`): a port of prettier4j 0.3.2 from its
  bytecode (no sources ship with tla2tools). Its renderer differs from
  textbook Wadler/Leijen in ways that decide the output: a group fits if its
  own flattened content fits the rest of the line (what follows is not
  considered), the column is not advanced past a laid-out group, a hard
  `line()` stays a line in a flattened group, widths are UTF-16 lengths, and
  `Text` docs merge on `append`. `toString()` is ported too
  (`OtherArmConstruct` indents by the length of `"Text [text=OTHER]"`).
* **Constructs** (`builder.rs`): one method per `constructs/impl` class,
  dispatched by node kind like `ConstructRegistry`; Java's exceptions inside a
  handler (index out of bounds, `null` heirs; evaluated eagerly where Java is,
  e.g. `Optional.orElse`) fall back to the generic handling with the same
  WARNING log record; asserts are not checked (no `-ea`).
* **SANY** (`format.rs`, `SANYWrapper`): tla-front loads and analyzes the spec
  (spec directory and `TLA_LIBRARY` as library paths); parse failures,
  semantic errors and SANY's failures become the Java exceptions with SANY's
  `Errors.toString()` messages. Like `SpecObj.loadSpec`, the PlusCal
  translation of the root module and of the modules it extends is validated
  (`pcal::validator`): the translator's messages (`Labels added.`,
  `Unrecoverable error: ...`) appear on stdout, its problems become SANY's
  warnings 4803-4805 or error 4003. The AST verification re-parses the output
  in a temporary directory next to copies of the spec's sibling modules and
  compares the trees with `AstComparator`.

`scripts/compare_format.py` runs Java's and the Rust formatter on every
test-model spec (`--args=...` for options, `--java-cache` to reuse Java's
results) and compares exit codes, stdout and stderr (log timestamps and
temporary directory names normalized): 686 of 688 identical with the default
options (2026-12-14; Java formats 618) and, on the earlier 677-file corpus, 675
of 677 with `-w 40`, `-w 120 -i 4`, `-w 20 -i 0`, `-w 1 -i 7` and
`--skip-ast-verification -w 60 -i 3` (Java formats 600-616 of them, the
others fail SANY or the AST check, identically). The two others are the SANY
divergences of `docs/SANY_STATUS.md` (`IllegalOperatorTest`,
`sany/NestedModuleLetInstance`). On `crates/tla-front/tests` all formatted
outputs and exit codes are identical; 29 error-corpus specs differ only in
SANY's semantic error messages (the known jar differences). The formatter's
own test resources are all identical.

## Runaway recursion (StackOverflowError)

A RECURSIVE operator or recursive function definition that never terminates
makes Java overflow the JVM stack; the `StackOverflowError` (no `Exception`,
no message) ends up in whichever `catch (Throwable)` is outermost on the way.
`tlc::stack` emulates it: every thread that evaluates has a known stack
(`stack::EVAL_STACK`, 512 MB: the main evaluation thread that `main.rs`
starts, the BFS/simulation/distributed workers; DFID runs on the main
thread), and `stack::check()` compares the stack pointer with a per-thread
limit (its lowest address plus a margin of 1/8 of the stack, at most 32 MB,
read from `pthread_get_stackaddr_np`/`pthread_getattr_np` on a thread's first
check) and raises `EvalError::stack_overflow()` (EC.SYSTEM_STACK_OVERFLOW,
class `java.lang.StackOverflowError`). The check runs only where unbounded
recursion can happen, so ordinary evaluation does not pay for it: calls of
operators that lie on a cycle of references (`OpInfo::recursive`, computed
by `compile::mark_recursive` over the reference graph; `OpInfo::special` =
`constant || recursive` keeps `eval_call`'s hot path at one test), LET
definitions that can reach themselves (`LetDef::recursive`, from the local
names each definition refers to), applications of recursive function
definitions (`LambdaFcn::recursive`, the `RecFcn` path), closures (operator
arguments), the uncached evaluation of a constant definition, and the
successor enumerator's expansion of recursive actions. Measured on
`benchmarks/specs` plus a LET-heavy spec (1 worker, instructions retired,
5 interleaved rounds): -0.05% .. +0.01%.

What each handler reports (tests: `tests/stack_overflow.rs`, against Java's
output in `tests/expected/stackoverflow`):

* BFS, initial predicate (also through a constant definition, which
  `processConstantDefns` swallows at startup, and a recursive function):
  EC.SYSTEM_STACK_OVERFLOW, ModelChecker's call-stack replay ("The error
  call stack is empty."), exit 75. Initial state's invariant or liveness
  (DoInitFunctor's `catch (Throwable)`): TLC_INITIAL_STATE with the
  message, then the replay.
* BFS, next-state relation, a successor's invariant, implied action,
  constraint or fingerprint: `Worker.addElement` does not wrap it, so
  `doNextFailed(curState, null, e)`: the message and the trace to the
  current state, kept (no replay), exit 255.
* ASSUME: `checkAssumptions` catches `Exception` only; TLC.process prints
  the message, exit 255.
* DFID: initial predicate: `ECGeneralMsg("computing initial states", e)`
  (the class twice; Java's JVM stack frames are not printed), the
  nested-expressions line with `FastTool@..`, exit 75; an ASSUME: the same
  message, then the replay of `doInit` succeeds and the result is NO_ERROR
  (exit 0, with the initial states counted); an initial state's invariant:
  TLC_INITIAL_STATE with `e.getMessage() == null`, at which
  `MP.replaceString` stops (`%1%`/`%2%` printed), exit 0; `doNext`: the
  message and the trace (to the successor where it was being checked),
  exit 255.
* Simulation: computing/checking the initial states: TLC.process (message
  only, exit 255). In a worker (next-state relation, invariants, liveness):
  `SimulationWorker` catches `Exception` only, so the JVM prints
  `Exception in thread "Thread-<n>" java.lang.StackOverflowError` (and
  the frames) to stderr and the worker never posts a result: Java waits
  forever, printing a progress line every minute. The port prints the same
  line and then terminates (`Finished in ...`, exit 255,
  EC.ExitStatus.ERROR_SYSTEM): see "Intentional divergences".
* REPL (`tlc REPL "<expr>"` and the interactive REPL): `tlc2.REPL` catches
  `Exception` only (`processInput`, `main`), so the error escapes `main`:
  the JVM prints `Exception in thread "main" java.lang.StackOverflowError`
  and its stack trace to stderr and exits with 1 (the interactive REPL saves
  its history first, in `runREPL`'s `finally`). The port prints that first
  line and exits with 1; the JVM stack trace is JVM-dependent and not
  reproduced. (Other exceptions that escape `processInput`, e.g.
  `WrongInvocationException`, are caught by `main` and printed with exit
  code 0, as before.)
* Liveness: `astToLive` re-checks a constant-level leaf with TLC's
  `getLevelBound` (`AstToLive::lvb`), so `<>(R(x) > 0)` with `R(n) ==
  R(n + 1) + 1` (SANY level constant, the argument at state level) is a
  state predicate that overflows when the initial state is checked, as in
  Java (`liver_*`), instead of being evaluated at startup.
* A runaway recursive action in the next-state relation itself
  (`Next == A(0)`, `A(n) == A(n + 1) \/ ...`), which `Tool.getActionsAppl`
  expands at startup while its arguments are constant-level: Java swallows
  the StackOverflowError there (`catch (Throwable e) { /*SKIP*/ }`), so the
  deepest call becomes a plain action whose evaluation overflows again during
  the search, with the reports above (BFS/DFID: message and trace, exit 255;
  simulation: the worker hang). `checker::split_actions_op` stops expanding
  at `MAX_ACTION_EXPANSION_DEPTH` (1000) nested calls, or when
  `stack::check()` fails, and adds the call as a plain action. The number of
  subactions created before that point is JVM-dependent in Java (only
  observable in `-coverage` output and in which action simulation picks).

## REPL and PrettyPrint

`crates/tlc/src/repl.rs` ports `tlc2.REPL`: `tlc tlc2.REPL` (also `tlc
REPL`) prints the banner (`Welcome to the TLA+ REPL!`, the `TLC2 Version`
message, `Enter a constant-level TLA+ expression.`) and the prompt `(tla+) `
and evaluates each line; `tlc tlc2.REPL <expr>` evaluates one expression
without the banner (exit code 0 even on errors, like Java's TODO). As in
Java, every line becomes `replvalue == <line>` in a temporary module
`tlarepl` (`EXTENDS Reals,Sequences,Bags,FiniteSets,TLC,Randomization`, a
dummy variable `replvar`, config `INIT replinit NEXT replnext`) that is
processed like a spec (SANY, `SpecProcessor` with its startup evaluation of
constant definitions; all their output is swallowed, Java's
`ToolIO.TOOL` mode), then the body of `replvalue` is evaluated in an empty
state (`TLCState.Empty`: level 1, no variable values, no `IdThread`,
`mainChecker` or `simulator`, so `TLCGet`/`TLCSet` behave as in
distributed TLC) and printed with `toString` (no pretty-printing).
The REPL evaluates with TLC's construction-time conversion of function
constructors (`eval::HOOK_EAGER`, set only while the REPL evaluates; the
model checker keeps them lazy): like `Tool.evalAppl` OPCODE_nrfs with
`EvalControl.Clear`, a function constructor whose parameter domains are all
`Reducible` (enumerated sets, intervals) becomes a `FcnRcdValue` when it is
constructed, its body evaluated for every argument at once, wherever it
occurs (nested in another function's body, in set elements, records,
`SUBSET`/`[S -> T]` operands). `f[x]` (OPCODE_fa) evaluates `f` with
`KeepLazy`, which reaches everything evaluated for `f`, then the argument,
and applies `f` with the caller's control; `r.a` (OPCODE_rs) does not set
`KeepLazy`; a recursive function keeps `KeepLazy` in its control
(`makeRecursive`); `toFcnRcd` evaluates the body with the function's own
control. So `[x \in {1,2} |-> [y \in {1} |-> 1 \div 0]]`,
`SUBSET {[x \in {1} |-> 1 \div 0]}` or `[r |-> [x \in {1} |-> 1 \div 0]].r`
are evaluation errors, `Print`s happen in TLC's order (`<<Print(1, TRUE),
[x \in {1} |-> 1 \div 0], Print(2, TRUE)>>` prints only `1`), and
`[x \in Nat |-> ...]` stays symbolic. Before printing, the port
deep-normalizes the value (Java's `toString` normalizes sets, `SUBSET`,
`[S -> T]`) and normalizes the parameter domains of functions left lazy
(their symbolic `toString` prints them), so `{1, "a"}` or
`[x \in {1,"a"} |-> x]` are evaluation errors as in Java. A set
`{x \in S : P}` that cannot be enumerated prints as `SetPredValue.toString`
does: `{x \in Nat : <expression line 6, col 27 to line 6, col 31 of module
tlarepl> }` (the bound names, those of a tuple pattern `<<a, b>>` as
`a, b`, the predicate's location, a space before `}`; also with `-terse`
and in TLC's states and messages), and `e \in {x \in S : P}` whose
predicate throws an `EvalException` is "Cannot decide if element: ..."
(`SetPredValue.member`).
`Print`/`PrintT` go to the REPL (`TLC.OUTPUT`, a buffered writer flushed
after the result or after the error message; `PrintT` is not
pretty-printed there because Java's `ppr` of `toString("\n")` gives up).
Errors print `Error evaluating expression: '<line>'` and then, like
`processInput`: an `EvalException` as `tlc2.tool.EvalException: <msg>`; a
`TLCRuntimeException` with parameters as `[p1, p2]` (SANY's parse errors:
`In module tlarepl\n\nCould not parse module tlarepl from file
tlarepl.tla`; semantic errors: their `Errors` entries; `1.5`:
`TLC_CANT_HANDLE_REAL_NUMBERS`), otherwise its message without the
`tlarepl` location and with newlines replaced by spaces.

Java reads lines with jline. On a non-terminal it creates a "dumb"
terminal (the java.util.logging warning on stderr is reproduced, with
local time) and the port follows what that does: the prompt is printed,
input is not echoed, `\r` and `\n` both accept a line (CRLF yields an
empty second line), `^G` beeps (`\a` on stdout) and is not inserted, every
other character including tabs and NULs is inserted, EOF ends the REPL
(`Warning: ignoring partial line '...'` on stderr for a non-blank partial
last line). Accepted lines go through jline's history expansion
(`DefaultExpander`: `!!`, `!n`, `!-n`, `!prefix`, `!?substring?`, `!$`,
`!#`, `^old^new`; `'` toggles quoting, `\` escapes, `\u` skips four
characters; the character after `!n`/`^old^new^` is dropped as in jline; a
failed expansion leaves the line unchanged, which is why `[f EXCEPT ![1] =
2]` normally works) and are appended to the persistent history
`~/.tlaplus/history.repl` (`<epoch-millis>:<escaped line>`, the same file
Java uses) with `DefaultHistory`'s rules: lines starting with a space are
not recorded, lines are `trim`med, consecutive duplicates dropped, 500
entries in memory, the file is rewritten without duplicates and capped at
10000 entries once it exceeds 12500, a malformed file is ignored with a
warning. So the output of a session depends on the history file, exactly as
in Java. On a terminal, lines are read in the terminal's canonical mode (no
jline line editing or completion; this does not change the output).

`PrettyPrint.main` (`tlc tlc2.pprint.PrettyPrint value width [padding]`)
prints `width` stars, `PrettyPrint.pp(value, width, padding)` and the stars
again. Unlike `mypp` (used by `Values.ppr`), `pp` reports its failures as
`TLC Bug: error while parsing <value>\n<ParseException message>` (the
messages of `Parse`, e.g. `... ran off the end of the string while parsing a
set starting at index 0 in the value {1, 2\nIndex 5 out of bounds for length
5`) and then prints the value; missing or non-numeric arguments and
`Node.value()`'s `StringIndexOutOfBoundsException` end with Java's
`Exception in thread "main" ...` line on stderr and exit code 1.

`scripts/compare_repl.py` pipes the sessions `tests/expected/repl/*.in`
(with a fresh home directory, optionally a preloaded history) into both
REPLs and compares stdout (except the version line), the resulting history
file (except new timestamps) and the last stderr line, and runs 21
`PrettyPrint` argument lists; all identical. `--update` regenerates the
fixtures `tests/repl.rs` checks.

Differences the REPL revealed and that were fixed in TLC too: the `Reals`
module had Rust-only overrides (`Real` was a set, `/` and `Infinity` failed
with own messages; Java has no override: `Real == "Reals"`, so `1 \in Real`
and `1/2` fail with Java's messages now); a decimal literal was reported as
`TLC does not support real numbers: 1.5` instead of `TLC can't handle real
numbers.\n1.5`; `r.f` on a record without `f` used `RecordValue.apply`'s
message instead of `OPCODE_rs`'s (`Attempted to select nonexistent field "f"
from the record ...` with the location); an undefined `x'` was located
including the prime.

## TLATeX (tla2tex)

`crates/tla2tex` ports TLATeX (`src/tla2tex`): `tlc tla2tex.TLA <args>`
and `tlc tla2tex.TeX <args>` behave like `java -cp tla2tools.jar
tla2tex.TLA` / `tla2tex.TeX` (also the standalone binary `tla2tex
[TLA|TeX] <args>`). All options, messages, exit codes, the `.tex`,
`.dvi`/`.ps`/`.pdf` handling, `-tlaOut`, `-alignOut`, `-style`, `-shade`,
`-number`, PlusCal shading, the TeX-file mode (`tlatex`/`pcal`/`ppcal`
environments, `.new` and `.old` files) and the embedded `tlatex.sty` are
reproduced. Notes:

* Java statics that persist across calls (the tokenizers' mode/depth state,
  identifier tables) live in `TokState`/`ComState` for the whole run, so
  the TeX mode's environment-to-environment carry-over matches Java.
* Exceptions are panics with a `Thrown` payload caught in `main`; an
  uncaught `TLA2TexException` prints `Exception in thread "main"
  tla2tex.TLA2TexException: <msg>` and exits 1, like the JVM.
* Text is handled as UTF-16 (non-BMP characters count as two columns and
  are split like Java's `char`s; a lone surrogate is written as `?`), and
  float output emulates `Float.toString`.
* latex (and `-psCommand`) is run like `ExecuteCommand`: the command line is
  split on whitespace, output discarded, the exit status ignored. TLATeX
  reads the alignment file's `.log` that latex writes, so tests use
  `scripts/tla2tex_fake_latex.sh`, which writes a deterministic `.log`
  (and no `.dvi`) without a TeX installation.
* `-metadir`'s copy of the output back next to the input is
  `FileUtil.copyFile`, i.e. `Files.copy(..., REPLACE_EXISTING)`; the port
  follows JDK's `UnixCopyFile.copy` (same file: no-op; the target is
  deleted first, a non-empty directory target fails; a directory source
  makes an empty directory) and its error messages are the
  `java.nio.file.FileSystemException` ones: `<path>` for
  `NoSuchFileException`/`AccessDeniedException`/`FileAlreadyExistsException`/
  `DirectoryNotEmptyException`, otherwise `<path>: <strerror>`.

Tests: `crates/tla2tex/tests/java_fixtures.rs` runs 14 checked-in cases
(`tests/fixtures/<case>/`: command, inputs, Java's output files, stdout,
stderr, exit code; covering `-shade`, `-ps`, `-noPcalShade`, `-number`,
`-tlaOut`, `-alignOut`, `-style` and other layout options, PlusCal in both
syntaxes, the TeX mode, an illegal lexeme, command-line errors, and
`-metadir` with a successful copy and a failing one);
`crates/tlc/tests/tla2tex_dispatch.rs` checks the `tlc` dispatch.
`scripts/compare_tla2tex.py` runs the jar and the port on every `.tla` under
`crates/tlc/tests/test-model` with 11 option variants (default, `-shade`,
`-ps`, `-noPcalShade`, `-number`, `-tlaOut`, `-alignOut`, `-style` with
size options, `-noProlog -noEpilog`, `-metadir meta -latexOutputExt tex`,
and a TeX document built from the module) and compares all produced files
byte for byte, plus stdout, the first stderr line and the exit code: 7513 /
7513 identical (683 modules x 11 variants). `--write-fixtures` regenerates
the fixtures from the jar.

## UniqueString tokens

Java's `UniqueString` tokens (`InternTable`: `++tokenCnt`, from 1) order
strings, record fields and model values, and are the fingerprints of model
values (`ModelValue.fingerPrint`), so they decide e.g. the order in which a
spec with model values is explored (SpanTree). The port reproduces Java's
sequence: every string Java interns is interned at the corresponding point.
`scripts/intern_tokens.py` compiles an instrumented `InternTable`
(`-Dintern.log`, `-Dintern.all`, `-Dintern.trace`) and compares a Java run
with the port's (`TLA_INTERN_LOG=<file>`, `TLA_INTERN_ALL`); `corpus` does
it for every model of `tests/test-model`, `record` writes the reference files
of `tests/intern_tokens.rs` (5 specs: plain, SpanTree, standard modules with
overrides/INSTANCE/strings/`TLCModelValue`, a violation with ALIAS and
SYMMETRY, `-simulate`).

The sequence, in Java's order:

* `ModelConfig.parse` (before SANY): the configuration's model values and
  strings (`ModelConfig.interned`, `driver::pre_intern_model_values`).
* Class initializers and fixed tables, generated from a Java run into
  `tla_front::intern_java` by `scripts/gen_intern_tables.py`: SANY's
  (`SANY_INIT`: built-in operators, `Context`, null nodes, `Formal_i`),
  `TLAplusParser`'s (`PARSER_INIT`, at each parser construction),
  `SyntaxTreeConstants` (at the first non-terminal node), the `Generator`'s,
  `Action` (when `processConfig` creates the first action), `TLCGetSet`,
  `RecordValue` (first record, or the `TLCGet("config")` record),
  `CounterExample`, `RecordValue.PrintTLCState` (ALIAS), and the method names
  `processModuleOverrides` interns for each module that has a class in
  `tlc2.module`.
* Parsing, file by file in `SpecObj.loadSpec` order: the token images in the
  order SANY creates its syntax nodes (`st::intern_tokens` replays the
  tree-building of `st.rs` over the module's tokens, with `reduceString`
  results, corrected step numbers, `getMixfix` names such as `\in.`, and
  `$$_void`), then `--unknown--` (`Location`, when the root module is
  validated).
* Semantic analysis, module by module (`intern_string_literals`): string
  literals, the first `Selector`'s strings, the names `I!d` of `I == INSTANCE
  M`, step numbers, then the `Linter`'s strings ("Integers", "Naturals",
  "Reals" when its walk reaches an operator defined in a module, emulated by
  `semantic::LintWalk`).
* TLC: override method names, constant definitions (strings they create,
  `RecordValue` for a record literal), `Action`, the module POSSIBLE
  generates (and the modules it loads with `resolveDependencies`), the
  `TLCGet("config")` record (`AbstractChecker`/`Simulator.createConfig`),
  then the strings created while checking (`TLCGet`/`TLCSet`'s class, the
  counterexample record, ALIAS, `ToString`, ...), which take their tokens when
  Java's would.

The port's own sentinel model values (named `"\0..."`) take private tokens
(`intern::intern_private`, counting down from `u32::MAX`) that are not part of
the sequence and not written to checkpoints.

On `tests/test-model` (`scripts/intern_tokens.py corpus`, `-workers 1`), 511
of the 546 runs that finish in Java intern exactly Java's sequence. The others (and what still
differs in general):

* `processModuleOverrides` interns the method names in
  `Class.getDeclaredMethods()` order, which is unspecified (it varies between
  JVM runs), and `processModuleDefinition` interns the names `I!d` in the
  iteration order of a `Hashtable`: the port interns them in a fixed order
  (sorted method names; extendees, then definitions in order). The tokens of
  such a run of strings are Java's, but which string gets which may differ;
  the comparison sorts such runs. Methods of user-provided override classes
  are not interned (`UserModuleOverride`).
* A record literal the compiler folds away (in an `IF` with a constant
  condition, evaluated with a constant definition at startup) does not load
  `RecordValue`'s strings when Java would (6 `suite/test*` specs).
* `TLCGet` in the temporal formula processed by `liveness::specproc` (before
  the constant definitions, where Java processes it after them and after the
  first `Action`): `EWD840/MC02`, `suite/test51`.
* Runs that stop with an error: a configuration that does not parse (Java
  stops before SANY), a configuration or temporal-formula error that the port
  reports before Java creates its first `Action` (or after Java stopped: cyclic
  redefinitions), an undefined `M!d` (SANY interns the name while resolving
  it), parse errors (SANY goes on with other modules), and Java's error messages
  that become strings (`TLCExtTraceAlias`). (Some corpus pairs have no
  `.tla` of the cfg's name; Java then still processes the config.)
* There is no per-process reset: a second TLC run in the same process (the
  in-process tests) continues the table of the first, like a second run in
  the same JVM would.
* Distributed TLC: workers take their tokens from the server
  (`set_source`), which interns in the same order.

Cost: the second parse (`st::intern_tokens`) runs on every module TLC loads,
about +0.5 ms per run for a spec with the usual standard modules (median of
40 runs: 9.8 -> 10.1 ms for `tests/intern/specs/modules`, 9.5 -> 10.3 ms for
`suite/test1`). The hot paths are unchanged apart from a once-flag check when
a record literal is evaluated: on `benchmarks/specs` with `-workers 1` (15
interleaved runs, CPU time, median), Counter2D 0.302 -> 0.296 s, Philosophers
0.526 -> 0.530 s, TwoPhase 2.75 -> 2.78 s, Hanoi 0.175 -> 0.181 s, LazySubset
1.16 -> 1.14 s, all within the run-to-run noise (±4%).

## Known divergences (not yet ported)

* `-coverage` of a behavior spec taken from an INSTANCE (`WITH` or
  parameterized): Java reports its initial predicate and next-state
  relation as `<Action ...>` at the INSTANCE (the SubstInNodes of
  `Specs.addSubsts`) and counts the INSTANCE line; the port names them
  after the definitions inside the module (`<JM!Init ...>`, `<Action line
  .. of module M>`) and orders some lines differently. The counts and the
  model-checking results are the same.
* "TLC was unable to fingerprint" traces of a failed `equals`/`compareTo`
  nested in a tuple, function or record: Java's `TupleValue`,
  `FcnRcdValue`, `RecordValue` etc. rethrow a failure of an element's
  `equals`/`compareTo` with their own source too (`{<<{}>>, <<1>>}` adds
  the frame of `<<1>>`, whose `compareTo` called `1.compareTo({})`); the
  port adds only the source of the value that raised the type error. The
  error message and the rest of the trace are the same. (Fixing it means
  wrapping the error branches of the recursive `cmp_tlc`/`equals`.)
* `-Dtlc2.tool.liveness.statistics=true` (`AbstractChecker.LIVENESS_STATS`:
  the in/out-degree and SCC-size histograms of the liveness graphs) is
  ignored.

* SANY's progress output: outside `-tool` mode Java prints SANY's
  `Parsing file ...` (standard modules from a temporary directory extracted
  from the jar), `Semantic processing of module ...` and `Linting of module
  ...` lines and no `Starting SANY...`/`SANY finished.` (`SpecProcessor`
  prints `TLC_SANY_START`/`END` only if `TLCGlobals.tool`); the port prints
  `Starting SANY...`/`SANY finished.` in both modes and not SANY's progress
  lines. `scripts/diff_vs_java.py` normalizes these lines away.

* Runaway recursion (see above): the recursion depth at which the port
  reports the StackOverflowError differs from Java's (which depends on the
  JVM's thread stack size and frame sizes and varies between runs), so side
  effects inside the recursion (`Print`, `TLCSet`) repeat a different number
  of times; the JVM stack frames Java prints in some reports (DFID's
  `ECGeneralMsg`, `Exception in thread ...` in simulation workers and the
  REPL) are not reproduced. Recursion that does not go through a recursive definition
  (a deeply nested value or expression) is not guarded and can still
  exhaust the native stack. An overflowing evaluation touches the whole
  512 MB stack of its thread (resident memory). With several simulation
  workers, the port terminates when one overflows (Java's other workers
  keep generating traces until they finish, then Java hangs; see
  "Intentional divergences").
* REPL: the version line differs (as everywhere). `ENABLED` of an action
  reading the unassigned `replvar` (`ENABLED (replvar = 0)`) treats it as
  FALSE (Java: "identifier replvar is either undefined"). `Print` output of
  more than 8 KiB is flushed by Java's writer before an error message; the
  port prints it after. Java leaves its `tlarepl*` temporary directory
  behind; the port removes it. The history file is found via `$HOME`
  (Java: the `user.home` property). For a malformed history file see
  "Intentional divergences".

* `-terse`: Java's `SetPredValue.toSetEnum` (e.g. fingerprinting a state)
  replaces the set's `inVal` by the filtered result, so a `{x \in S : P}`
  kept lazy in a state (`S` not `Reducible`, e.g. `(1..2) \X (1..2)`)
  prints its result as the domain in a `-terse` trace
  (`{p, q \in {<<1, 2>>} : <expression ...> }`); the port prints `S`.
* `{<<p, q>> \in Nat \X Nat : P}` in a state: Java reports "Attempted to
  enumerate a set of the form s1 \X s2 ... \X sn, but can't enumerate s0"
  and "TLC was unable to fingerprint" with a fingerprint stack trace; the
  port reports "TLC threw an unexpected exception" (sizing `Nat`). For
  `{x \in Nat : P}` in a state both report "Attempted to enumerate
  { x \in S : p(x) } ...", but the port's nested-expressions list is empty.
* `UniqueString` tokens (string order, model-value fingerprints): see
  "UniqueString tokens" for the cases where they still differ from Java's.
* `PERIODIC` (config) is parsed but not evaluated by the periodic work.
* Cyclic redefinitions (see "Batch-B model-checking details") overflow
  after `eval::CYCLIC_REDEFINITION_DEPTH` (1000) nested calls, so a
  terminating one between roughly 850 and 1000 levels deep overflows in
  Java but not in the port (Java's depth limit depends on its thread stack
  and JIT state).
* `-fpmem`/`-fpbits` are
  only validated (the fingerprint set has no configured memory).
* Lazy sets in states: Java's `DiskStateQueue` writes states beyond its
  in-memory buffers (8192 states) to disk with `.vos`, so a state read back
  holds enumerated sets (and so do its successors' UNCHANGED variables); the
  port's queue stays in memory and keeps them lazy. An error trace's last
  states (`s1`, `s2`: the prefix is regenerated) can therefore print
  `SUBSET S` where Java prints the enumeration, for large state spaces only.
* Remaining evaluation-timing details: a definition that `LOCAL INSTANCE`
  (or an instance without substitutions) copies is evaluated again at
  startup like in Java (its `Print`s and draws), but the port keeps the
  first value for both copies; `[M] c <- d` substitutions are not part of
  the startup evaluation; with several workers, the liveness checker's
  regeneration of a counterexample can print a different number of
  `Print`s than Java's (its prefix runs on an executor thread
  concurrently with the cycle); `TLCExt!Trace` evaluated in a state
  constraint regenerates the explored state once more than Java; DFID's
  call-stack replay of the initial states does not re-check the states
  that were not checked before the failure.
* A builtin operator passed as an argument prints as its name; Java prints a
  `MethodValue` as `<Java Method: <java.lang.reflect.Method>>`.
* Simulation without `-continue`: after a violation, Java's worker threads
  keep generating behaviors while the main thread takes the error off the
  queue and prints it and the behavior; `Simulator.simulate` interrupts them
  only then. How much they do in that window depends on how expensive
  Java's behaviors are, not on the port: for cheap ones Java finishes all
  `num` behaviors in every run (`DieHard` with `-workers 1 -simulate num=100
  -depth 50 -seed 1`: 4982 states / 100 traces; the recorded Java outputs of
  `counterexample.rs` `siminv` and `lazy_state_values.rs` `simulate` with
  `num=3`), while slow ones stop early and their counts are racy:
  `cdot/ActionCompositionB` (liveness checking per behavior; the violation is
  in behavior 3) gives 65-82 states / 15-19 traces, and `gh1134/MCa` (every
  behavior prints an EXCEPT warning; the violation is in behavior 1) gives
  39-91 states / 16-39 traces plus further warnings. The port's worker goes on
  for at most 50ms after the violation, which reproduces the deterministic
  cases (checked: stopping at the violation instead turns 17 specs of the
  `-simulate` differential that match Java into count-only differences, e.g.
  `DieHard`, `DiffTrace*`, `DieHardAlias*`, `LetDef*Boxedb`, `IncompleteNext`,
  `RandomSubset`, and breaks the two recorded tests above). The port's
  behaviors are cheap, so for the racy cases it finishes all `num` behaviors
  (`ActionCompositionB`: 449 states / 100 traces; `MCa`: 196 / 100), which
  Java never prints; these differ in the count lines (and `MCa` in the
  number of EXCEPT warnings). When the violating behavior is the last one
  (`num=3` resp. `num=1` above) Java has nothing left to generate and its
  output, counts included, equals the port's (tested in
  `tests/simulation_reporting.rs`, as is `DieHard`). With `-continue` the
  counts after each violation are those at the time it is printed.
* Liveness: an action `<<A>>_e` inside a temporal property (e.g.
  `[]<>(<<A>>_x)`) whose A is not a boolean: Java's `LNAction.eval` reports
  "TLC threw an unexpected exception ... : Encountered an action predicate
  that's not a boolean." (EC.TLC_LIVE_ENCOUNTERED_NONBOOL_PREDICATE); the port
  evaluates the whole `<A>_e` and reports OPCODE_aa's "Attempted to evaluate
  an expression of form <A>_e, but A was not a boolean." with a
  nested-expressions list.
* SpecTE: the binary trace `<TE spec>.bin` is not written, in model checking
  or simulation (Java adds the `_TLCTrace!_TLCTraceSilent` postcondition
  whenever it generates a TE spec, unless `-noGenerateSpecTEBin`/`-noTEBin`;
  the port accepts those options and ignores them). The `.vos` serialization
  it needs exists (`vos.rs`, used by `-dumpTrace tlc`); only the
  postcondition is not added (`spec_te.rs`). In simulation Java's
  postcondition fails on a behavior that ends in an incompletely specified
  state.
* Checkpoints: see "Checkpoints and recovery" for what differs from Java
  (when files are written, recovery with a different number of workers,
  DFID); the intern table and its tokens are Java's.
* `.vos`: Rust de-duplicates by `Arc` pointer/interned string (Java by object
  identity), writes the variable-location field as -1, and its gzip output for
  larger data is valid but not zlib's exact encoding. A string-keyed function
  built with `:>`/`@@` is written as a `RecordValue` (Java: `FcnRcdValue`,
  normalized or not) and reads back as a record.
* Json: an unpaired UTF-16 surrogate read by `JsonDeserialize` cannot be held
  by a Rust string; it becomes `?`, which is how Java's UTF-8 encoders
  (console, files) write it, but such a string equals `"?"` (and two
  different unpaired surrogates are equal) where Java's do not. An escaped
  surrogate pair is one character, like in Java.
* `-dumpTrace tlc` files: the `.vos` divergences above (variable locations,
  gzip encoding; the string tokens are Java's) make them differ from
  Java's byte-wise; they read back identically (Java and the port read each
  other's files). `-dumpTrace dot` and `cbor` need the GraphViz/CBOR overrides
  of the CommunityModules, which are not ported (TLC reports the
  postcondition as false / failed).
* `-dump dot` does not write the behavior graph of liveness checking
  (`DotLivenessStateWriter`, `<file>_liveness.dot`) and is not written by DFID
  (`constrained`, the `IsNotInModel` states, is supported);
  `class,...` state writers are not supported.
* Debugger: see "Debugger" for the stepping differences.
* The `toFcnRcd` cache of a lazy function (see "Parity rules") is not used
  with evaluation hooks (`-coverage`, `-debugger`, the `CallStackTool`
  replay, the REPL), whose per-evaluation counts/frames stay as before, and
  `f[x]` of an already converted lazy function evaluates the body again
  (Java looks `x` up in `fcnRcd`: its `Print`s do not run again and an
  argument outside the domain gets `FcnRcdValue.apply`'s message).
* Formatter: an exception inside a construct handler is logged with Java's
  message for index errors (e.g. `∈` in a quantifier bound makes
  `QuantBoundConstruct` fail and fall back, as in Java); for `null` heir
  arrays (not seen in practice) the text approximates the JVM's helpful
  NullPointerException message. Temporary file names differ (they are random
  in Java too).
* XML exporter: the Java exporter's internal failures (exit codes 3-6) print a
  Java stack trace that the port does not reproduce; a schema-validation
  failure (never seen: the output is Java's) reports the port's own message.
  A `HashMap` bin of more than 8 context entries in a table of 64 or more
  bins would be a tree in Java (different iteration order); the exporter's
  dense uids make this practically impossible and it does not occur in the
  corpus.
* TLATeX: Java's stack frames after `Exception in thread "main" ...` are not
  printed. With `-debug`, the elapsed-time lines differ (as do the
  `Total execution time` lines, which are timing). When latex or the
  `-psCommand` cannot be started, the message is the macOS JDK's
  (`Cannot run program "X": Exec failed, error: 2 (No such file or
  directory) `); other JDKs word it differently.

## Intentional divergences

Policy (project decisions 3 and 4): the port never replicates Java hangs or
JVM crashes (a `NullPointerException` or other uncaught exception, a worker
thread that dies and leaves TLC waiting forever), nor Java bugs that make TLC
compute wrong verification results. In those cases it computes the correct
result, prints Java-identical output wherever Java is correct (Java's error
text up to the point of failure, then terminating as TLC does for other
fatal errors), and the case is listed in this section. Cosmetic Java quirks
that do not change results are still replicated (e.g. DFID's exit 0 after an
ASSUME's StackOverflowError, literal `%1%`/`%2%` in a message, odd exit
codes).

* `-simulate`, a StackOverflowError in a simulation worker (next-state
  relation, invariant, liveness; also a runaway recursive action that
  `Tool.getActionsAppl` left unexpanded): Java prints `Exception in thread
  "Thread-<n>" java.lang.StackOverflowError` to stderr and then waits for
  the dead worker forever, printing a progress line every minute (with
  several workers, after the others finished their traces). The port
  prints the same line, then `Finished in ...` and exits with 255
  (EC.ExitStatus.ERROR_SYSTEM) (`simulate::uncaught_stack_overflow`; tests
  `next_sim`, `inv_sim`, `live_sim`, `so4_split_sim` in
  `tests/stack_overflow.rs`). See "Runaway recursion (StackOverflowError)".
* Simulation with liveness checking and an ALIAS (`AliasLasso.cfg`,
  `AliasStuttering.cfg` with `-simulate`): Java's `LiveCheck1` hands the
  predecessor of the first printed state (null) to `Tool.evalAlias`, which
  fails with a `NullPointerException` ("Cannot invoke
  \"tlc2.tool.TLCState.lookup(util.UniqueString)\" because \"s\" is null") and
  reports "TLC threw an unexpected exception" instead of the counterexample.
  The port prints the counterexample (the ALIAS of the first state evaluated
  without a successor), as model checking does.
* `x' = {y \in SUBSET 3 : TRUE}` (a lazy successor value that cannot be
  fingerprinted): Java's second report of the failure is a
  `NullPointerException` ("Cannot read field \"state\" because
  \"currentStateInfo\" is null"); the port reports the evaluation error again.
* `-loadTrace tlc` and other `.vos` reads (`IODeserialize`): a
  set of strings or model values (or a function with such a domain) read by
  `readExternal` whose writer's normalized order is not sorted under the
  reader's intern tokens. Java's `SetEnumValue.createFromExternal` and
  `FcnRcdValue.createFromExternal` trust the writer's `isNorm` flag, so Java
  prints the set in the writer's order, binary-searches it in `\in` (and can
  wrongly report non-membership), and compares/fingerprints it in the stale
  order (unequal to the same set built locally). The port re-checks the
  order in `vos.rs` and reads such a set as unnormalized, so it behaves like
  a locally built set (see "Counterexamples, -dumpTrace and -loadTrace";
  test `dump_load_trace::load_trace_tlc_with_different_intern_order`).
* REPL: an unescaped trailing `\` in the history file makes Java's REPL end
  with a stack trace; the port ignores the file like other malformed
  history files.

## Benchmarks

`crates/tlc/benches/` (criterion, in-process) and `scripts/bench_vs_java.sh`
(end-to-end wall clock against `tla2tools.jar`). See `docs/BENCHMARKS.md`.

Lazy arguments of operator parameters (see "Lazy operator arguments"):
applying an operator parameter now binds thunks like any user-defined
operator call instead of evaluating the arguments first. On
`benchmarks/specs` (Counter2D, Philosophers, TwoPhase, LazySubset; 1 and 4
workers, median of 5 interleaved runs, CPU time) the change is within noise
(−6%…+1.5%); a micro-benchmark that does almost nothing but apply operator
parameters (`Fold(Op(_, _), acc, s)` over a sequence with `Add`/LAMBDA,
982802 states) takes 12.6% more CPU time with 1 worker. Eager evaluation
would differ from Java whenever a parameter is primed, unused (errors) or
has side effects, so the cost is kept.

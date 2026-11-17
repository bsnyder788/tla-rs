# SANY port status (`crates/tla-front`)

Reference: `tlatools/org.lamport.tlatools` — `javacc/tla+.jj`, `src/tla2sany/**`, tests in `test/tla2sany/**`.

## Done

### Lexer (`lexer.rs`, port of the `tla+.jj` token manager)
- DEFAULT/PRAGMA states: everything before `----+ *MODULE` is skipped (spaces only between the dashes and `MODULE`, as in `_BM0/_BM1/_BM2`).
- Full keyword list with SANY's synonyms (`CONSTANTS`, `VARIABLES`, `ACTIONS`, `TEMPORALS`, `LEMMA`/`COROLLARY` = `PROPOSITION`, `AXIOM` = `ASSUMPTION`, `DEFS` = `DEF`), `[]ASSUME`, `[]PROVE`, `WF_`/`SF_`.
  `TRUE FALSE BOOLEAN STRING` are identifiers, as in SANY. `@` and `ℕ ℤ ℝ` are identifiers.
- Every ASCII, backslash and Unicode operator spelling (`Operators.OperatorSynonyms` plus the token list: `∀ ∃ ≜ ⟨ ⟩ ⟩_ → ← ↦ ∷ □ ◇ ¬ ∧ ∨ ∈ ⁺` ...). Backslash words use longest match (`\inx` is `\in x`, `\mod` is `\` `mod`; `?` and `\mod` are not operators).
- Numbers (`\b \o \h` forms, arbitrary size), decimals (`1.5`, also `1 . 5` as in SANY), string escapes (`\" \\ \n \t \r \f`, anything else is a lexical error), nested `(* *)` and `\*` comments, tab stops of 8.
- Proof step tokens (`<1>2`, `<1>a.`, `<*>`, `<+>`, `<1>.`), the DEFBREAK text `-|-`, SANY's unusable BAND/BOR tokens (`x./\`).

### Parser (`parser.rs`)
- One-to-one port of the grammar productions: `belchDEF` (DEFBREAK insertion) decides where a definition body ends; expressions use a literal port of `OperatorStack.reduceStack` with `Operators.CanonicalOperators` precedence ranges, mixfix `-`, nfix `\X`, and SANY's precedence-conflict errors.
- `JunctionListContext` (`isAboveCurrent`, `isNewBullet`) for bulleted `/\`/`\/` lists (only `/\ ∧ \/ ∨` can be bullets), and `checkIndentation`.
- Proofs (THEOREM/PROPOSITION/LEMMA/COROLLARY, ASSUME/PROVE with NEW/CONSTANT/VARIABLE/STATE/ACTION/TEMPORAL, step levels `<n>`/`<*>`/`<+>`, BY/OBVIOUS/OMITTED/PROOF, QED, SUFFICES, HAVE, TAKE, WITNESS, PICK, CASE, DEFINE, USE/HIDE [ONLY] ... DEF/MODULE), with SANY's level checks ("step's number has bad level", ...).
- Subexpression selectors (`Op!1`, `Op!<<`, `Op!:`, `Op!@`, `Op!lab(1,2)`, `Op!(a,b)`, `M!+(a,b)`, `F!-.(4)`), prefix application of operator symbols (`+(4,6)`), bare operator arguments (`BoxTest([])`, `F(+)`), LAMBDA, labels with `labelDoesNotChangeParse`, record field names that are keywords (`isFieldNameToken`), `matchFcnConst` behaviour of `{...}`/`[...]`, fairness expressions with SANY's `FairnessHook`.
- Nested modules, LOCAL, RECURSIVE, INSTANCE substitutions with operator symbols.
- Error messages follow SANY (`Was expecting "..."\nEncountered "x" at line L, column C and token "y"`, `Precedence conflict between ops ...`, `Item at ... is not properly indented inside conjunction or  disjunction list item at ...`, ...).
- Module loading (`lib.rs`): spec dir, extra paths, `TLA_LIBRARY` (path-separator list, like Java's `TLA-Library`), bundled standard modules (incl. `_Possible`, `_TLCActionTrace`, `_TLCTESpec`, `_JsonTrace`, ...), then the monolith fallback (`MonolithSpecExtractor`: a module defined after the root module's `====` in the root file).

### Operator name mapping (Rust AST name -> SANY canonical, `parser::sany_canonical`)
`/\`->`\land`, `\/`->`\lor`, `~`->`\lnot`, `<=>`->`\equiv`, `<=`->`\leq`, `>=`->`\geq`, `\X`->`\times`, `(+)`->`\oplus`, `(-)`->`\ominus`, `(.)`->`\odot`, `(/)`->`\oslash`, `(\X)`->`\otimes`; all other names are already SANY's (`\union`, `\intersect`, `\o`, `/=`, `-.` for prefix minus, ...).

### Semantic analysis
Two cooperating passes, combined by `semantic::sany_report` (which `analyze`/`analyze_file` and TLC use):
- `semantic.rs`: name resolution and most generation-time errors: 4200-4206, 4220-4224, 4240-4243, 4260-4262, 4270, 4271, 4274, 4275, 4355, 4357, 4800-4802 (linter).
- `generator.rs` + `gen_expr.rs`: a port of `tla2sany.semantic.Generator` that builds SANY's semantic graph (`level.rs`: OpApplNode, OpDefNode, ThmOrAssumpDefNode, LabelNode, LetInNode, SubstInNode/APSubstInNode, AssumeProveNode, InstanceNode, ...) including `selectorToNode` (subexpression names `Op!1`, `Op!lab(a)`, `Thm!2!<<`, `<1>2!lab`, `I(x)!Op`, `!:`, `!@`), `generateLabel`, `processLetIn` with LET-level RECURSIVE (kept in `Module::let_recursive`), `processExcept`, `processFunction` (recursive function specs). It supplies the codes 4004, 4005 (selector errors, unresolved infix/prefix/postfix operators), 4291-4294, 4330-4337 (labels), 4350, 4351.
- `level.rs`: faithful port of the `levelCheck` methods (level, levelParams, levelConstraints, argLevelConstraints, argLevelParams, allParams, nonLeibnizParams, recursive sections) giving all level errors: 4205, 4206, 4244-4247, 4272, 4273, 4290, 4310-4315, 4352-4354, 4356. As in SANY, level errors of a module are shown only when no errors were reported before.
- The generator runs on a thread with a large stack; if it panicked, the level errors of `semantic.rs`'s simplified level computation are used instead.
- File modules are generated in `SpecObj.semanticAnalysisVector` order (`semantic_order`: extendees, then instancees, then the module), like SANY.
- For the XML exporter the graph also mirrors what Java's nodes expose: `SemanticNode.myUID` in Java's creation order (`Graph::next_uid`, see "SANY XML exporter" in `docs/PORTING.md`), the order of SANY's `Context` hashtables (INSTANCE creates definitions and implicit substitutions in it; `getConstantDecls`/`getVariableDecls`), the locations of SANY's syntax nodes, literal values, pre-comments, proof levels and the USE/HIDE/BY details (`level::ExportInfo`).
- `@`-steps of proofs (`<1>4. @ = e`: `$Nop` of the previous step's right side) are generated as in SANY.
- The loader reports circular dependencies among files like `SpecObj.nonCircularityTest` (`Circular dependency among .tla files; dependency cycle is: ...`, a fatal parse error).

### Tests (`crates/tla-front/tests/`)
- `corpus.rs`: all 355 tree-sitter corpus tests (`test/tla2sany/corpus`) — accept/reject parity incl. SANY's known deviations.
- `precedence.rs`: OperatorPrecedenceTests (~10k combinations incl. tree shape), OperatorAssociativityTests, CanonicalOperatorTests.
- `parser_misc.rs`: ParseErrorTests, ProofTests, BelchDefTests, TokenizerTests, IncrementalSyntaxParseTests, lexical errors.
- `test_model.rs`: every `.tla` in `crates/tlc/tests/test-model` and the semantic corpora parses, except the files SANY rejects.
- `semantic.rs`: SemanticErrorCorpusTests (one test per file; only the PlusCal checksum warnings 4803-4805 are `#[ignore]`d), SemanticCorpusTests (no errors), TestLevelChecking, TestErrors, Github723Test, RecursiveDefDeclMismatchTest, IllegalOperatorTest, ETest5 message.

### test-model files SANY rejects at parse time
`pcal/bug-05-12-10.tla` (module name not an identifier), `suite/test30-true.tla` (`=` for `==`), `suite/test49b.tla`, `suite/test49c.tla` (`\mod` is not an operator).

### SANY output inside TLC (`crates/tlc/src/driver.rs` uses these)
- `semantic::sany_report(&ModuleSet)`: SANY's per-module `*** Warnings` / `Semantic errors:` blocks (level-checking errors only when there are no other errors, as SANY level-checks only after successful analysis) and the linter's record-field warnings (`Linter.lintRecords`, incl. `isBuiltFromDeclarations` and the same-domain suppression), with field-name locations.
- `sany_parse_failure_output`: `***Parse Error***`, `Was expecting`, residual stack trace (parser keeps SANY's bpa/epa frame names), `Fatal errors while parsing TLA+ spec in file ...`; also the file-name / module-name mismatch (`File name 'x' does not match ...`), now a load error.
- Level checks added: operator argument level constraints (`Level error in applying operator I!Foo`), INSTANCE substitution levels against assumptions/theorems (4245), non-constant CASE/HAVE/TAKE/WITNESS for temporal goals (4352/4353).
- `selectors::rewrite` (run by `load`): subexpression names (`Op(a)!lab(1)!2`, `F!3`, `Thm!:`, `Def!@`, `I(x)!J!Op!<<`, LET definitions, labels with parameters, quantifier bodies `!(a,b)`) become references to synthetic `__sel_<n>` definitions inserted after the head definition; referenced named theorems get a `T == stmt` definition. `ModuleSet::get_parsed` gives the unrewritten modules (used by the semantic analysis and `varorder`). Label parameters are kept in `ExprKind::Label` names as `lab(x,y)`.

### XML exporter (`xml.rs`, `xsd.rs`; `tlc XMLExporter`)
Port of `tla2sany.xml.XMLExporter` (options `-o -t -r -u -I -help`, usage text, exit codes, error output, schema validation against the bundled `xml/sany.xsd`). Output byte-identical to Java for every test-model spec Java exports (`scripts/compare_xml.py`; details in `docs/PORTING.md`). Tests: `tests/xml_exporter.rs` (the hand-ported `test/tla2sany/xml` tests and a comparison with Java's output for `tests/xml/manifest.txt`).

Fixes made for it that also affect SANY's analysis: the scope of an ASSUME/PROVE step's NEW declarations (visible in its own proof, or for SUFFICES in the rest of the proof; before, a following step could see an earlier step's declarations), a `LOCAL` definition of a `RECURSIVE` operator stays non-local as in SANY (`endOpDefNode` keeps the declaration's localness), LET definitions are not in the module's `getOpDefs`, a nested module's own context includes the definitions of the modules it extends even when the enclosing module extends them too, `levelCheckSubnodes` skips module instances, and parentheses count in the extent of an enclosing construct (quantifier bodies, LET, IF, LAMBDA, labels, `[A]_(v)`).

## Missing
- Full syntax-tree comparison of the corpus tests (needs SANY's concrete tree / the tree-sitter translator); only acceptance is compared.
- PlusCal checksum warnings 4803-4805 (`pcal.Validator` hashes the PlusCal AST; needs the PlusCal translator).
- Java-API tests: RefersTo/IsLevel assertions of SemanticCorpusTests, TestSubexpressionSelectors, TestInstanceNode, `Context`/`SymbolTable` tests.
- When an instantiated module has errors, SANY also reports "Substitution error, probably due to error in module being instantiated." for each of its definitions with a missing body; the port does not (the first errors and the exit code are the same).
- Known differences from the reference jar (`tla2tools.jar`), checked with Java SANY over `crates/tlc/tests/test-model` (630 of 632 semantic outputs identical):
  `IllegalOperatorTest` (the jar reports the extra OpApplNode check "Argument number 1 to operator ... should be a 1-parameter operator" at the whole application; the upstream test this port follows expects the argument's location) and `sany/NestedModuleLetInstance` (the jar's monolith extraction reports the nested module as multiply defined).
  On the semantic error corpus several error messages of the jar differ from the source tree the tests come from (e.g. "check for warnings about multiple declarations", the extra OpApplNode arity errors, locations of multiply-defined parameters); those follow the source tree.
- Model-value fingerprints use the Rust intern ids, which differ from Java's absolute `UniqueString` ids (Java pre-interns many strings), so traces that depend on fingerprint order (e.g. `examples/SpanningTree/SpanTree.cfg`) can differ.

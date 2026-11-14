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

### Semantic analysis (`semantic.rs`, opt-in: `semantic::analyze(&ModuleSet)` / `analyze_file(path, extra)`)
Reports SANY error codes and messages for: 4200, 4201, 4202, 4203, 4204, 4205 (prime/UNCHANGED/ENABLED/action/fairness argument levels), 4206, 4220, 4221, 4222, 4223, 4224, 4240-4243, 4260, 4261, 4262, 4270, 4271, 4274, 4275, 4290, 4291, 4292, 4294, 4310-4315, 4333, 4336, 4355, 4357, 4800, 4801, 4802 (linter). Levels use a simplified algorithm (application level = max of body level and levels of arguments for parameters occurring in the body).

### Tests (`crates/tla-front/tests/`)
- `corpus.rs`: all 355 tree-sitter corpus tests (`test/tla2sany/corpus`) — accept/reject parity incl. SANY's known deviations.
- `precedence.rs`: OperatorPrecedenceTests (~10k combinations incl. tree shape), OperatorAssociativityTests, CanonicalOperatorTests.
- `parser_misc.rs`: ParseErrorTests, ProofTests, BelchDefTests, TokenizerTests, IncrementalSyntaxParseTests, lexical errors.
- `test_model.rs`: every `.tla` in `crates/tlc/tests/test-model` and the semantic corpora parses, except the files SANY rejects.
- `semantic.rs`: SemanticErrorCorpusTests (one test per file; unimplemented codes `#[ignore]`d), SemanticCorpusTests (no errors), TestErrors, Github723Test, RecursiveDefDeclMismatchTest, IllegalOperatorTest, ETest5 message.

### test-model files SANY rejects at parse time
`pcal/bug-05-12-10.tla` (module name not an identifier), `suite/test30-true.tla` (`=` for `==`), `suite/test49b.tla`, `suite/test49c.tla` (`\mod` is not an operator).

### SANY output inside TLC (`crates/tlc/src/driver.rs` uses these)
- `semantic::sany_report(&ModuleSet)`: SANY's per-module `*** Warnings` / `Semantic errors:` blocks (level-checking errors only when there are no other errors, as SANY level-checks only after successful analysis) and the linter's record-field warnings (`Linter.lintRecords`, incl. `isBuiltFromDeclarations` and the same-domain suppression), with field-name locations.
- `sany_parse_failure_output`: `***Parse Error***`, `Was expecting`, residual stack trace (parser keeps SANY's bpa/epa frame names), `Fatal errors while parsing TLA+ spec in file ...`; also the file-name / module-name mismatch (`File name 'x' does not match ...`), now a load error.
- Level checks added: operator argument level constraints (`Level error in applying operator I!Foo`), INSTANCE substitution levels against assumptions/theorems (4245), non-constant CASE/HAVE/TAKE/WITNESS for temporal goals (4352/4353).
- `selectors::rewrite` (run by `load`): subexpression names (`Op(a)!lab(1)!2`, `F!3`, `Thm!:`, `Def!@`, `I(x)!J!Op!<<`, LET definitions, labels with parameters, quantifier bodies `!(a,b)`) become references to synthetic `__sel_<n>` definitions inserted after the head definition; referenced named theorems get a `T == stmt` definition. `ModuleSet::get_parsed` gives the unrewritten modules (used by the semantic analysis and `varorder`). Label parameters are kept in `ExprKind::Label` names as `lab(x,y)`.

## Missing
- Full syntax-tree comparison of the corpus tests (needs SANY's concrete tree / the tree-sitter translator); only acceptance is compared.
- Semantic: exact level checking (Leibniz 4244, 4246/4247, 4272/4273; label/ASSUME-PROVE scope errors of suite/test210), label parameters (4330-4332, 4334, 4335, 4337), resolution of subexpression selectors and labels, proof checks (4350-4354, 4356), LET-level RECURSIVE (4293; the AST drops RECURSIVE inside LET, so forward references inside LET are not reported), PlusCal checksum warnings (4803-4805), `Context`/`SymbolTable` API tests, XML exporter.
- Known false positives of the simplified semantic pass on test-model: a few `@` uses and label placements (see `cargo run -p tla-front --example sany_check -- <dir>`).
- The semantic pass is not wired into `crates/tlc`.

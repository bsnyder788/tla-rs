# tla-rs

A Rust port of the [TLA+ tools](https://github.com/tlaplus/tlaplus) (SANY parser,
the TLC model checker and the PlusCal translator), aiming for behaviour identical to the Java implementation:
same accepted language, state counts, messages, counterexamples and exit codes.

**Status: work in progress.** 1011 tests pass, 3 fail and 143
are ignored (each with a reason); model checking with one or more workers, liveness
(incl. periodic checks), simulation, DFID, coverage, SpecTE generation, the Json
module, `TLCExt!CounterExample`, `-dumpTrace`/`-loadTrace`, `-dump` and the PlusCal
translator are ported, as are checkpoints and recovery and the debugger (`-debugger`, Debug Adapter Protocol). See [docs/PORTING.md](docs/PORTING.md) for the
architecture, the Java→Rust mapping, parity rules and roadmap, and
[docs/TEST_PORTING.md](docs/TEST_PORTING.md) for the state of the ported test suite.

## Build & run

```sh
cargo build --release
./target/release/tlc -config Spec.cfg Spec.tla      # same CLI as `java tlc2.TLC`
./target/release/pcal Spec.tla                      # same CLI as `java pcal.trans`
```

Supported TLC options include `-config`, `-deadlock`, `-workers` (a number or
`auto`), `-fp`, `-seed`, `-simulate`,
`-depth`, `-dfid`, `-difftrace`, `-continue`, `-view`, `-terse`, `-checkpoint`,
`-recover`, `-metadir`, `-gzip`,
`-tool`, `-noTimestamps`, `-nowarning`, `-coverage`, `-lncheck`, `-postCondition`,
`-dumpTrace` (formats `json`, `tlc`, and with the CommunityModules on `TLA_LIBRARY`
`tla`, `tlcplain`, `tlcTESpec`, `tlcaction`), `-loadTrace` (`json`, `tlc`), `-dump`
(plain and `dot[,colorize,actionlabels,stuttering,strict,snapshot]`), `-debugger
[nosuspend][,port=N][,nohalt]` and the SpecTE
options (`-generateSpecTE`, `-noGenerateSpecTE`, `-teSpecOutDir`). A few
others are accepted and ignored.

## Tests

```sh
cargo test                     # unit + ported Java tests
```

The Java JUnit tests are ported into `crates/tlc/tests/` (models copied from upstream
`test-model/`); `scripts/port_java_tests.py` generates the bulk of them.
`scripts/sweep.py <dir>` runs TLC over every spec/cfg pair and clusters errors.

```sh
python3 scripts/run_tests.py --jobs 6 --timeout 300          # every test in its own process; report in target/test-report.txt
JAVA=java python3 scripts/diff_vs_java.py crates/tlc/tests/test-model --jobs 6   # output diff against tla2tools.jar
python3 scripts/compare_pcal.py --test-args                    # PlusCal translations vs pcal.trans
```

## Benchmarks

```sh
cargo bench -p tlc                                   # criterion micro/meso benchmarks
TLA2TOOLS_JAR=/path/to/tla2tools.jar scripts/bench_vs_java.sh 5   # Rust vs Java, end to end
```

`bench_vs_java.sh` runs every spec in `benchmarks/specs/` with both tools (single
worker, `-fp 0`), reports median wall-clock times and fails if the reported state
counts differ.


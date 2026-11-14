# tla-rs

A Rust port of the [TLA+ tools](https://github.com/tlaplus/tlaplus) (SANY parser and
the TLC model checker), aiming for behaviour identical to the Java implementation:
same accepted language, state counts, messages, counterexamples and exit codes.

**Status: early, work in progress.** See [docs/PORTING.md](docs/PORTING.md) for the
architecture, the Java→Rust mapping, parity rules and roadmap, and
[docs/TEST_PORTING.md](docs/TEST_PORTING.md) for the state of the ported test suite.

## Build & run

```sh
cargo build --release
./target/release/tlc -config Spec.cfg Spec.tla      # same CLI as `java tlc2.TLC`
```

Supported options so far: `-config`, `-deadlock`, `-workers` (1), `-fp`, `-tool`,
`-noTimestamps`; others are accepted and ignored.

## Tests

```sh
cargo test                     # unit + ported Java tests
```

The Java JUnit tests are ported into `crates/tlc/tests/` (models copied from upstream
`test-model/`); `scripts/port_java_tests.py` generates the bulk of them.
`scripts/sweep.py <dir>` runs TLC over every spec/cfg pair and clusters errors.

## Benchmarks

```sh
cargo bench -p tlc                                   # criterion micro/meso benchmarks
TLA2TOOLS_JAR=/path/to/tla2tools.jar scripts/bench_vs_java.sh 5   # Rust vs Java, end to end
```

`bench_vs_java.sh` runs every spec in `benchmarks/specs/` with both tools (single
worker, `-fp 0`), reports median wall-clock times and fails if the reported state
counts differ.

## License

MIT, like the upstream tools (see `LICENSE-tlaplus`). Test models and standard
modules are copied from the upstream repository.

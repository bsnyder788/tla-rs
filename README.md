# tla-rs

A Rust port of the [TLA+ tools](https://github.com/tlaplus/tlaplus) (SANY parser,
the TLC model checker, the PlusCal translator and the formatter), aiming for behaviour identical to the Java implementation:
same accepted language, state counts, messages, counterexamples and exit codes.

**Status: work in progress.** 1406 tests pass, none fail and 109
are ignored (each with a reason); model checking with one or more workers, liveness
(incl. periodic checks), simulation, DFID, coverage, SpecTE generation, user operator overrides (as a library API), the Json
module, `TLCExt!CounterExample`, `-dumpTrace`/`-loadTrace`, `-dump` and the PlusCal
translator are ported, as are checkpoints and recovery, the debugger (`-debugger`, Debug Adapter Protocol),
distributed TLC (server, workers and fingerprint-set servers, with a TCP protocol of its own instead of Java's RMI),
SANY's XML exporter and the TLA+ formatter. See [docs/PORTING.md](docs/PORTING.md) for the
architecture, the Java→Rust mapping, parity rules and roadmap, and
[docs/TEST_PORTING.md](docs/TEST_PORTING.md) for the state of the ported test suite.

## Build & run

```sh
cargo build --release
./target/release/tlc -config Spec.cfg Spec.tla      # same CLI as `java tlc2.TLC`
./target/release/pcal Spec.tla                      # same CLI as `java pcal.trans`
./target/release/tlc XMLExporter Spec.tla           # same CLI as `java tla2sany.xml.XMLExporter`
./target/release/tlc formatter.Main Spec.tla        # same CLI as `java formatter.Main` (TLA+ formatter)
```

`tlc XMLExporter [-o] [-t] [-r] [-u] [-I dir] Spec.tla` exports SANY's semantic
graph as XML, byte-for-byte as Java's exporter (see "SANY XML exporter" in
[docs/PORTING.md](docs/PORTING.md)).

`tlc formatter.Main [-w width] [-i indent] [-v level] [--skip-ast-verification] Spec.tla [Out.tla]`
formats a spec like the formatter of tla2tools (output byte-identical to Java's,
including its check that the formatted spec parses to the same syntax tree); it
prints the result, or writes it to `Out.tla`. See "Formatter" in
[docs/PORTING.md](docs/PORTING.md).

Supported TLC options include `-config`, `-deadlock`, `-workers` (a number or
`auto`), `-fp`, `-seed`, `-simulate`,
`-depth`, `-dfid`, `-difftrace`, `-continue`, `-view`, `-terse`, `-maxSetSize`, `-checkpoint`,
`-recover`, `-metadir`, `-gzip`,
`-tool`, `-noTimestamps`, `-nowarning`, `-coverage`, `-lncheck`, `-postCondition`,
`-dumpTrace` (formats `json`, `tlc`, and with the CommunityModules on `TLA_LIBRARY`
`tla`, `tlcplain`, `tlcTESpec`, `tlcaction`), `-loadTrace` (`json`, `tlc`), `-dump`
(plain and `dot[,colorize,actionlabels,stuttering,strict,snapshot,constrained]`),
`-suppressMessages`, `-messagesAsErrors`, `-debugger
[nosuspend][,port=N][,nohalt]` and the SpecTE
options (`-generateSpecTE`, `-noGenerateSpecTE`, `-teSpecOutDir`). A few
others are accepted and ignored.

### Distributed TLC

```sh
# on the server (spec and config are read here; workers fetch them)
env 'tlc2.tool.distributed.TLCServer.port=10997' ./target/release/tlc TLCServer -deadlock Spec
# on each worker machine (threads: tlc2.tool.distributed.TLCWorker.threadCount, default #cores)
./target/release/tlc TLCWorker server-host
# optional: distributed fingerprint sets (start the server with
#   tlc2.tool.distributed.TLCServer.expectedFPSetCount=n in its environment)
./target/release/tlc DistributedFPSet server-host
```

The subcommands mirror Java's `tlc2.tool.distributed.TLCServer`, `TLCWorker`,
`fp.DistributedFPSet` and `fp.TLCWorkerAndFPSet`; Java system properties are
environment variables of the same name (set them with `env 'name=value' ...`).
The processes talk a protocol of their own and cannot be mixed with Java's.
See "Distributed TLC" in [docs/PORTING.md](docs/PORTING.md).

### Operator overrides (TLC as a library)

Java TLC lets users replace TLA+ definitions by Java methods on the classpath
(`@TLAPlusOperator`, `@Evaluation`, `@TLAPlusCallable`, classes named like a
module). The Rust port offers the same mechanism to programs that embed the
`tlc` crate: register Rust functions for a run and TLC matches, validates and
reports them like Java (`Loading ... operator override ...`, `Failed to match
...`), with the same precedence, levels and error wrapping:

```rust
use std::sync::Arc;
use tlc::overrides::{Evaluation, OverrideSet, TlaPlusOperator, UserOverrides};
use tlc::value::{Value, TRUE};

let ovr = UserOverrides::new().set(
    OverrideSet::new("my.Overrides")
        // @TLAPlusOperator: Sum(a, b) of module MySpec, on evaluated arguments.
        .operator(TlaPlusOperator::new("Sum", "MySpec", 2, |args| {
            match (&args[0], &args[1]) {
                (Value::Int(a), Value::Int(b)) => Ok(Value::Int(a + b)),
                _ => Err(tlc::overrides::runtime_error("Sum: integers expected")),
            }
        }))
        // @Evaluation: the action Step binds x' (lazy arguments, the states,
        // s1.bind); Ok(None) falls back to Step's TLA+ definition.
        .evaluation(
            Evaluation::new("Step", "MySpec", |ctx| {
                let x = ctx.s0_value("x").unwrap();
                if let Value::Int(i) = x {
                    ctx.bind("x", Value::Int((i + 1) % 10))?;
                    return Ok(Some(TRUE));
                }
                Ok(None)
            })
            .min_level(2),
        ),
);
let mut opts = tlc::driver::parse_args(&["-workers".into(), "4".into(), "MySpec.tla".into()]).unwrap();
opts.user_overrides = Some(Arc::new(ovr));
let exit_code = tlc::driver::run(&opts);
```

Registration is per run (in `Options`), the functions are `Send + Sync` and run
on TLC's worker threads, and a run without user overrides is unaffected. The
`tlc` binary itself registers none (there is no classpath scanning or plugin
loading). See "User overrides" in [docs/PORTING.md](docs/PORTING.md) for the
mapping to Java's annotations and the exact semantics.

## Tests

```sh
cargo test                     # unit + ported Java tests (all crates, incl. the formatter's)
```

The Java JUnit tests are ported into `crates/tlc/tests/` (models copied from upstream
`test-model/`); `scripts/port_java_tests.py` generates the bulk of them.
`scripts/sweep.py <dir>` runs TLC over every spec/cfg pair and clusters errors.

```sh
python3 scripts/run_tests.py --jobs 6 --timeout 300          # every test in its own process; report in target/test-report.txt
JAVA=java python3 scripts/diff_vs_java.py crates/tlc/tests/test-model --jobs 6   # output diff against tla2tools.jar
python3 scripts/compare_pcal.py --test-args                    # PlusCal translations vs pcal.trans
python3 scripts/compare_xml.py --java-cache /tmp/xml-java      # XML export vs tla2sany.xml.XMLExporter
python3 scripts/compare_format.py --java-cache /tmp/fmt-java   # formatter vs formatter.Main
```

## Benchmarks

```sh
cargo bench -p tlc                                   # criterion micro/meso benchmarks
TLA2TOOLS_JAR=/path/to/tla2tools.jar scripts/bench_vs_java.sh 5   # Rust vs Java, end to end
```

`bench_vs_java.sh` runs every spec in `benchmarks/specs/` with both tools
(`-deadlock -fp 0`, `WORKERS=1` by default), reports median wall-clock times
(including process/JVM startup), and fails if the reported state counts differ.

Measured on Apple M5 Pro (15 cores, macOS 26.5.2, `rustc 1.99.1`, OpenJDK 27.0.1
with `-XX:+UseParallelGC`), median of 3 runs, with identical generated/distinct
state counts on every run:

### Single worker (`WORKERS=1`)

| Spec | States (gen / distinct) | `tla-rs` | Java TLC | Speedup |
| --- | ---: | ---: | ---: | ---: |
| `Counter2D` | 1,470,001 / 490,000 | 0.201 s | 0.611 s | **3.04×** |
| `Hanoi` | 177,145 / 59,049 | 0.147 s | 0.478 s | **3.25×** |
| `LazySubset` | 20,200 / 10,201 | 0.850 s | 2.420 s | **2.85×** |
| `Philosophers` | 685,090 / 92,205 | 0.369 s | 1.145 s | **3.10×** |
| `TwoPhase` | 2,744,706 / 296,448 | 1.924 s | 4.122 s | **2.14×** |

### Multi-worker scaling (`WORKERS=4` and `WORKERS=8`)

| Spec | 4w `tla-rs` | 4w Java TLC | 4w Speedup | 8w `tla-rs` | 8w Java TLC | 8w Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Counter2D` | 0.105 s | 1.007 s | **9.59×** | 0.090 s | 0.863 s | **9.59×** |
| `Hanoi` | 0.065 s | 0.426 s | **6.55×** | 0.058 s | 0.427 s | **7.36×** |
| `Philosophers` | 0.127 s | 0.675 s | **5.31×** | 0.098 s | 0.638 s | **6.51×** |
| `TwoPhase` | 0.561 s | 1.665 s | **2.97×** | 0.355 s | 1.474 s | **4.15×** |

*(`LazySubset` halts on an invariant violation, so multi-worker runs stop at slightly different state counts depending on thread scheduling and are omitted from the multi-worker parity table.)*

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or http://www.apache.org/licenses/LICENSE-2.0)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or http://opensource.org/licenses/MIT)

at your option. See [NOTICE](NOTICE) for upstream `tlaplus` attribution.

### Contribution

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in the work by you, as defined in the Apache-2.0 license, shall be
dual licensed as above, without any additional terms or conditions.



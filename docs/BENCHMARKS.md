# Benchmarks: Rust port vs Java TLC

## How to run

```sh
# End to end, median of N runs per spec, verifies identical state counts:
JAVA=/path/to/java TLA2TOOLS_JAR=/path/to/tla2tools.jar scripts/bench_vs_java.sh 5

# In-process micro/meso benchmarks (FP64, value enumeration, whole specs):
cargo bench -p tlc
```

`bench_vs_java.sh` runs both tools single-threaded (`-workers 1 -fp 0 -deadlock`),
reports the median wall-clock time and exits non-zero if the
"states generated / distinct states" lines differ between the tools.

## Results (2026-11-13)

Apple Silicon (aarch64), macOS, OpenJDK 27.0.1 (`-XX:+UseParallelGC`),
tla2tools.jar nightly (rev d8fb231), Rust release build with mimalloc.
Median of 5 runs, 1 worker.

| Spec | States generated / distinct | Rust (s) | Java (s) | Speedup |
|------|-----------------------------|---------:|---------:|--------:|
| Counter2D (N=700)      | 1,470,001 / 490,000 | 0.51 | 0.93 | 1.84x |
| Hanoi (D=10, sequences) |   177,145 /  59,049 | 0.23 | 0.50 | 2.17x |
| Philosophers (N=9)     |   685,090 /  92,205 | 0.95 | 1.18 | 1.24x |
| TwoPhase (7 RMs, records/sets) | 2,744,706 / 296,448 | 4.99 | 4.30 | 0.86x |

State counts are identical between the two tools for every spec.

### Reading these numbers

* Java times include JVM start-up and SANY parsing (~0.4–0.5 s); the Rust port
  starts in a few milliseconds. For short runs this dominates the speedup.
* For the long-running, set- and record-heavy TwoPhase spec, Java's JIT is still
  ~15% faster. Profiles show FP64 fingerprinting (~30%, the same byte-at-a-time
  algorithm Java uses, needed for identical fingerprints) and allocation of
  persistent values (~25%) as the dominant costs. Planned work: per-string
  precomputed fingerprint contributions (FP64 is linear over GF(2)), fewer
  intermediate vectors in successor generation, and multi-threaded workers.
* Only single-worker runs are compared; the Rust port does not yet implement
  `-workers N > 1`.

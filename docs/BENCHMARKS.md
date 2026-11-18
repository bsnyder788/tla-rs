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

## Results (2026-11-14)

Apple Silicon (aarch64), macOS, OpenJDK 27.0.1 (`-XX:+UseParallelGC`),
tla2tools.jar nightly (rev d8fb231), Rust release build with mimalloc.
`bench_vs_java.sh 5` (median of 5 runs, 1 worker).

| Spec | States generated / distinct | Rust (s) | Java (s) | Speedup |
|------|-----------------------------|---------:|---------:|--------:|
| Counter2D (N=700)      | 1,470,001 / 490,000 | 0.27 | 0.72 | 2.65x |
| Hanoi (D=10, sequences) |   177,145 /  59,049 | 0.21 | 0.54 | 2.55x |
| Philosophers (N=9)     |   685,090 /  92,205 | 0.89 | 1.28 | 1.45x |
| TwoPhase (7 RMs, records/sets) | 2,744,706 / 296,448 | 4.31 | 4.63 | 1.07x |
| VoteProof MC (no PROPERTY)¹ | 2,337,457 / 36,813 | 9.9 | 13.4 | 1.35x |

¹ `test-model/VoteProof/MC.tla` with the PROPERTY removed from `MC.cfg`, run
without `-deadlock` (it stops at a deadlock at depth 7); median of 3.

State counts are identical between the two tools for every spec.

### Performance pass (2026-11-14)

Rust-only A/B against the previous build (interleaved runs, best of 7):

| Spec | before (s) | after (s) | gain |
|------|-----------:|----------:|-----:|
| TwoPhase     | 5.00 | 3.77 | 24.6% |
| Philosophers | 0.90 | 0.76 | 16.2% |
| Counter2D    | 0.33 | 0.23 | 31.0% |
| Hanoi        | 0.22 | 0.18 | 16.0% |
| VoteProof    | 11.47 | 9.88 | 13.8% |

What changed (all output-preserving; the test suite and the Java differential
are unchanged):

* **FP64 slicing** (`fp64.rs`): FP64 is linear over GF(2) like a reflected CRC,
  so `extend_int`/`extend_long`/`extend_str` absorb 4/8 bytes per step with
  eight precomputed tables instead of one dependent table lookup per byte.
  Bit-identical (unit-tested against the byte-wise definition).
  TwoPhase ~10%.
* **Fingerprint cache for shared sub-values** (`value.rs`): since
  `F(fp, v) = shift_n(fp) ^ F(0, v)`, the contribution `(F(0, v), n)` of an
  explicit set/tuple/record/function with ≥ 4 elements is cached per `Arc`
  (direct-mapped, 4096 entries, holding a reference so addresses can't be
  reused); successors that share unchanged variables with their parent skip
  re-hashing them. `shift_n` uses per-`n` tables. TwoPhase ~6%.
* **Smaller evaluator frame** (`eval.rs`): `eval_inner` was one huge `match`
  with a 1.7 KB stack frame paid on every (recursive) call. Hot node kinds now
  live in a small dispatcher (480 B frame); the rest and all error formatting
  are in `#[inline(never)]` `eval_cold`/`eval_call`. 2–9%.
* **Allocation-free integer builtins**: `+ - * < <= > >= .. %` on two ints no
  longer build an argument `Vec` (falls back to the general path, with the
  already evaluated arguments, for anything else). Counter2D ~25%.
* **`\E x \in S` in the enumerator** iterates the set's elements directly
  instead of first collecting a `Vec<Env>` of bindings.
* **Function lookup** (`find_in_sorted`): same-kind keys compare directly
  (model values by `Arc`/interned-name pointer), `equals` only for mixed kinds.
* **`features()`** (an `RwLock` + `Arc` clone) is no longer called per
  successor: per-thread cache plus atomic flags for the fingerprint and
  `_POSSIBLE` fast paths.

Tried and reverted: the same hot/cold split for the state enumerator
(`Gen::gen_inner`, frame 816 B → 208 B) measured neutral.

**Inline lazy arguments** (follow-up): a lazy operator argument (TLC's
`LazyValue`) used to cost two allocations, an `Arc<Thunk>` plus the env node
holding it. The thunk now lives inline in the node (`Slot::Thunk(Thunk)`); an
argument passed straight through to another operator becomes
`Slot::Fwd(node)`, which shares the original's cache exactly as a shared
`LazyValue` does. Result: −4% on a call-heavy spec whose arguments are
expressions (`ArgExpr`: `G(x + i, y + i)` etc., 40M states, 28.4 s → 27.3 s),
neutral on the benchmark specs and VoteProof, whose arguments are almost all
already-bound locals (no thunk was ever allocated for those).

**Multi-slot environment nodes** (follow-up): a call's arguments are now
bound as *one* environment node (`EnvNodeOf<[Slot; K]>`, coerced to the
unsized `EnvNodeOf<[Slot]>`, so it is a single exact-size allocation),
built directly on top of the operator's definition environment
(`bind_args_onto`) instead of being bound and then re-pushed node by node. Env
access goes through a small API (`slot`, `resolved`, `share`, `try_slot`,
`iter_slots`, `drop_n`). Forwarded arguments are `Slot::Fwd(node, index)`.

| Workload (vs previous build) | before | after | change |
|---|---:|---:|---:|
| ArgExpr (expression arguments, 40M states) | 26.1 s | 16.7 s | −36% |
| Philosophers | 0.79 s | 0.75 s | −5% |
| TwoPhase / Counter2D | | | ±0% |
| Hanoi | 0.187 s | 0.193 s | +3.6% |
| VoteProof | 10.0 s | 10.5 s | +4.8% |

The cost: `Env` became a 16-byte fat pointer and slots grew to 64 bytes, so
the many single-binding nodes of quantifier-heavy specs (VoteProof, whose
operator arguments are almost all plain values) got a little more expensive.

### Lazy sets kept in states (2026-11-18)

States keep lazily represented sets (`SUBSET S`, `[S -> T]`, `S \X T`, ...)
as TLC does instead of enumerating them when a variable is assigned (see
"Parity rules" in PORTING.md). Interleaved runs against the previous build
(medians of 8 alternating runs, `-workers 1` and `-workers 4`, identical
final summary lines; a loaded machine, so ±5% is noise):

| Spec | 1 worker before | after | 4 workers before | after |
|------|---------:|------:|---------:|------:|
| Counter2D    | 0.24 s | 0.25 s | 0.18 s | 0.15 s |
| Hanoi        | 0.19 s | 0.19 s | 0.08 s | 0.07 s |
| Philosophers | 0.77 s | 0.77 s | 0.27 s | 0.27 s |
| TwoPhase     | 3.90 s | 3.87 s | 1.33 s | 1.32 s |
| LazySubset (new) | 2.45 s | 1.61 s | 1.28 s | 0.71 s |

`benchmarks/specs/LazySubset.tla` (N = 10, M = 100: 10,201 states, half of
the steps create a fresh `SUBSET (1..10)`/`SUBSET (1..11)`, the other half
keep it, and the 200-state error trace prints it in every state): −34% with
one worker, −45% with four (the four-worker summary depends on which worker
finds the violation first); the output shrinks from 3.2 MB (every subset
of every state) to 23 KB (`SUBSET (1..10)`), as Java prints it. On
`test-model/Bug279` (`SUBSET (1..20)` in a state, `BugzillaBug279Test`):
3.5 s / 1.4 GB → 0.12 s / 0.36 GB (Java: 1.3 s).

What changed for speed: a lazy set's fingerprint contribution is cached
per allocation in the fingerprint cache (held by a weak reference, so the
cache does not keep sets and their enumerations alive), so an UNCHANGED lazy
set is not re-enumerated; FP64's `shift(fp, n)` for long values uses
square-and-multiply of the byte shift instead of stepping `n` bytes (caching
the fingerprint of a 2^20-element set used to take seconds); the
enumeration cache of lazy sets is sharded (32 mutexes) and sweeps freed
entries in proportion to the elements cached (it used to rescan on every
insertion past 64 entries).

### Where the time goes now

* Environment nodes are now 96 bytes (64-byte slots, 16-byte fat `Env`
  pointers); every quantifier binding still allocates one. Shrinking `Env`
  back to a thin 8-byte pointer would need a hand-rolled tagged pointer
  (`unsafe` Clone/Drop) — likely worth a few percent on binding-heavy specs.
* Function application on small domains, value drops of duplicate
  successors, and the remaining fingerprinting of new values.
* Only single-worker runs are compared; the Rust port does not yet implement
  `-workers N > 1`, which would be the largest remaining win on multi-core
  machines.

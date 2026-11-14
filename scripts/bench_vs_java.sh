#!/usr/bin/env bash
# End-to-end benchmark: Rust TLC vs Java TLC (tla2tools.jar).
#
# Usage: scripts/bench_vs_java.sh [runs] [spec ...]
#   env JAVA            java executable            (default: java on PATH)
#   env TLA2TOOLS_JAR   path to tla2tools.jar      (default: ../tla-rs-ref/jar/tla2tools.jar)
#   env WORKERS         TLC worker threads         (default: 1)
#   env JAVA_OPTS       extra JVM options          (default: -XX:+UseParallelGC)
#
# For each spec in benchmarks/specs it runs both tools `runs` times, reports
# the median wall-clock time, and checks that both report identical
# "states generated / distinct states" statistics (exits 1 on mismatch).
set -euo pipefail
cd "$(dirname "$0")/.."
RUNS=${1:-3}; shift || true
SPECS=("$@")
if [ ${#SPECS[@]} -eq 0 ]; then
  SPECS=($(ls benchmarks/specs/*.tla | xargs -n1 basename | sed 's/\.tla$//'))
fi
JAVA=${JAVA:-java}
JAR=${TLA2TOOLS_JAR:-../tla-rs-ref/jar/tla2tools.jar}
WORKERS=${WORKERS:-1}
JAVA_OPTS=${JAVA_OPTS:--XX:+UseParallelGC}

cargo build --release -q -p tlc
RUST_TLC=$PWD/target/release/tlc
have_java=1
if ! "$JAVA" -version >/dev/null 2>&1 || [ ! -f "$JAR" ]; then
  echo "warning: Java TLC not available (JAVA=$JAVA, TLA2TOOLS_JAR=$JAR); running Rust only" >&2
  have_java=0
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# run <outfile> <cmd...>: prints elapsed seconds
run() {
  local out=$1; shift
  local t0 t1
  t0=$(python3 -c 'import time; print(time.time())')
  "$@" >"$out" 2>&1 || true
  t1=$(python3 -c 'import time; print(time.time())')
  python3 -c "print(f'{$t1 - $t0:.3f}')"
}

median() { python3 -c 'import sys,statistics; print(f"{statistics.median([float(x) for x in sys.argv[1:]]):.3f}")' "$@"; }
stats() { grep -E 'states generated, .* distinct states found' "$1" | tail -1 | sed -E 's/^Progress\([0-9]+\) at [^:]*: //' || true; }

printf '%-14s %12s %12s %9s  %s\n' spec rust_s java_s speedup states
status=0
for s in "${SPECS[@]}"; do
  spec=benchmarks/specs/$s.tla
  rt=(); jt=()
  for i in $(seq "$RUNS"); do
    rt+=($(run "$tmp/rust.out" "$RUST_TLC" -deadlock -workers "$WORKERS" -fp 0 "$spec"))
    if [ $have_java = 1 ]; then
      jt+=($(run "$tmp/java.out" "$JAVA" $JAVA_OPTS -cp "$JAR" tlc2.TLC -deadlock -workers "$WORKERS" -fp 0 \
             -metadir "$tmp/states" -noGenerateSpecTE "$spec"))
    fi
  done
  r=$(median "${rt[@]}")
  rs=$(stats "$tmp/rust.out")
  if [ $have_java = 1 ]; then
    j=$(median "${jt[@]}")
    js=$(stats "$tmp/java.out")
    sp=$(python3 -c "print(f'{$j/$r:.2f}x')")
    printf '%-14s %12s %12s %9s  %s\n' "$s" "$r" "$j" "$sp" "$rs"
    if [ "$rs" != "$js" ]; then
      echo "  MISMATCH: java reports: $js" >&2
      status=1
    fi
  else
    printf '%-14s %12s %12s %9s  %s\n' "$s" "$r" "-" "-" "$rs"
  fi
done
exit $status

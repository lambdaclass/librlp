#!/usr/bin/env bash
# Compare benchmark results between two git refs (or current working tree).
#
# Usage:
#   ./scripts/bench-cmp.sh <baseline-ref> [candidate-ref]
#
# If candidate-ref is omitted, benchmarks the current working tree.
# Requires: cargo-criterion or criterion (bench results in target/criterion/).
#
# Examples:
#   ./scripts/bench-cmp.sh main           # compare main vs working tree
#   ./scripts/bench-cmp.sh v0.1.0 v0.2.0  # compare two tags

set -euo pipefail

BASELINE="${1:?Usage: bench-cmp.sh <baseline-ref> [candidate-ref]}"
CANDIDATE="${2:-}"

BENCH_DIR="target/criterion"
BASELINE_DIR="/tmp/librlp-bench-baseline"
CANDIDATE_DIR="/tmp/librlp-bench-candidate"

cleanup() {
    rm -rf "$BASELINE_DIR" "$CANDIDATE_DIR"
}
trap cleanup EXIT

echo "=== Benchmarking baseline: $BASELINE ==="
git stash --include-untracked -q 2>/dev/null || true
git checkout "$BASELINE" -q
cargo bench --bench comparison -- --noplot 2>/dev/null
cp -r "$BENCH_DIR" "$BASELINE_DIR"

if [ -n "$CANDIDATE" ]; then
    echo "=== Benchmarking candidate: $CANDIDATE ==="
    git checkout "$CANDIDATE" -q
else
    echo "=== Benchmarking candidate: working tree ==="
    git checkout - -q
    git stash pop -q 2>/dev/null || true
fi
cargo bench --bench comparison -- --noplot 2>/dev/null
cp -r "$BENCH_DIR" "$CANDIDATE_DIR"

echo ""
echo "=== Results ==="
echo ""
printf "%-40s %15s %15s %10s\n" "Benchmark" "Baseline" "Candidate" "Change"
printf "%-40s %15s %15s %10s\n" "--------" "--------" "---------" "------"

for est_file in "$CANDIDATE_DIR"/comparison/*/new/estimates.json; do
    bench_name=$(basename "$(dirname "$(dirname "$est_file")")")
    baseline_file="$BASELINE_DIR/comparison/$bench_name/new/estimates.json"

    if [ ! -f "$baseline_file" ]; then
        continue
    fi

    # Extract median point estimate (nanoseconds)
    baseline_ns=$(python3 -c "
import json
with open('$baseline_file') as f:
    d = json.load(f)
print(d['median']['point_estimate'])
" 2>/dev/null || echo "0")

    candidate_ns=$(python3 -c "
import json
with open('$est_file') as f:
    d = json.load(f)
print(d['median']['point_estimate'])
" 2>/dev/null || echo "0")

    if [ "$baseline_ns" != "0" ] && [ "$candidate_ns" != "0" ]; then
        change=$(python3 -c "
b, c = $baseline_ns, $candidate_ns
pct = ((c - b) / b) * 100
sign = '+' if pct > 0 else ''
print(f'{sign}{pct:.1f}%')
")
        baseline_fmt=$(python3 -c "print(f'{$baseline_ns:.1f} ns')")
        candidate_fmt=$(python3 -c "print(f'{$candidate_ns:.1f} ns')")
        printf "%-40s %15s %15s %10s\n" "$bench_name" "$baseline_fmt" "$candidate_fmt" "$change"
    fi
done

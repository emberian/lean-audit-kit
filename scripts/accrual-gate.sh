#!/usr/bin/env bash
# Report only the twin clusters (Lean) and Rust findings that are NEW since a baseline:
# a gate on accrual, not a campaign on the stock.
#   scripts/accrual-gate.sh [--init] WORKSHOP OUTDIR
# --init (or no baseline yet) records the current state as the baseline and exits 0.
# Otherwise writes OUTDIR/new-twins.md and OUTDIR/new-rust.md and exits 4 when either is non-empty.
# Needs the workshop's Lean artifacts built (run it after the Lean steps of a verdict).
set -euo pipefail
init=0
[ "${1:-}" = --init ] && { init=1; shift; }
W=$1; out=$2
kit=$(cd "$(dirname "$0")/.." && pwd)
audit="$kit/.lake/build/bin/lean-audit"
rust="$kit/rust/target/release/rust-audit"
[ -x "$rust" ] || (cd "$kit/rust" && cargo build --release -q)
mkdir -p "$out"
"$kit/scripts/workshop-twins.sh" "$W" "$out/run" > "$out/run.log" 2>&1
dbs=("$out"/run/db/{dsig,panzk,solana-lift,dreggference,rvlift}.json)
lean=(); for d in "${dbs[@]}"; do lean+=(--lean "$d"); done
crates=(); for c in dsig-v2/crates panzk/crates dreggference/crates solana-lift; do [ -d "$W/$c" ] && crates+=("$W/$c"); done
if [ $init = 1 ] || [ ! -f "$out/baseline-twins.json" ]; then
  cp "$out/run/twins.json" "$out/baseline-twins.json"
  "$rust" "${lean[@]}" --json "$out/baseline-rust.json" "${crates[@]}" | tail -1
  echo "baseline recorded in $out"
  exit 0
fi
"$audit" twins "$out/new-twins.md" --baseline "$out/baseline-twins.json" "${dbs[@]}" | head -1
"$rust" "${lean[@]}" --baseline "$out/baseline-rust.json" --md "$out/new-rust.md" --json "$out/new-rust.json" "${crates[@]}" | sed -n 2p
lean_new=$(grep -c '^- \*\*\(new\|grown\)' "$out/new-twins.md" || true)
rust_new=$(grep -o '"class"' "$out/new-rust.json" | wc -l | tr -d ' ')
echo "accrual: $lean_new Lean twin clusters, $rust_new Rust findings new since the baseline ($out/new-twins.md, $out/new-rust.md)"
[ "$lean_new" = 0 ] && [ "$rust_new" = 0 ] || exit 4

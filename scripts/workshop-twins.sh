#!/usr/bin/env bash
# Fingerprint every Lean project of the dregg winter workshop and report twins.
#   scripts/workshop-twins.sh [WORKSHOP] [OUTDIR]
# WRAP prefixes each audit run (on the Mac a memory guard, e.g. WRAP="memcap 40").
# The workshop's artifacts must be built; nothing here runs lake in the workshop.
set -euo pipefail
kit=$(cd "$(dirname "$0")/.." && pwd)
W=${1:-$HOME/dev/dregg-winter-workshop}
out=${2:-$HOME/.dww-xbus/auditkit}
audit="$kit/.lake/build/bin/lean-audit"
wrap=${WRAP:-}
# The kit's own toolchain (its lean-toolchain), whatever elan's default is.
export LEAN_SYSROOT=${LEAN_SYSROOT:-$(cd "$kit" && lean --print-prefix)}
mkdir -p "$out/db"
lib() { echo "$W/$1/.lake/build/lib/lean"; }
dsig=$(lib dsig-v2/lean); panzk=$(lib panzk/lean); sl=$(lib solana-lift/lean)
df=$(lib dreggference/lean); rv=$(lib rvlift/lean)
slp=$W/solana-lift/lean/.lake/packages; dfp=$W/dreggference/lean/.lake/packages
pzp=$W/panzk/lean/.lake/packages
db() { # name LEAN_PATH dirs...
  local name=$1 lp=$2; shift 2
  local from=(); for d in "$@"; do [ -d "$d" ] && from+=(--modules-from "$d"); done
  echo "== $name"
  LEAN_PATH=$lp $wrap "$audit" twins-db "$out/db/$name.json" "${from[@]}" 2> "$out/db/$name.log"
  grep -c '^skipped\|^dropped' "$out/db/$name.log" | sed 's/^/   modules skipped or dropped: /'
}
db dsig "$dsig" "$dsig"
db panzk "$dsig:$pzp/pqtlsn/lean/.lake/build/lib/lean:$panzk" "$panzk"
db solana-lift "$slp/pqtlsn/lean/.lake/build/lib/lean:$panzk:$dsig:$slp/trjitt/.lake/build/lib/lean:$slp/svm/.lake/build/lib/lean:$sl" \
  "$sl" "$slp/trjitt/.lake/build/lib/lean" "$slp/svm/.lake/build/lib/lean"
db dreggference "$dfp/pqtlsn/lean/.lake/build/lib/lean:$dsig:$panzk:$dfp/jaune/.lake/build/lib/lean:$dfp/trjitt/.lake/build/lib/lean:$df" \
  "$df" "$dfp/jaune/.lake/build/lib/lean"
db rvlift "$dsig:$rv" "$rv"
"$audit" twins "$out/twins.md" --json "$out/twins.json" ${EXPECT:+--expect "$EXPECT"} \
  "$out"/db/{dsig,panzk,solana-lift,dreggference,rvlift}.json

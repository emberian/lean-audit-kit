#!/bin/bash
# Run from the scratch package root. Never invoke Lake inside the testbed.
set -euo pipefail
svm=${1:-${SVM_ROOT:?Pass the project directory or set SVM_ROOT}}
read -r -a modules < showcase/modules
lake build
lake test
LEAN_PATH="$svm/.lake/build/lib/lean" lake exe lean-audit --json showcase/warm.json \
  LeanSVM.SBPF.Peephole LeanSVM.Compiler.RegAlloc > showcase/warm.txt
python3 showcase/prepare.py "$svm" "${modules[@]}"
LEAN_PATH="$PWD/.lake/fresh" lake exe lean-audit --json showcase/live.json \
  "${modules[@]}" > showcase/live.txt
LEAN_PATH="$PWD/.lake/fresh" lake env lean showcase/V3Evidence.lean > showcase/v3.txt
python3 - <<'PY'
from collections import Counter
from pathlib import Path
import json

for name in ["warm", "live"]:
    r = json.loads(Path(f"showcase/{name}.json").read_text())
    fs = r["findings"]
    assert not r["errors"], r["errors"]
    assert r["proofs"] and r["definitions"] and r["irBodies"]
    assert [f["severity"] for f in fs] == sorted(f["severity"] for f in fs)
    print(name, Counter(f["rule"] for f in fs))
    for op in ["List.any", "List.find?", "List.contains"]:
        assert any(f["rule"] == "algo.linearInLoop" and f["decl"].endswith(".peepholePass")
                   and op in f["detail"] for f in fs), op
    if name == "live":
        assert any("hasSlotStart → List.any" in f["detail"] for f in fs)
        run = [f for f in fs if f["decl"] == "LeanSVM.SBPF.V3Machine.v3MachineRun"]
        assert any(f["rule"] == "ir.nonTail" for f in run)
        assert any(f["rule"] == "algo.duplicate" and f["severity"] == "P2" for f in run)
PY

"""Run from anywhere with Python 3.10+. All outputs stay under the kit."""
from collections import Counter
import argparse
import csv
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

KIT = Path(__file__).resolve().parents[1]
WORK = KIT / ".lake" / "bench"
RC = KIT / ".lake" / "rc2"
FRESH = KIT / ".lake" / "fresh"
TMP = KIT / ".lake" / "tmp"
OUT = KIT / "benchmarks" / "results"
for path in (WORK, RC, TMP, OUT):
    path.mkdir(exist_ok=True, parents=True)


def run(args, *, base=KIT, paths=(), status=0, capture=False):
    env = dict(os.environ, TMPDIR=str(TMP), LEAN_PATH=os.pathsep.join(map(str, paths)))
    env.pop("LEAN_SYSROOT", None)
    p = subprocess.run(args, cwd=base, env=env, text=True,
                       stdout=subprocess.PIPE if capture else None)
    if p.returncode != status:
        raise RuntimeError(f"{args} returned {p.returncode}, expected {status}\n{(p.stdout or '')[-1500:]}")
    return p.stdout


def build(base):
    if base == RC:
        for name in ("LeanAudit.lean", "Main.lean", "lakefile.toml"):
            shutil.copyfile(KIT / name, RC / name)
        shutil.copytree(KIT / "LeanAudit", RC / "LeanAudit", dirs_exist_ok=True)
        (RC / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc2\n")
    run(["lake", "build"], base=base)
    run(["lake", "test"], base=base)


def compile_module(src, name, paths, base=KIT):
    stem = Path(*name.split("."))
    obj = (WORK / stem).with_suffix(".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    run(["lean", "-j2", "-R", src, "-o", obj, (src / stem).with_suffix(".lean")],
        base=base, paths=paths, capture=True)


def audit(args, paths=(), base=KIT, status=0):
    return json.loads(run([base / ".lake/build/bin/lean-audit", "--json", "-", *args],
                          base=base, paths=paths, status=status, capture=True))


def ratchet_fixtures():
    # Keep both builds under the kit. The theorem text stays fixed while
    # the body of a predicate changes through an intermediate definition.
    base, current = WORK / "old", WORK / "new"
    for path, extra, goal, proof in ((base, "", "P", "pair.1"),
                                     (current, " ∧ x < 8", "P ∧ Q", "pair")):
        path.mkdir(exist_ok=True)
        (path / "Contract.lean").write_text(f"""namespace Example
def Inner (x : Nat) := x > 0{extra}
def Spec (x : Nat) := Inner x
theorem fixed (x : Nat) (_ : Spec x) : True := trivial
theorem post (x : Nat) (_ : x = 1) : Spec x := by subst x; unfold Spec Inner; decide
axiom P : Prop
axiom Q : Prop
axiom pair : P ∧ Q
theorem direction : {goal} := {proof}
end Example
""")
        run(["lean", "-j2", "-R", path, "-o", path / "Contract.olean", path / "Contract.lean"])
    exe = KIT / ".lake/build/bin/lean-audit"
    snap = WORK / "base.json"
    run([exe, "snapshot", snap, "Contract"], paths=[base])
    def compare(*args, status=0):
        return json.loads(run([exe, "ratchet", *args, "--json", "-", "--fail-on", "P0", "Contract"],
                              paths=[current], status=status, capture=True))["findings"]
    drift = compare(snap, status=3)
    assert {f["rule"] for f in drift} == {"ratchet.premise_def_changed", "ratchet.post_def_changed",
                                          "ratchet.type_changed"}
    only = ["--ns", "Example.direction", "--implication"]
    for args in ([snap], [base, current]):
        hit, = compare(*args, *only)
        assert (hit["severity"], hit["rule"]) == ("INFO", "ratchet.strengthened")
    weak, = compare(current, base, *only, status=3)
    assert weak["rule"] == "ratchet.weakened"
    old = json.loads(snap.read_text())
    for entry in old["entries"]:
        for key in ("negConeHashes", "posConeHashes", "negSpecHash", "posSpecHash", "typeExpr"):
            entry.pop(key)
    legacy = WORK / "legacy.json"
    legacy.write_text(json.dumps(old))
    assert [f["rule"] for f in compare(legacy, status=3)] == ["ratchet.type_changed"]


def fixtures():
    for name in ("FixtureBase", "Fixture"):
        compile_module(KIT / "benchmarks", name, [WORK])
    a = audit(["--kernel", "--compiled", "--fail-on", "P0", "Fixture", "FixtureBase"],
              [WORK], status=3)
    missed, trust = a["findings"]
    assert trust["rule"] == "trust.custom"
    assert (missed["severity"], missed["rule"], missed["decl"]) == (
        "P0", "compiled.csimp_missed_caller", "FixtureBase.before")
    for flags in ([], ["--only", "compiled"]):
        report = audit([*flags, "--fail-on", "P0", "FixtureBase"], [WORK], status=3)
        assert report["findings"] == [missed]
    assert len(a["kernel"]) == len(a["proofs"]) == 2
    assert sum(c["terms"] for c in a["kernelClusters"]) == 2
    assert any(c["decl"] == "Fixture.lookup" and c["degree"] == 2 and
               c["path"][1] == "FixtureBase.contains" for c in a["costs"])
    c = a["compiled"]
    w, = c["rewrites"]
    assert "FixtureBase.before" in w["originalCallers"]
    assert w["corroborated"] == ["Fixture.after"]
    assert [p["caller"] for p in c["retained"]] == ["Fixture.keep"]
    assert not audit(["--only", "compiled", "Fixture"], [WORK])["compiled"]["rescans"]
    f = audit(["--only", "compiled", "--follow", "FixtureBase", "Fixture"], [WORK])
    path, = f["compiled"]["rescans"]
    assert [p["owner"] for p in path["path"]] == ["Fixture", "FixtureBase", "FixtureBase"]
    assert f["compiled"]["selected"] < f["compiled"]["bodies"]
    assert f["compiled"]["retained"][0]["calls"] == ["FixtureBase.push", "Array.push"]
    clean = audit(["--ns", "Fixture.consume", "--compiled", "--fail-on", "P0", "Fixture"], [WORK])
    assert not clean["errors"] and not clean["compiled"]["retained"]
    assert not clean["costs"] and not clean["findings"]
    g = audit(["--graph", KIT, "LeanAudit", "--artifacts", KIT / ".lake/build/lib/lean"])
    assert not g["artifacts"]["drift"] and not g["artifacts"]["absent"]
    ratchet_fixtures()
    print("Compiled fixtures, graph and CI gate passed", flush=True)


def check_baseline(old, current, label):
    for key in ("definitions", "irBodies", "proofs", "errors", "leanVersion", "limits", "scope"):
        assert current[key] == old[key], (label, key)

    def sites(report):
        for finding in report["findings"]:
            rule, detail = finding["rule"], finding["detail"]
            if rule == "ir.liveCapture":
                rule = "ir.pap"
                detail = detail.split(", live references")[0] + ")"
            # The new CFG numbers loops independently of join-point names.
            verb = {"ir.box": " boxes ", "ir.unbox": " unboxes ", "ir.pap": " creates "}.get(rule)
            if verb:
                detail = detail[detail.index(verb):]
            yield finding["decl"], finding["severity"], rule, detail

    expected, observed = Counter(sites(old)), Counter(sites(current))
    assert not expected - observed, (label, expected - observed)
    assert all(site[2] == "ir.sharing" for site in observed - expected), label


def check_costs(summary):
    assert any(c["decl"].endswith(".emitParallelLocMovesLoop") and c["inputs"] == [[1], [2], [2]]
               for c in summary["optimizer"]["costs"])
    assert any(c["decl"].endswith(".checkAllDecoded") and c["inputs"] == [[4], [3]]
               and c["path"][-1].startswith("List.any.") for c in summary["live"]["costs"])
    assert any(c["decl"].endswith(".verifyBuildBlocksLoop") and c["feedback"]
               for c in summary["trjitt"]["costs"])
    assert any(c["decl"].endswith(".runFuel") and c["path"][-1].endswith(".findExtRegionIdxGo")
               for c in summary["trjitt"]["costs"])


def snapshot(label, modules, paths, flags, base=KIT, repeats=1):
    elapsed = []
    totals = []
    for _ in range(repeats):
        start = time.monotonic()
        r = audit([*flags, *modules], paths, base)
        elapsed.append(round(time.monotonic() - start, 3))
        assert not r["errors"]
        if "--kernel" in flags:
            assert len(r["kernel"]) == len(r["proofs"]) > 0
            total = sum(x["rawHeartbeats"] for x in r["kernel"])
            assert total == sum(x["rawHeartbeats"] for x in r["kernelGroups"])
            assert total == sum(x["rawHeartbeats"] for x in r["kernelClusters"])
            totals.append(total)
        if label in ("live", "warm"):
            old = json.loads((KIT / "showcase" / (label + ".json")).read_text())
            check_baseline(old, r, label)
    (WORK / (label + ".json")).write_text(json.dumps(r))
    record = {k: r[k] for k in ("leanVersion", "definitions", "irBodies", "compiled", "errors")}
    record.update(modules=modules, flags=flags, theorems=len(r["proofs"]),
                  seconds=elapsed, rawHeartbeats=totals, findings=len(r["findings"]))
    terms = {p["decl"]: p["metrics"] for p in r["proofs"]}
    record["topTerms"] = [dict(s, metrics=terms[s["decl"]]) for s in r["kernel"][:10]]
    record["topGroups"] = r["kernelGroups"][:10]
    record["topClusters"] = r["kernelClusters"][:10]
    record["costs"] = r["costs"]
    print(label, elapsed, totals, flush=True)
    return record


def graph(src, family, artifacts=False):
    args = ["--graph", src, family]
    if artifacts:
        args += ["--artifacts", src / ".lake/build/lib/lean"]
    # Mixed-version artifacts deliberately exercise the diagnostic exit.
    g = audit(args, status=1 if family == "Trjitt" and artifacts else 0)
    (WORK / ("graph-" + family + ".json")).write_text(json.dumps(g))
    s = g["source"]
    assert not s["missing"]
    s["reachable"] = len(s["nodes"])
    s["zeroSlack"] = sum(n["slack"] == 0 for n in s["nodes"])
    s["mostDependents"] = [{k: n[k] for k in ("name", "dependents", "slack")}
                           for n in s.pop("nodes")[:5]]
    if a := g["artifacts"]:
        a["absentCount"] = len(a.pop("absent"))
        assert all("incompatible" in msg for _, msg in a["unreadable"])
        a["incompatible"] = [n for n, _ in a.pop("unreadable")]
    return g


def proof_experiment(family):
    paths = [WORK, FRESH]
    module = family + ".Verify.AbstractExitGame"
    (WORK / "ExitGameCase.lean").write_text(
        f"import {module}\nnamespace ExitGameCase\nexport {module} (Game Contract Play bound)\nend ExitGameCase\n")
    compile_module(WORK, "ExitGameCase", paths)
    compile_module(KIT / "benchmarks", "BoundDirect", paths)
    names = (module + ".bound", "Experiment.boundDirect")
    samples = []
    for _ in range(3):
        r = audit(["--kernel", "--only", "proofs", module, "BoundDirect"], paths)
        assert not r["errors"]
        groups = {g["decl"]: g for g in r["kernelGroups"]}
        proofs = {p["decl"]: p for p in r["proofs"]}
        samples.append([{**groups[n], "axioms": proofs[n]["axioms"],
                         "ownMetrics": proofs[n]["metrics"]} for n in names])
        assert groups[names[1]]["rawHeartbeats"] < groups[names[0]]["rawHeartbeats"]
        assert not proofs[names[1]]["axioms"]
    (OUT / "proof-comparison.json").write_text(json.dumps(samples, indent=2).replace(family, "ExitGame") + "\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--dev", type=Path, default=Path.home() / "dev")
    parser.add_argument("--vm-root", type=Path)
    parser.add_argument("--exit-root", type=Path)
    parser.add_argument("--fixtures", action="store_true")
    args = parser.parse_args()
    build(KIT)
    fixtures()
    if args.fixtures:
        return
    def unique(root, pattern, hint):
        matches = list(root.glob(pattern))
        if len(matches) != 1:
            parser.error(f"Expected one {pattern} under {root}. {hint}")
        return matches[0]

    dev = args.dev.resolve()
    tr = dev / "trjitt"
    svm = args.vm_root or unique(dev, "*/LeanSVM/SBPF/Peephole.lean", "Pass --vm-root").parents[2]
    pc = args.exit_root or unique(dev, "*/*/Verify/AbstractExitGame.lean", "Pass --exit-root").parents[2]
    family = unique(pc, "*/Verify/AbstractExitGame.lean", "Check --exit-root").parents[1].name
    warm = svm / ".lake/build/lib/lean"
    summary = {"graphs": [graph(svm, "LeanSVM", True), graph(pc, family),
                          graph(tr, "Trjitt", True)]}
    summary["warm"] = snapshot("warm", ["LeanSVM.SBPF.Peephole", "LeanSVM.Compiler.RegAlloc"],
                               [warm], ["--compiled"])
    comp = ["LeanSVM.Compiler." + m for m in
            ("LowerTrace", "LowerCertificate", "ProgramEndToEnd", "Lower", "CodeGen", "Optimize")]
    summary["optimizer"] = snapshot("optimizer", comp, [warm],
                                    ["--only", "compiled", "--follow", "LeanSVM"], repeats=3)
    assert any(p["path"][0]["slot"]["fn"].endswith(".expandReachableLabels")
               for p in summary["optimizer"]["compiled"]["rescans"])
    csv_data = run(["lean", "-j2", "--run", "benchmarks/Reachability.lean"],
                   paths=[warm], capture=True)
    assert len(list(csv.DictReader(io.StringIO(csv_data)))) == 48
    (OUT / "reachability.csv").write_text(csv_data)
    modules = (KIT / "showcase/modules").read_text().split()
    run([sys.executable, "showcase/prepare.py", svm, *modules])
    summary["live"] = snapshot("live", modules, [FRESH],
                               ["--kernel", "--follow", "LeanSVM"], repeats=3)
    assert any(p["path"][0]["slot"]["fn"].endswith(".checkAllDecoded")
               for p in summary["live"]["compiled"]["rescans"])
    ms = [family + ".Verify." + m for m in ("PureTradeCore", "AbstractExitGame",
          "AbstractSealevelLts", "TypedUnwindStutter", "AbstractJustMustExit", "AbstractEconPotential")]
    for m in ms:
        compile_module(pc, m, [WORK, FRESH])
    summary["exitGame"] = snapshot("exitGame", ms, [WORK, FRESH],
                                     ["--kernel", "--compiled"], repeats=3)
    proof_experiment(family)
    build(RC)
    overlay = WORK / "Trjitt"
    overlay.mkdir(exist_ok=True)
    for m in ("AxiomGate", "ElfReloc", "Sbpf", "SbpfSem", "SvmSyscalls"):
        shutil.copyfile(tr / ".lake/build/lib/lean/Trjitt" / (m + ".olean"), overlay / (m + ".olean"))
    for m in ("Trjitt.FastBitVec", "Trjitt.FastByteSlab"):
        compile_module(tr, m, [WORK], base=RC)
    summary["trjitt"] = snapshot("trjitt", ["Trjitt.FastBitVec", "Trjitt.FastByteSlab",
        "Trjitt.SbpfSem", "Trjitt.Sbpf"], [WORK], ["--kernel", "--follow", "Trjitt"], RC, 3)
    check_costs(summary)
    (OUT / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False).replace(family, "ExitGame") + "\n")
    print("All live checks passed.")


if __name__ == "__main__":
    main()

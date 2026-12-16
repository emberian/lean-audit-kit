"""Compile a consistent scratch-only module closure with Lean's dependency resolver."""
from pathlib import Path
import os
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
out = Path(".lake/fresh").resolve()
(out / "LeanSVM").mkdir(parents=True, exist_ok=True)
os.environ["LEAN_PATH"] = str(out)
checked = set()


def build(obj):
    if obj in checked or not obj.is_relative_to(out):
        return
    checked.add(obj)
    src = (root / obj.relative_to(out)).with_suffix(".lean")
    deps = [Path(p) for p in subprocess.check_output(
        ["lean", "--deps", src], text=True).splitlines()]
    for dep in deps:
        build(dep)
    if obj.is_symlink() or not obj.resolve().is_relative_to(out):
        raise ValueError(f"Expected a local output file: {obj}")
    if obj.exists() and all(obj.stat().st_mtime_ns >= p.stat().st_mtime_ns
                            for p in [src, *deps]):
        return
    print("Building", obj.relative_to(out), flush=True)
    obj.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lean", "-j2", "-R", root, "-o", obj, src], check=True)


for name in sys.argv[2:]:
    build(out / (name.replace(".", "/") + ".olean"))

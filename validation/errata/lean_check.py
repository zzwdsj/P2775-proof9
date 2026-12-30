"""Offline rebuild of the matching and online-row lemmas, with fresh local oleans."""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
root = Path(__file__).resolve().parents[2]
src = root / "verified-591"
modules = (src / "MODULES.txt").read_text().split()
lean = os.environ.get("LEAN", "lean")
targets = ["LineMatch", "RowHistory"]
names = ["line_lower", "line_reserve", "Represents.trans", "Keeps.trans",
         "RowOK.add", "RowOK.stream", "compress_spec"]
deps = {}


def visit(m):
    if m in deps:
        return
    code = (src / (m + ".lean")).read_text(encoding="utf-8")
    deps[m] = set(re.findall(r"^import\s+(\w+)", code, re.M)).intersection(modules)
    for x in deps[m]:
        visit(x)


for target in targets:
    visit(target)
(root / "build").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root / "build") as work:
    env = dict(os.environ, LEAN_PATH=work, TMP=work, TEMP=work, TMPDIR=work)

    def run(*args):
        r = subprocess.run([lean, *args], cwd=work, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf-8")
        if r.returncode:
            raise RuntimeError(f"{args}\n{r.stdout}")
        return r.stdout

    version = run("--version").strip()
    print(version)
    if "4.19.0" not in version:
        raise RuntimeError("Lean 4.19.0 required")
    print("Fresh dependency closure", targets, len(deps))
    for m in deps:
        file = m + ".lean"
        (Path(work) / file).write_bytes((src / file).read_bytes())
    done = set()
    with ThreadPoolExecutor(4) as pool:
        while len(done) < len(deps):
            ready = [m for m in modules if m in deps and m not in done and deps[m] <= done]
            if not ready:
                raise RuntimeError("dependency cycle")
            for m, _ in zip(ready, pool.map(lambda x: run("-o", x+".olean", x+".lean"), ready)):
                done.add(m)
                print(f"PASS {len(done)}/{len(deps)} {m}")
    checks = "".join(f"import {m}\n" for m in targets) + "open P2775Temporal.Scan\n"
    checks += "".join(f"#print axioms P2775Temporal.Scan.{x}\n" for x in names)
    checks += "#eval middleMin 100 5 [(2,10)]\n#eval rowAdd 100 5 [(2,10)] (3,9)\n"
    checks += "#eval middleMin 100 5 (rowAdd 100 5 [(2,10)] (3,9))\n"
    (Path(work) / "Check.lean").write_text(checks, encoding="utf-8")
    out = run("Check.lean")
    print(out.strip())
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out)
    if len(reports) != len(names) or any(
            set(map(str.strip, report.split(","))) - {"propext", "Classical.choice", "Quot.sound"}
            for report in reports):
        raise RuntimeError("unexpected axiom reports")
    if out.strip().splitlines()[-3:] != ["10", "[(3, 9)]", "100"]:
        raise RuntimeError("unexpected row result")
    print("PASS targeted axiom and row checks")

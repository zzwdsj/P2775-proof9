"""From the repository root: python -I -B validation/errata/run.py"""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from statistics import median
from time import perf_counter

sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
root = Path(__file__).resolve().parents[2]
frozen = root / "verified-591/FriendInitialized.cpp"
safe = root / "debug-reviewed/P2775-debug-parser-safe.cpp"
cxx = os.environ.get("CXX", "g++")


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def build_cpp(src, name):
    exe = Path(work) / (name + (".exe" if os.name == "nt" else ""))
    subprocess.run([cxx, "-std=c++17", "-O2", src, "-o", exe], cwd=root, env=env, check=True)
    print("compiled", src.name, "-std=c++17 -O2")
    return exe


def execute(exe, data):
    r = subprocess.run([exe], input=data, cwd=work, env=env, check=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return r.stdout.decode().replace("\r\n", "\n").strip(), r.stderr.decode().strip()


def generate(depth, free, full, other, front):
    # True = free. The common stem includes the fork, but excludes s.
    g, h = [[]], [1]

    def chain(u, size, bit):
        for _ in range(size):
            v = len(g)
            g[u].append(v)
            g.append([u])
            h.append(bit)
            u = v
        return u

    fork = chain(0, depth, 1)
    chain(fork, free, 1)
    chain(fork, full, 0)
    chain(0, other, 1)
    w = chain(0, 1, 0)
    t = chain(w, front-1, 0)
    chain(w, 1, 1)
    require(len(g) == 999, "wrong size")
    lines = [f"{len(g)} 0 {t}"]
    lines.extend(" ".join(map(str, [x, len(row), *row])) for x, row in zip(h, g))
    return ("\n".join(lines)+"\n").encode()


def instrument():
    # Only the temporary copy is instrumented. Count before any early return.
    code = safe.read_text(encoding="utf-8")
    for old, new in [
        ("auto offer=[&]", "long long calls=0, subset=0;\n        auto offer=[&]"),
        ("if(a+l>=M ||", "++calls;\n            if(a+l>=M ||"),
        ("offer(a,l,c,need,price+A[a]+L[l]);",
         "{ if(probe && r==NONE && z==NONE) ++subset; offer(a,l,c,need,price+A[a]+L[l]); }"),
        ("    }\n    void station(int i)", '        cerr << calls << " " << subset << "\\n";\n'
         "    }\n    void station(int i)")]:
        require(code.count(old)==1, f"instrumentation anchor: {old}")
        code = code.replace(old, new)
    tmp = Path(work) / "count.cpp"
    tmp.write_text(code, encoding="utf-8")
    return build_cpp(tmp, "count")


(root / "build").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root / "build") as work:
    env = dict(os.environ, TMP=work, TEMP=work, TMPDIR=work)
    subprocess.run([sys.executable, "-I", "-B", "verify.py", "--hash"], cwd=root, env=env, check=True)
    for src in [frozen, safe, frozen.with_name("P2775-proof9-fast.cpp")]:
        digest = hashlib.sha256(src.read_bytes()).hexdigest()
        print(src.name, digest)
        if src != safe:
            require(digest in (frozen.parent / "READ-FIRST-FINAL-SCOPE.md").read_text(encoding="utf-8"),
                    "frozen hash")
    print(subprocess.check_output([cxx, "--version"], env=env).decode().splitlines()[0])
    check = build_cpp(Path(__file__).with_name("check.cpp"), "check")
    historical = (root / "validation/historical.in").read_bytes().splitlines(keepends=True)
    first = b"".join(historical[:14])
    out, err = execute(check, first)
    require(out and not err, "witness checker")
    print(out)
    a, b = build_cpp(frozen, "frozen"), build_cpp(safe, "safe")
    for label, data, expected in [
        ("single h[s]=0", b"1 0 0\n0 0\n", ("No solution!", "0")),
        ("single h[s]=1", b"1 0 0\n1 0\n", ("0", "0")),
        ("edge h[s]=0", b"2 0 1\n0 1 1\n1 1 0\n", ("No solution!", "1")),
        ("edge h[s]=1", b"2 0 1\n1 1 1\n1 1 0\n", ("1", "1")),
        ("historical #1", first, ("42", "42")),
        ("historical #2", b"".join(historical[14:]), ("17", "17"))]:
        results = [execute(exe, data) for exe in [a,b]]
        require(results == [(ans, "") for ans in expected], (label, results))
        print(label, "frozen=", results[0][0], "parser-safe=", results[1][0])
    counter = instrument()
    m = 332
    formula = m*(m-1)*(m+7)//3
    require(formula == 2*sum((m-j)*(j+2) for j in range(1,m+1)), "sum")
    for args in [(0,m,m,0,m+1), (114,238,262,34,349), (114,262,238,34,349)]:
        data = generate(*args)
        answer, counts = execute(counter, data)
        times = []
        for _ in range(5):
            start = perf_counter()
            result, err = execute(b, data)
            times.append(round((perf_counter()-start)*1000, 2))
            require(result and result==answer and not err, "counter changed answer")
        total, subset = map(int,counts.split())
        print("n=999 (stem, free, full, other, front)=", args, "answer=", result,
              "offer=", total, "probe/NONE/NONE=", subset)
        print("unmodified parser-safe wall ms incl. process and pipes:", times, "median=", median(times))
        if args[0]==0:
            require(total>=subset==formula, "cubic count")
    print("PASS errata checks")

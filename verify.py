#!/usr/bin/env python3
"""Reproduce the frozen source hash, Lean proof and independent C++ tests."""
from pathlib import Path
import argparse, hashlib, os, re, shutil, subprocess, tempfile
ROOT=Path(__file__).resolve().parent
V=ROOT/"verified-591"
def run(cmd, cwd=None, env=None, capture=False):
    return subprocess.run(cmd,cwd=cwd,env=env,check=True,text=True,stdout=subprocess.PIPE if capture else None,stderr=subprocess.STDOUT if capture else None)
def modules():
    ms=(V/"MODULES.txt").read_text().split()
    assert len(ms)==len(set(ms))==591
    return ms
def hashes():
    h={line.split(maxsplit=1)[1].strip():line.split()[0].lower()
       for line in (V/"dot-sources-final.sha256").read_text().splitlines() if line.strip()}
    for m in modules():
        p=m+".lean"
        assert hashlib.sha256((V/p).read_bytes()).hexdigest()==h[p],p
    assert hashlib.sha256((V/"FriendInitialized.cpp").read_bytes()).hexdigest()=="89655edc36323ca6d7c15bcd9c68658bd281ec320d4c9ffc839f4a1ca7f4d38c"
    print("PASS all 591 Lean module hashes and frozen C++ SHA256")
def lean():
    hashes()
    with tempfile.TemporaryDirectory(prefix="p2775-lean-") as d:
        d=Path(d)
        for m in modules(): shutil.copyfile(V/(m+".lean"),d/(m+".lean"))
        shutil.copyfile(ROOT/"lean-toolchain",d/"lean-toolchain")
        env=os.environ.copy(); env["LEAN_PATH"]=str(d)
        exe=os.environ.get("LEAN","lean")
        ver=run([exe,"--version"],cwd=d,env=env,capture=True).stdout
        print(ver.strip(),flush=True)
        if "4.19.0" not in ver: raise RuntimeError("Lean 4.19.0 required")
        for i,m in enumerate(modules(),1):
            run([exe,"-o",m+".olean",m+".lean"],cwd=d,env=env)
            print(f"PASS {i}/591 {m}",flush=True)
        (d/"ArticleFinalAxioms.lean").write_text("import DotFinalObservedWitness\n#print axioms P2775Temporal.Scan.FinalIntegration.verified_final_observed_witness\n",encoding="utf-8")
        out=run([exe,"ArticleFinalAxioms.lean"],cwd=d,env=env,capture=True).stdout
        print(out)
        assert "sorryAx" not in out
        m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",out)
        assert m and set(x.strip() for x in m.group(1).split(",")) <= {"propext","Classical.choice","Quot.sound"},out
        print("PASS 591/591 and final standard-axiom audit")
def cpp(full):
    with tempfile.TemporaryDirectory(prefix="p2775-cpp-") as d:
        d=Path(d); compiler=os.environ.get("CXX","g++")
        shutil.copyfile(ROOT/"validation/test.cpp",d/"test.cpp")
        shutil.copyfile(V/"FriendInitialized.cpp",d/"solver.cpp")
        exe=d/("check.exe" if os.name=="nt" else "check")
        run([compiler,"-std=c++17","-O2","test.cpp","-o",str(exe)],cwd=d)
        modes=[("all",10),("random",50000),("medium",5000),("target",2000)] if full else [("all",6),("random",100),("medium",100),("target",100)]
        for mode,n in modes: run([str(exe),mode,str(n)],cwd=d)
        # Independent provided stress data: compare the frozen and guarded candidates.
        solvers=[]
        for i,path in enumerate([V/"FriendInitialized.cpp",ROOT/"debug-reviewed/P2775-debug-parser-safe.cpp"]):
            out=d/(f"solver{i}"+(".exe" if os.name=="nt" else ""))
            run([compiler,"-std=c++17","-O2",str(path),"-o",str(out)],cwd=d)
            solvers.append(out)
        tests=sorted((ROOT/"validation").glob("*999*.in"))
        if not full: tests=tests[:2]
        for p in tests:
            ans=[]
            for exe in solvers:
                r=subprocess.run([str(exe)],input=p.read_bytes(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
                ans.append(r.stdout.strip())
            assert ans[0] and ans[0]==ans[1],(p.name,ans)
            print("PASS",p.name,ans[0].decode())
        print("PASS independent C++ checks")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("hash","lean","cpp","full"): p.add_argument("--"+arg,action="store_true")
    a=p.parse_args()
    if a.hash or not(a.lean or a.cpp): hashes()
    if a.lean: lean()
    if a.cpp: cpp(a.full)

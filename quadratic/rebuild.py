#!/usr/bin/env python3
"""Independent Lean source rebuild, no original olean cache."""
import os, subprocess, sys, tempfile
from pathlib import Path
base=Path(__file__).resolve().parent
if len(sys.argv)!=2 or sys.argv[1] not in ('AF-513','FastHoleBlack-609'):
    raise SystemExit('Usage: python quadratic/rebuild.py AF-513|FastHoleBlack-609')
p=base/sys.argv[1]
version=subprocess.check_output(['lean','--version'],text=True)
if '4.19.0' not in version:
    raise SystemExit('Expected Lean 4.19.0: '+version)
mods=[s.strip() for s in (p/'MODULES.txt').read_text(encoding='utf-8-sig').splitlines() if s.strip()]
assert len(mods)==(513 if sys.argv[1]=='AF-513' else 609)
with tempfile.TemporaryDirectory(prefix='p2775-lean-') as cache:
    env=dict(os.environ, LEAN_PATH=cache)
    for i, mod in enumerate(mods,1):
        rel=Path(*mod.split('.'))
        src=rel.with_suffix('.lean')
        dst=Path(cache)/rel.with_suffix('.olean')
        dst.parent.mkdir(parents=True,exist_ok=True)
        print(f'BUILD {i}/{len(mods)} {mod}',flush=True)
        subprocess.run(['lean','-o',str(dst),str(src)],cwd=p/'src',env=env,check=True)
    if (p/'VERIFY.lean').exists():
        subprocess.run(['lean','VERIFY.lean'],cwd=p,env=env,check=True)
    else:
        f=Path(cache)/'VerifyParameter.lean'
        f.write_text('import AFParamComplete\n#print axioms AFParamComplete.result_time_space\n',encoding='utf-8')
        subprocess.run(['lean',str(f)],cwd=cache,env=env,check=True)
    print(f'CLEAN {len(mods)}/{len(mods)}',flush=True)

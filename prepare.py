"""Prepare the shipped Lean 4.31.0 project from its locked dependency sources.
Run 'python3 prepare.py' in the project root. Uses the mathlib build cache.
"""
import os
import subprocess
from pathlib import Path
import re
import shutil
import hashlib
import json

root = Path(__file__).resolve().parent
os.chdir(root)
mathlib = root/'dependencies/mathlib'
env = os.environ.copy()
env['MATHLIB_NO_CACHE_ON_UPDATE'] = '1'
env.setdefault('LEAN_NUM_THREADS', '4')
def run(args, path=root, variables=env):
    subprocess.run(args, cwd=path, env=variables, check=True)
for rec in json.loads((root/'dependencies.sha256.json').read_text(encoding='utf-8')):
    p = root/rec['path']
    if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest() != rec['sha256']:
        raise SystemExit('Dependency is missing or modified: '+str(p))
print("The nine dependency source snapshots match their recorded checksums.",flush=True)
if not (root/'lake-manifest.json').exists():
    run(['lake','update'])
run(['lake','build','cache'])
cache = mathlib/'.lake/build/bin'/('cache.exe' if os.name=='nt' else 'cache')
src = subprocess.check_output(['lake','env','printenv','LEAN_SRC_PATH'],env=env,text=True).strip()
# Keep paths absolute when running the cache executable in mathlib's own directory.
env['LEAN_SRC_PATH'] = os.pathsep.join(str(Path(p).resolve()) for p in src.split(os.pathsep) if p)
env['PATH'] = str(Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin')+os.pathsep+env['PATH']
packages=mathlib/'.lake/packages'
packages.mkdir(parents=True,exist_ok=True)
deps=[d for d in (root/'dependencies').iterdir() if d.is_dir() and d!=mathlib]
for d in deps:
    target=packages/d.name
    if not target.exists():
        try:
            target.symlink_to(Path(os.path.relpath(d,packages)),target_is_directory=True)
        except OSError:
            target.mkdir(exist_ok=True)
mods = sorted(set(re.findall(r'^import (Mathlib\.[\w.]+)',(root/'HuppertSingle.lean').read_text(encoding='utf-8'),re.M)))
run([str(cache),'--repo=leanprover-community/mathlib4','get',*mods],mathlib)
# A Windows installation without symlink privileges uses a local copy.
for d in deps:
    data=packages/d.name
    build=data/'.lake/build'
    if not data.is_symlink() and build.is_dir():
        shutil.copytree(build,d/'.lake/build',dirs_exist_ok=True)
print("Ready. Run: lake env python3 verify.py",flush=True)

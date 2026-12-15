"""Check all local modules in dependency order with the project's Lean compiler.
Run after preparing the dependencies, using 'lake env python3 verify.py'.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('-j', type=int, default=2, choices=range(1,9), help='number of Lean processes')
args = parser.parse_args()
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def lean_name(path):
    return '.'.join(path.with_suffix('').parts)

paths = sorted(Path("Huppert").glob("*.lean")) + [Path("Huppert.lean"),Path("Audit.lean")]
mods = {lean_name(p):p for p in paths}
edges = {m:set(re.findall(r'^import\s+(Huppert(?:\.\w+)*)\b', p.read_text(encoding="utf-8"),re.M))
         for m,p in mods.items()}
assert all(d in mods for deps in edges.values() for d in deps)
seen = set()
def visit(mod):
    if mod not in seen:
        seen.add(mod)
        for d in edges[mod]:
            visit(d)
visit('Audit')
if set(mods)-seen:
    sys.exit('Missing from audit: '+str(sorted(set(mods)-seen)))
version = subprocess.check_output(['lean','--version'], text=True).strip()
if '4.31.0,' not in version:
    sys.exit('Expected Lean 4.31.0, got '+version)
if 'LEAN_PATH' not in os.environ:
    sys.exit('Use lake env python3 verify.py from this project')
print(version,flush=True)
out = root/'.lake/build/lib/lean'
out.mkdir(parents=True,exist_ok=True)
logdir = root/'logs'
logdir.mkdir(exist_ok=True)
reportfile = logdir/'verification.json'
if reportfile.exists(): reportfile.unlink()
report = {'compiler':version, 'entrypoint':'Huppert/Manuscript.lean',
          'lean_args':['-j','1','-t','0'], 'files':{}}
checkdir = Path(tempfile.mkdtemp(prefix='check-',dir=root/'.lake'))
env = os.environ.copy()
# All project imports must come from this run.
links = [s for s in env['LEAN_PATH'].split(os.pathsep) if s and Path(s).resolve()!=out.resolve()]
env['LEAN_PATH'] = os.pathsep.join([str(checkdir)]+links)
def compile_mod(m):
    src=mods[m]
    dest=checkdir/src.with_suffix('.olean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    cmd=['lean', *report['lean_args'], '-R', '.', '-o', str(dest),str(src)]
    data=sha(src)
    proc=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
    log=proc.stdout.decode('utf-8',errors='replace')
    if log or proc.returncode:
        (logdir/(m+'.log')).write_text(log,encoding='utf-8')
    if proc.returncode!=0 or not dest.exists() or sha(src)!=data:
        raise RuntimeError(m+' failed\n'+log[-3500:])
    if m=='Audit':
        audit = re.search(r'ALL_LOCAL_AXIOMS_PASS: .*',log)
        if not audit: raise RuntimeError('Audit did not run')
        print(audit.group(),flush=True)
    return {'sha256':data,'exit':0,'imports':sorted(edges[m])}

pending=set(mods)
done=set()
running={}
with ThreadPoolExecutor(max_workers=args.j) as pool:
    while pending or running:
        ready=sorted(m for m in pending if edges[m] <= done)
        for m in ready[:args.j-len(running)]:
            pending.remove(m)
            running[pool.submit(compile_mod,m)]=m
        if not running: sys.exit('Import cycle: '+str(pending))
        for f in wait(running,return_when=FIRST_COMPLETED).done:
            m=running.pop(f)
            report['files'][mods[m].as_posix()]=f.result()
            done.add(m)
            print(f'{len(done):3}/{len(mods)}  {m}',flush=True)
if any(sha(p)!=report['files'][p.as_posix()]['sha256'] for p in paths):
    sys.exit('Source changed during verification')
for src in checkdir.rglob('*.olean'):
    dest=out/src.relative_to(checkdir)
    dest.parent.mkdir(parents=True,exist_ok=True)
    src.replace(dest)
for folder in sorted(checkdir.rglob('*'),reverse=True):
    if folder.is_dir() and not any(folder.iterdir()): folder.rmdir()
if not any(checkdir.iterdir()): checkdir.rmdir()
report['module_count']=len(mods)-2
report['audit']=next(line for line in (logdir/'Audit.log').read_text(encoding='utf-8').splitlines() if 'ALL_LOCAL_AXIOMS_PASS' in line)
reportfile.write_text(json.dumps(report,ensure_ascii=False,indent=2,sort_keys=True)+'\n',encoding='utf-8')
print('All local proofs verified.',flush=True)

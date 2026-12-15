"""Check that the combined source matches the modules and compiles without local imports."""
import os
from pathlib import Path
import subprocess
import hashlib
import json
import re
import sys
import tempfile
root=Path(__file__).resolve().parent
os.chdir(root)
if not os.environ.get('LEAN_PATH'):
    sys.exit('Use lake env python3 verify_single.py')
file=Path('HuppertSingle.lean')
data=file.read_bytes()
if re.search(rb'^import (?!Mathlib\.|Lean\.)',data,flags=re.M):
    sys.exit('Unexpected local dependency')
with tempfile.TemporaryDirectory(dir=root/'.lake') as tmp:
    check=Path(tmp)/'HuppertSingle.lean'
    subprocess.run([sys.executable,'make_single.py',str(check)],check=True)
    if check.read_bytes()!=data:
        sys.exit('Run python3 make_single.py to include edits to the individual modules.')
proc=subprocess.run(['lean','-j','2','-t','0',str(file)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
msg=proc.stdout.decode('utf-8')
Path('logs').mkdir(exist_ok=True)
Path('logs/single.log').write_text(msg,encoding='utf-8')
print(msg)
proc.check_returncode()
expected=['proposition_3_1','proposition_4_2','theorem_1_2','theorem_1_1']
for name in expected:
    if not any(line.startswith("'Huppert.Paper."+name+"' depends on axioms:") and
               set(line.split('[')[-1].rstrip(']').split(', '))=={'propext','Classical.choice','Quot.sound'}
               for line in msg.splitlines()):
        sys.exit('Unexpected axiom output for '+name)
info={'compiler':subprocess.check_output(['lean','--version'], text=True).strip(),
      'file':file.name,'sha256':hashlib.sha256(data).hexdigest(),
      'lines':len(data.splitlines()),'generated_from_modules':True,
      'local_imports':False,'exit':proc.returncode}
Path('logs/single.json').write_text(json.dumps(info,indent=2)+'\n',encoding='utf-8')
print('Single-file edition verified.')

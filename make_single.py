"""Assemble the project in import order with Mathlib/Lean imports only."""
from pathlib import Path
import sys,re
root=Path(__file__).resolve().parent
order=[]; external=set(); seen=set()
def visit(m):
    if m in seen: return
    seen.add(m)
    src=(root/(m.replace('.','/')+'.lean')).read_text(encoding='utf-8')
    for dep in re.findall(r'^import (\S+)',src,re.M):
        if dep.startswith('Huppert.'): visit(dep)
        else: external.add(dep)
    if m=='Huppert': return
    src=re.sub(r'^import [^\n]+\n','',src,flags=re.M).strip()
    order.append((m,src))
visit('Huppert')
head='''/-!
# Huppert's ρ–σ problem for class sizes, finite solvable groups
Lean 4.31.0, mathlib fabf563a7c95a166b8d7b6efca11c8b4dc9d911f.
This file contains the proofs and imports only Mathlib and Lean.
Search for “namespace Huppert.Paper” for the numbered results.
The four cited results are explicit parameters, see FourLiteratureInputs.
-/
set_option maxHeartbeats 0
'''
out='\n'.join('import '+x for x in sorted(external))+'\n\n'+head
for i,(m,src) in enumerate(order):
    out+='\n/- '+m+' -/\nsection File'+str(i)+'\n'+src+'\nend File'+str(i)+'\n'
if 'Huppert.Manuscript' in seen:
    out+='\n'+'\n'.join('#print axioms Huppert.Paper.'+n for n in ['proposition_3_1','proposition_4_2','theorem_1_2','theorem_1_1'])+'\n'
Path(sys.argv[1] if len(sys.argv)>1 else 'HuppertSingle.lean').write_text(out,encoding='utf-8')

#!/usr/bin/env python3
"""Regenerate the navigational proof map from a verified Lean build.

The guide describes selected landmarks. It is outside the proof.
Use a passing fresh.py run and the manuscript for a release check.
"""
from collections import defaultdict
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
os.chdir(root)
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('tag',nargs='?',help='passing fresh.py tag')
p.add_argument('--write',action='store_true',help='replace the local guide instead of comparing it')
p.add_argument('--draft-log',type=Path,help='development only, use captured Index.lean output')
a = p.parse_args()
out = Path('Review/audit/ProofMap.md')
guide = Path('Review/checks/landmarks.tsv')
if a.draft_log:
    print('Draft guide from supplied index output. No run verification.')
    text = a.draft_log.read_text()
    manifest = None
else:
    if not a.tag or not re.fullmatch('[a-zA-Z0-9_-]+',a.tag):
        sys.exit('Specify a fresh verification tag')
    run = root/'Review/logs'/('rebuild-'+a.tag)
    if 'PASS Review.formal.ReviewRoot,' not in (run/'status.log').read_text().splitlines()[-1]:
        sys.exit('A passing fresh verification is required')
    manifest = {}
    for s in (run/'sources.sha256').read_text().splitlines():
        sha,name = s.split('  ',1)
        if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=sha:
            sys.exit('Changed source '+name)
        manifest[name]=sha
    env={**os.environ,'LEAN_PATH':(run/'lean-path.txt').read_text().strip(),
         'TMPDIR':str(root/'Review/tmp'), 'XDG_CACHE_HOME':str(root/'Review/tmp/cache')}
    env.pop('LEAN_SRC_PATH',None)
    text=subprocess.check_output(['nice','-n','17','lean','-j1','-DwarningAsError=true',
                                  'Review/checks/Index.lean'],env=env,text=True)
def module_file(module):
    path=Path(*module.split('.')).with_suffix('.lean')
    if module.startswith('DLog.'):
        path=Path('Review/port')/path
    if module.startswith('Mathlib.'):
        path=Path('Review/vendor/mathlib4')/path
    return path

def present(f):
    if not f.is_file(): return False
    if manifest is None or f.is_relative_to('Review/vendor/mathlib4'): return True
    return str(f) in manifest

def link(f,number=None):
    if not present(f): sys.exit('Missing file '+str(f))
    if f.is_relative_to('Review/vendor/mathlib4'):
        dest='https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/'+str(f.relative_to('Review/vendor/mathlib4'))
    else:
        dest=os.path.relpath(f,out.parent)
    return '['+f.name+(' line '+str(number) if number else '')+']('+dest+('#L'+str(number) if number else '')+')'

def code(name):
    return chr(96)+name+chr(96)

decls = {}
for line in text.splitlines():
    if not line.startswith('DECL '):
        sys.exit('Unexpected index output '+line[:200])
    _,name,module,number,kind=line.split()
    f=module_file(module)
    if not present(f): sys.exit('Source outside build '+str(f))
    n=int(number)
    if n<1 or name.split('.')[-1] not in f.read_text().splitlines()[n-1]:
        sys.exit(f'Location mismatch for {name} at {f} line {n}')
    if name in decls: sys.exit('Duplicate '+name)
    decls[name]=(f,n,kind)

rows=defaultdict(list)
order=[]
for line in guide.read_text().splitlines():
    section,name,desc=line.split('\t')
    order.append(name)
    rows[section].append((name,desc))
if order!=list(decls): sys.exit('Landmark list differs from the Lean index')
entries=defaultdict(list)
auxiliary=defaultdict(list)
named=set()
titles=set()
for f in sorted(Path('Review/manuscript').glob('*.typ')):
    if f.stem in ['bibliography','common','main','test-parent'] or f.stem.startswith('test-'):
        continue
    cur=None
    for s in f.read_text().splitlines():
        if s.startswith('= '):
            cur=s[2:].split(' <')[0].strip()
            titles.add(cur)
        for ref in re.findall('#raw\\("([A-Za-z][A-Za-z0-9_.]*)"\\)',s)+re.findall(
                chr(96)+'([A-Za-z][A-Za-z0-9_.]*)'+chr(96),s):
            if not cur: continue
            matches=[n for n in decls if n==ref or n.endswith('.'+ref)]
            if len(matches)==1:
                named.add(ref)
                continue
            module=ref if ref.startswith(('DLog.','MathProofs.')) else 'Review.formal.'+ref
            src=module_file(module)
            if present(src):
                if src not in entries[cur]: entries[cur].append(src)
            elif ref in {'Lean','Mathlib','PROOF.sha256','leanchecker','leanexport','lean4lean','nanoda_bin'}:
                auxiliary[cur].append(ref)
            else: sys.exit('Unresolved or ambiguous code reference '+ref+' in '+str(f))
if not set(rows).issubset(titles):
    sys.exit('Missing chapter '+str(set(rows)-titles))
doc = ['# Guide to the checked declarations','',
       'Begin with the independent statements in the first table. Each proof link below gives the defining module and line reported by Lean. The labels summarize the role of that declaration. Inspect the formal type for its exact hypotheses. The index is a reading aid, separate from kernel checking.','',
       'In the source distribution the proof files are under '+code('Review/formal')+', the imported lattice and elementary routines under '+code('Review/port/DLog')+', and the four selected digit-tree sources under '+code('MathProofs')+'. The Mathlib link is pinned to its public Git revision.','',
       'For the performance claim, check the order of quantifiers, the independent run predicate and the two terminal proofs first. Then follow the program and space arguments back through the composition. The last two mathematical chapters are supplementary. The alternative counts calls under an oracle contract. Neither main solution depends on it.','']
for title in [*rows,*(t for t in entries if t not in rows)]:
    doc += ['## '+title,'']
    listed=set()
    if rows[title]:
        doc += ['| Role | Lean name | Source |','| --- | --- | --- |']
    for name,label in rows[title]:
        f,num,kind=decls[name]
        doc += [f'| {label} | {code(name)} | {link(f,num)} |']
        listed.add(f)
    if listed: doc+=['']
    further=[link(f) for f in entries[title] if f not in listed]
    if further:
        doc+=['Other source files cited here include '+', '.join(further)+'.','']
result='\n'.join(doc)
if a.write:
    out.parent.mkdir(exist_ok=True,parents=True)
    out.write_text(result)
elif result!=out.read_text():
    sys.exit('The checked guide differs from '+str(out))
print(len(decls),'declarations in',len(rows),'chapters')
print(len(named),'distinct declaration references and',
      len(set(f for files in entries.values() for f in files)),'distinct module references in the manuscript')
print(hashlib.sha256(result.encode()).hexdigest(),out)

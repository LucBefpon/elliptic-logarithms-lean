#!/usr/bin/env python3
"""Summarize one sealed verification run. This script never verifies a theorem.

Reads the source, object, replay, export and comparison records. Also
rehashes the selected files. The output has no local absolute paths.
Run immediately after checks/external.py, before changing any sources.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys

root=Path(__file__).resolve().parents[2]
os.chdir(root)
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('tag')
p.add_argument('--label',default='external')
p.add_argument('--write',action='store_true',help='save under Review/logs/rebuild-TAG/LABEL/receipt.json')
a=p.parse_args()
def ok(test,msg):
    if not test:
        sys.exit(msg)

def digest(path):
    with open(path,'rb') as file:
        return hashlib.file_digest(file,'sha256').hexdigest()

def manifest(path,verify=True):
    out={}
    for row in path.read_text().splitlines():
        sha,name=row.split('  ',1)
        ok(re.fullmatch('[0-9a-f]{64}',sha) and name not in out,'Malformed entry '+name)
        if verify:
            ok(digest(name)==sha,'Changed entry '+name)
        out[name]=sha
    ok(out,'Empty manifest '+str(path))
    return out

def receipt(tag,label):
    for name in [tag,label]:
        ok(re.fullmatch('[A-Za-z0-9_-]+',name),'Specify a simple label')
    run=Path('Review/logs')/('rebuild-'+tag)
    ext=run/label
    builds=(run/'status.log').read_text().splitlines()
    stages=(ext/'status.log').read_text().splitlines()
    ok('PASS Review.formal.ReviewRoot,' in builds[-1],'Fresh verification incomplete')
    ok('PASS full release checks' in stages[-1],'No full export run')
    full=json.loads((ext/'full.json').read_text())
    ok(full['source_tag']==tag and full['steps']==['export','inspect','nanoda','lean4lean','paranoid','leanchecker'],
       'Incomplete receipt')
    for name,sha in full['reports'].items():
        ok(Path(name).name==name and digest(ext/name)==sha,'Changed external report '+name)
    for f,g in [('Audit.lean.in','Audit.lean'),('Closure.lean.in','Closure.lean'),('fresh.py','fresh.py'),
                ('public-order.txt','public-order.txt')]:
        ok(digest(run/f)==digest(Path('Review/checks')/g),'Changed checker '+g)
    for name in ('external.py','spec.py'):
        ok(digest(ext/name)==digest(Path('Review/checks')/name),'Changed script '+name)
    src=manifest(run/'sources.sha256')
    obj=manifest(run/'objects.sha256')
    ok(len(src)==len(obj) and digest(run/'sources.sha256')==full['source_manifest'],'Source or object manifest mismatch')
    files={prefix:sum(n.startswith(prefix) for n in src)
             for prefix in ['Review/formal/','Review/port/DLog/','MathProofs/']}
    ok(sum(files.values())==len(src),'Unrecognized source location')
    package=Path('PROOF.sha256')
    if package.is_file():
        package_files=manifest(package)
        ok(all(package_files.get(n)==s for n,s in src.items()),'Package and build sources differ')
    public=None
    order=(run/'public-order.txt').read_text().splitlines()
    if (run/'public-build.txt').exists():
        pt=(run/'public-build.txt').read_text().strip()
        ok(re.fullmatch('[A-Za-z0-9_-]+',pt),'Invalid public label')
        pub=Path('Review/logs')/('public-'+pt)
        plog=(pub/'status.log').read_text().splitlines()
        ok('PASS ' in plog[-1] and 'public modules from source' in plog[-1],'Public build incomplete')
        psrc=manifest(pub/'sources.sha256')
        pobj=manifest(pub/'objects.sha256')
        ok(len(psrc)==len(order),'Public source count mismatch')
        ok(digest(pub/'public.py')==digest('Review/checks/public.py'),'Changed public build procedure')
        ok(digest(pub/'revisions.txt')==digest(run/'revisions.txt'),'Public revision disagreement')
        ok(manifest(pub/'lean.sha256',False)['lean']==manifest(run/'binaries.sha256',False)['lean'],
           'Different Lean binaries')
        public={'tag':pt,'begin':plog[0].split()[0],'finish':plog[-1].split()[0],
                'segments':sum('completed. Import path' in row for row in plog),
                'sources':len(psrc),'source_manifest':digest(pub/'sources.sha256'),
                'object_files':len(pobj),'object_manifest':digest(pub/'objects.sha256')}
    axioms=(run/'axioms.log').read_text()
    audit=re.search(r'All (\d+) theorems and all supporting project declarations passed\.',axioms)
    ok(audit,'Missing axiom check')
    ok(set(re.findall(r'(?m)^Public import (\S+)$',axioms))==set(order),'Unexpected public import list')
    audited={name:{'defining_modules':int(mm),'declarations':int(dd),'theorems':int(tt)}
             for name,mm,dd,tt in re.findall(r'(?m)^([\w.]+): (\d+) contributing modules, (\d+) declarations, (\d+) theorems, dependencies',axioms)}
    ok(sum(k['theorems'] for k in audited.values())==int(audit[1]),'Incomplete local axiom counts')
    ok((run/'replay.log').read_text().strip()=='replaying Review.formal.ReviewRoot with --fresh','Unexpected replay message')
    walk=(run/'closure.log').read_text()
    ok(walk.strip().endswith('Expression walk passed.'),'No expression walk')
    counts=[dict(zip(('declarations','theorem_values','opaque_values'),map(int,group))) for group in
            re.findall(r'(?m)^(\d+) declarations, (\d+) theorem values, (\d+) opaque values$',walk)]
    ok(len(counts)==3,'Unexpected walk count')
    raw_groups=re.findall(r'(?s)Cumulative closure after adding \[(.*?)\]',walk)
    walked=[m.strip() for g in raw_groups for m in g.split(',')]
    ok(sorted(walked)==sorted(full['targets']) and len(set(walked))==len(walked),'Walk/export targets disagree')
    for k in ['MathProofs','Review','DLog']:
        nums=re.findall(r'(?m)^'+k+r' has (\d+) contributing modules$',walk)
        ok(len(nums)==3,'No local cumulative counts')
        for count,n in zip(counts,nums): count[k+'_modules']=int(n)
    comp=json.loads((ext/'comparison.json').read_text())
    info=json.loads((ext/'inspection.json').read_text())
    exp=Path('Review/tmp')/(tag+'-'+label+'.jsonl')
    iso=exp.with_name(exp.stem+'-spec.jsonl')
    ok(digest(exp)==full['sha256']==stages[-1].split()[-1],'Export digest discrepancy')
    ok(digest(iso)==full['isolated_sha256']==comp['prefix_hash'],'Statement digest discrepancy')
    ok(exp.stat().st_size==info['bytes'] and iso.stat().st_size==comp['prefix_bytes'],'Unexpected file length')
    ok(sorted(info['targets'])==sorted(walked),'Inspection and export target mismatch')
    ok(comp['axioms']==info['axioms']==['Classical.choice','Quot.sound','propext'],'Axiom discrepancy')
    ok(comp['theorem_types']=={s.replace('.statement','.solution'):s for s in full['statements']},
       'Wrong theorem type comparison')
    ok(comp['name_count']==counts[-1]['declarations']==full['declarations'] and
       info['theorems']==counts[-1]['theorem_values']==full['theorem_count'] and
       comp['block_count']==full['blocks'],'Wrong export counts')
    binaries=manifest(run/'binaries.sha256',False)
    for line in stages:
        m=re.search(r'\(([a-f0-9]{64})  ([\w-]+)\)',line)
        if m:
            if m[2] in binaries: ok(binaries[m[2]]==m[1],'Binary mismatch')
            binaries[m[2]]=m[1]
    ok(set(binaries)=={'lean','leanchecker','leanexport','leanchecker-paranoid','lean4lean','nanoda_bin'},
       'Missing binary identity')
    controls=[s.removeprefix('Rejected control ') for s in (ext/'comparison.log').read_text().splitlines()
              if s.startswith('Rejected control ')]
    ok(len(set(controls))>=14,'Missing negative comparison controls')
    return dict(tag=tag,format_version=1,toolchain=builds[0].split('  ',1)[1],binaries_sha256=binaries,
                public_build=public,public_revisions=manifest_revisions(run),public_modules=len(order),
                package_proof_manifest=digest(package) if package.exists() else None,
                local={'begin':builds[0].split()[0],'finish':builds[-1].split()[0],
                       'source_files':len(src),'by_location':files,'axiom_audit':audited,
                       'theorem_count':int(audit[1]),'sources':full['source_manifest'],
                       'objects':digest(run/'objects.sha256'),'fresh_replay':True},
                expression_walk={'elliptic':counts[0],'elliptic_and_sharp':counts[1],'all_targets':counts[2]},
                isolated={'types':comp['theorem_types'],'bytes':comp['prefix_bytes'],
                          'sha256':comp['prefix_hash'],'negative_controls':controls},
                export={'begin':stages[0].split()[0],'finish':stages[-1].split()[0],
                        'metadata':comp['export_format'],'bytes':info['bytes'],'lines':info['lines'],
                        'sha256':full['sha256'],'counts':comp['record_counts'],'axioms':info['axioms'],
                        'declaration_names':comp['name_count'],'declaration_blocks':comp['block_count'],
                        'targets':full['targets'],'steps':full['steps']},
                raw_receipt_sha256=digest(ext/'full.json'))

def manifest_revisions(run):
    out={}
    for line in (run/'revisions.txt').read_text().splitlines():
        sha,key=line.split('  ',1)
        ok(re.fullmatch('[a-f0-9]{40}',sha) and key.startswith('Review/vendor/mathlib4'),'Bad revision')
        out[key]=sha
    return out

data=receipt(a.tag,a.label)
s=json.dumps(data,indent=2,ensure_ascii=False)+'\n'
if a.write:
    target=Path('Review/logs')/('rebuild-'+a.tag)/a.label/'receipt.json'
    if not target.exists():
        with target.open('x') as f: f.write(s)
    ok(target.read_text()==s,'Different result for this label')
    print(digest(target),target)
else:
    print(s,end='')

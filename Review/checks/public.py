#!/usr/bin/env python3
"""Rebuild the public closure directly from the pinned Git sources.

Use only the official Lean toolchain and the new output tree for Lean
imports. The ordered source list is available with the review, so the
build itself never needs a compiled Mathlib or a network connection.
"""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[2]
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('tag')
parser.add_argument('--resume', action='store_true', help='use the already validated prefix of this build')
args = parser.parse_args()
if not re.fullmatch('[A-Za-z0-9_-]+',args.tag):
    sys.exit('Use a simple tag')
tag = 'public-'+args.tag
dest = root/'Review/fresh'/tag
logs = root/'Review/logs'/tag
source = root/'Review/vendor/mathlib4'
toolchain = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve()
lean = toolchain/'bin/lean'
if subprocess.check_output([lean,'--githash'],text=True).strip() != '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9':
    sys.exit('Use the official Lean 4.36.0 toolchain')
order = Path('Review/checks/public-order.txt').read_text().splitlines()
if len(set(order))!=len(order):
    sys.exit('Duplicate public module')
expected = {source:'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'}
for dep in json.loads((source/'lake-manifest.json').read_text())['packages']:
    expected[source/'.lake/packages'/dep['name']] = dep['rev']

def check_revisions():
    for folder,rev in expected.items():
        git = ['git','-C',str(folder)]
        if subprocess.check_output([*git,'rev-parse','HEAD'],text=True).strip()!=rev:
            sys.exit('Wrong revision in '+str(folder))
        if subprocess.check_output([*git,'status','--porcelain','--untracked-files=no']):
            sys.exit('Changed sources in '+str(folder))

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def record(f):
    return f'{sha(f)}  {f.relative_to(root)}\n'

def validate(f):
    for line in f.read_text().splitlines():
        digest,relative = line.split('  ',1)
        if sha(root/relative)!=digest:
            sys.exit('Changed file '+relative)

def put(f,data):
    if args.resume:
        if (logs/f).read_text()!=data:
            sys.exit('Changed run input '+f)
    else:
        (logs/f).write_text(data)

def report(msg):
    stamp = dt.datetime.now(dt.UTC).isoformat(timespec='seconds')
    print(stamp,msg,flush=True)
    with (logs/'status.log').open('a') as log:
        print(stamp,msg,file=log)

def objects(name):
    # Avoid prefix collisions such as Basic.olean and BasicHelp.olean.
    stem=dest.joinpath(*name.split('.'))
    paths=[stem.with_suffix(suffix) for suffix in ('.olean','.olean.server','.olean.private','.ir')]
    if not paths[0].is_file():
        sys.exit('Missing public object for '+name)
    return ''.join(record(f) for f in paths if f.is_file())

check_revisions()
packages={k.name.lower():k for k in expected}
packages['mathlib']=source
units=[(name,packages[name.split('.')[0].lower()],Path(*name.split('.')).with_suffix('.lean')) for name in order]
dest.mkdir(exist_ok=args.resume,parents=True)
logs.mkdir(exist_ok=args.resume,parents=True)
if (logs/'objects.sha256').exists():
    sys.exit('Complete build already sealed')
m=logs/'built.jsonl'
if not args.resume:
    m.touch(exist_ok=False)
put('sources.sha256',''.join(record(directory/src) for _,directory,src in units))
put('revisions.txt',''.join(f'{r}  {k.relative_to(root)}\n' for k,r in expected.items()))
put('lean-path.txt',os.pathsep.join([str(dest),str(toolchain/'lib/lean')])+'\n')
put('public.py',Path(__file__).read_text())
put('lean.sha256',sha(lean)+'  lean\n')
env={**os.environ,'LEAN_PATH':(logs/'lean-path.txt').read_text().strip(),'LEAN_NUM_THREADS':'2',
     'TMPDIR':str(root/'Review/tmp'),'XDG_CACHE_HOME':str(root/'Review/tmp/cache')}
env.pop('LEAN_SRC_PATH',None)
built=[json.loads(line) for line in m.read_text().splitlines()]
for i,(name,records) in enumerate(built):
    if order[i]!=name or objects(name)!=records:
        sys.exit('Completed prefix changed at '+name)
n=len(built)
start=time.monotonic()
report(f'{len(units)} public sources, {n} completed. Import path '+env['LEAN_PATH'])
for i,(name,folder,f) in enumerate(units[n:],n+1):
    target=dest/f.with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    options=[]
    if folder==source:
        options=['-Dpp.unicode.fun=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3',
                 '-Dweak.linter.unreachableTactic=false','-Dweak.linter.unnecessarySeqFocus=false']
    report(f'{i:4}/{len(units)} {name}')
    path=logs/(name+'.log')
    with path.open('w') as out:
        code=subprocess.run(['nice','-n','18',lean,'-j2',*options,'-o',target,f],
              env=env,cwd=folder,stdout=out,stderr=subprocess.STDOUT).returncode
    text=path.read_text(errors='replace')
    if code or re.search(r'(?im)^(?:.*?: )?(?:panic!|panic:|panicked|uncaught exception|error:|fatal error:)',text):
        report(f'FAIL {name} ({code})')
        sys.exit(text[-2800:])
    with m.open('a') as log:
        print(json.dumps((name,objects(name))),file=log,flush=True)
check_revisions()
validate(logs/'sources.sha256')
lines=''.join(json.loads(line)[1] for line in m.read_text().splitlines())
if lines!=''.join(objects(name) for name in order):
    sys.exit('Public outputs changed during build')
if {p.relative_to(dest) for p in dest.rglob('*.olean')}!={f.with_suffix('.olean') for _,_,f in units}:
    sys.exit('Unexpected public object set')
(logs/'objects.sha256').write_text(lines)
report(f'PASS {len(units)} public modules from source, final segment {time.monotonic()-start:.1f} seconds')

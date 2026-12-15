#!/usr/bin/env python3
"""Prepare and compare the pinned public sources for a no-cache rebuild.

With --seed, each public dependency is fetched exclusively from a local
Git checkout. With --verify, only the local source verification is run.
The default fetch goes to public GitHub repositories and retrieves just
the listed public revisions. It requires no account or authentication.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

base = Path(__file__).resolve().parents[2]
os.chdir(base)
cli = argparse.ArgumentParser(description=__doc__)
how = cli.add_mutually_exclusive_group()
how.add_argument('--seed', type=Path, help='local mathlib4 Git checkout with .lake/packages')
how.add_argument('--verify', action='store_true')
a = cli.parse_args()
seed = a.seed.resolve() if a.seed else None
public = base/'Review/vendor/mathlib4'
rev = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
for folder in ('tmp','tmp/cache','logs','build','vendor'):
    (base/'Review'/folder).mkdir(exist_ok=True,parents=True)
env = dict(os.environ, TMPDIR=str(base/'Review/tmp'),
           XDG_CACHE_HOME=str(base/'Review/tmp/cache'), GIT_TERMINAL_PROMPT='0')
for key in ('GIT_DIR','GIT_WORK_TREE','GIT_INDEX_FILE','GIT_COMMON_DIR'):
    env.pop(key,None)

def git(path,*args):
    return subprocess.check_output(['git','-c','credential.helper=','-C',str(path),*args],env=env)

def verify_one(path,remote,commit,files):
    if not re.fullmatch('[0-9a-f]{40}',commit):
        sys.exit('Expected a pinned Git revision')
    if not re.fullmatch(r'https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+',remote):
        sys.exit('Expected a public GitHub repository URL')
    if not path.exists():
        if a.verify:
            sys.exit('Missing public checkout '+str(path))
        path.mkdir(parents=True)
        git(path,'init','-q')
        url = (seed/path.relative_to(public)).as_uri() if seed else remote
        git(path,'fetch','--quiet','--depth=1','--no-tags',url,commit)
        git(path,'checkout','--quiet','--detach',commit)
    if git(path,'rev-parse','HEAD').decode().strip()!=commit:
        sys.exit('Wrong revision. Existing checkout left unchanged in '+str(path))
    blobs = {}
    for entry in git(path,'ls-tree','--full-tree','-r','-z',commit).split(b'\0'):
        if not entry:
            continue
        attr,name=entry.split(b'\t',1)
        mode,kind,oid=attr.split()
        if kind==b'blob' and mode in (b'100644',b'100755'):
            blobs[name.decode()]=oid.decode()
    for name in files:
        f=path/name
        if name not in blobs or f.is_symlink() or not f.resolve().is_relative_to(path.resolve()):
            sys.exit('Source is absent from the pinned checkout or is a link '+str(f))
        buf=f.read_bytes()
        if hashlib.sha1(b'blob '+str(len(buf)).encode()+b'\0'+buf).hexdigest()!=blobs[name]:
            sys.exit('Source differs from pinned Git blob '+str(f))
    print(commit,path.relative_to(base),len(files),'verified',flush=True)

units=(base/'Review/checks/public-order.txt').read_text().splitlines()
names = {}
for mod in units:
    names.setdefault(mod.split('.')[0].lower(),[]).append(mod.replace('.','/')+'.lean')
verify_one(public,'https://github.com/leanprover-community/mathlib4',rev,
           ['lake-manifest.json',*names.pop('mathlib')])
for pkg in json.loads((public/'lake-manifest.json').read_text())['packages']:
    name=pkg['name']
    if not re.fullmatch('[A-Za-z0-9_-]+',name) or pkg['type']!='git':
        sys.exit('Unexpected public package '+name)
    verify_one(public/'.lake/packages'/name,pkg['url'],pkg['rev'],names.pop(name.lower(),[]))
if names:
    sys.exit('Missing package '+str(list(names)))
print('PASS',len(units),'public Lean sources and Mathlib dependency manifest')

#!/usr/bin/env python3
"""Build a named review theorem from source in a new directory, audit every
local declaration and replay the resulting transitive environment from empty.
Run from the snapshot root. Only toolchain and public Mathlib objects are reused.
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

base = Path(__file__).resolve().parents[2]
os.chdir(base)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('module', nargs='?', default='Review.formal.ReviewRoot')
parser.add_argument('--tag', default=dt.datetime.now(dt.UTC).strftime('%Y%m%d-%H%M%S'))
parser.add_argument('--list', action='store_true', help='print selected sources only')
parser.add_argument('--public-tag', help='tag of a sealed checks/public.py build')
parser.add_argument('--public', action='store_true', help='print public Mathlib imports as relative paths')
a = parser.parse_args()
if not re.fullmatch(r'[a-zA-Z0-9_-]+', a.tag):
    sys.exit("Tag must be a simple directory name")
if not re.fullmatch(r'Review\.formal\.\w+', a.module):
    sys.exit("Specify a module in Review.formal")
sources, pending, imported = {}, set(), set()
def visit(name):
    if name in sources:
        return
    if not name.startswith(('MathProofs.', 'Review.formal.', 'DLog.')):
        imported.add(name)
        return
    if name in pending:
        raise RuntimeError(f'Import cycle at {name}')
    pending.add(name)
    path = Path(*name.split('.')).with_suffix('.lean')
    if name.startswith('DLog.'):
        path = Path('Review/port') / path
    data = path.read_bytes()
    # All local inputs in this snapshot use ordinary single-line imports.
    for line in data.decode('utf-8').splitlines():
        match = re.match(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)', line)
        if match:
            visit(match[1])
    pending.remove(name)
    sources[name] = (path, hashlib.sha256(data).hexdigest())
visit(a.module)
release = a.module == 'Review.formal.ReviewRoot'
if release:
    for module in ('GroupWire','GroupFixedMachine','PublicClock','LiteralExamples','MaskConclusion',
                   'BoxMachine','ProblemStatement','ProblemProof','SharpStatement','SharpProof',
                   'EncodingLength','ProblemSanity','ClearUniform','CorrExistence','CorrCount','FixedLiteral','ReaderRecord','CompactFamily','SharpDyadic','SharpDyadicProof'):
        if 'Review.formal.'+module not in sources:
            sys.exit('Incomplete release root, missing '+module)
    disk = set(Path('Review/formal').rglob('*.lean')) | set(Path('Review/port/DLog').rglob('*.lean'))
    missing = disk-set(path for path,_ in sources.values())
    if missing:
        sys.exit('Uncovered sources '+str(sorted(missing)))
if any(not m.startswith(('Init.','Lean.','Std','Mathlib.')) for m in imported):
    sys.exit('Unexpected external module in '+str(sorted(imported)))
if a.public:
    for name in sorted(imported):
        if name.startswith('Mathlib.'):
            print(name.replace('.','/')+'.lean')
    sys.exit(0)
if a.list:
    for path, _ in sources.values():
        print(path)
    sys.exit(0)

mathlib = (base / 'Review/vendor/mathlib4').resolve()
if subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'], text=True).strip() != 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842':
    sys.exit('Unexpected Mathlib revision')
lean_dir = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve()
public_dir=None
if a.public_tag:
    if not re.fullmatch('[A-Za-z0-9_-]+',a.public_tag):
        sys.exit('Invalid public tag')
    public_dir=base/'Review/logs'/('public-'+a.public_tag)
    public=[base/'Review/fresh'/public_dir.name,lean_dir/'lib/lean']
    if (public_dir/'lean-path.txt').read_text().strip()!=os.pathsep.join(map(str,public)):
        sys.exit('Wrong path for public modules')
    if 'PASS' not in (public_dir/'status.log').read_text().splitlines()[-1]:
        sys.exit('Public rebuild is not complete')
else:
    public = [Path(p).resolve() for p in Path('Review/build/mathlib-path.txt').read_text().strip().split(os.pathsep)]
    if not all(p.is_relative_to(mathlib) or p.is_relative_to(lean_dir) for p in public):
        sys.exit('Unexpected public Lean import directory')
version = subprocess.check_output(['lean','--version'],text=True).strip()
if '4.36.0,' not in version or '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' not in version:
    sys.exit('This verification run requires official Lean 4.36.0')
expected = {mathlib:'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'}
for package in json.loads((mathlib/'lake-manifest.json').read_text())['packages']:
    expected[mathlib/'.lake/packages'/package['name']] = package['rev']
def dependencies():
    if public_dir:
        for filename in ('sources.sha256','objects.sha256'):
            for line in (public_dir/filename).read_text().splitlines():
                digest,rel=line.split('  ',1)
                if hashlib.sha256((base/rel).read_bytes()).hexdigest()!=digest:
                    sys.exit('Changed public file '+rel)
    for directory, revision in expected.items():
        cmd = ['git','-C',str(directory)]
        if subprocess.check_output([*cmd,'rev-parse','HEAD'],text=True).strip() != revision:
            sys.exit('Unexpected dependency revision '+str(directory))
        if subprocess.check_output([*cmd,'status','--porcelain','--untracked-files=no']):
            sys.exit('Modified files in dependency '+str(directory))
dependencies()
out = base / 'Review/fresh' / a.tag
out.mkdir(parents=True, exist_ok=False)
logs = base / 'Review/logs' / ('rebuild-' + a.tag)
logs.mkdir(parents=True, exist_ok=False)
env = {**os.environ, 'LEAN_PATH':os.pathsep.join(map(str, [out,*public])),
       'TMPDIR':str(base/'Review/tmp'), 'XDG_CACHE_HOME':str(base/'Review/tmp/cache'),
       'LEAN_NUM_THREADS':'2'}
env.pop('LEAN_SRC_PATH', None)
def log(message):
    line = dt.datetime.now(dt.UTC).isoformat(timespec='seconds') + '  ' + message
    print(line,flush=True)
    with (logs/'status.log').open('a') as f:
        print(line,file=f)
def run(name, cmd):
    with (logs/(name+'.log')).open('w') as f:
        result = subprocess.run(['nice','-n','13',*cmd],env=env,stdout=f,stderr=subprocess.STDOUT)
    result_text = (logs/(name+'.log')).read_text(errors='replace')
    if re.search(r'(?im)^(?:.*?: )?(?:panic!|panic:|panicked|uncaught exception|error:|fatal error:)',result_text):
        log(f'FAIL {name} (diagnostic)')
        sys.exit(result_text[-4000:])
    if result.returncode:
        log(f'FAIL {name} ({result.returncode})')
        sys.exit((logs/(name+'.log')).read_text()[-4000:])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def unchanged():
    for path, expected in sources.values():
        if sha(path) != expected:
            sys.exit(f'Source changed during verification: {path}')
    for live, frozen in frozen_checks:
        if live.read_bytes()!=frozen.read_bytes():
            sys.exit('Verification script changed during run '+str(live))
def identities():
    lines = []
    for name in sources:
        obj = out.joinpath(*name.split('.')).with_suffix('.olean')
        lines.append(f'{sha(obj)}  {obj.relative_to(base)}\n')
    return ''.join(lines)
audit_template = Path('Review/checks/Audit.lean')
audit = logs/'Audit.lean'
audit.write_text(audit_template.read_text().replace('Review.formal.CheckpointA',a.module))
(logs/'sources.sha256').write_text(''.join(f'{digest}  {path}\n' for path,digest in sources.values()))
(logs/'public-imports.txt').write_text(''.join(m+'\n' for m in sorted(imported)))
(logs/'lean-path.txt').write_text(env['LEAN_PATH']+'\n')
frozen_checks = []
for source in ('Review/checks/public-order.txt','Review/checks/fresh.py','Review/checks/Audit.lean','Review/checks/Closure.lean'):
    saved = logs/Path(source).name.replace('.lean','.lean.in')
    saved.write_bytes(Path(source).read_bytes())
    frozen_checks.append((Path(source),saved))
if public_dir:
    (logs/'public-build.txt').write_text(a.public_tag+'\n')
(logs/'revisions.txt').write_text(''.join(f'{r}  {k.relative_to(base)}\n' for k,r in expected.items()))
(logs/'binaries.sha256').write_text(''.join(f"{sha(lean_dir/'bin'/tool)}  {tool}\n"
                                           for tool in ('lean','leanchecker')))
log(version)
log(f'{a.module}, {len(sources)} source files, initially empty object path {out.relative_to(base)}')
start = time.monotonic()
for i,(name,(path,digest)) in enumerate(sources.items(),1):
    target = out.joinpath(*name.split('.')).with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    root = 'Review/port' if name.startswith('DLog.') else '.'
    log(f'{i:4}/{len(sources)} {name}')
    run(name, ['lean','-j2','-DwarningAsError=true','-R',root,'-o',str(target),str(path)])
unchanged()
oleans = identities()
(logs/'objects.sha256').write_text(oleans)
log('Audit declarations and transitive axioms')
run('axioms',['lean','-j1','-DwarningAsError=true',str(audit)])
transcript = (logs/'axioms.log').read_text().strip()
found = re.findall(r'^Local import (\S+)$',transcript,re.M)
if set(found) != set(sources) or len(found) != len(sources):
    sys.exit('Imported and compiled module sets differ '+str(set(found)^set(sources)))
if not re.search(r'All [1-9][0-9]* theorems and all supporting project declarations passed\.$',transcript):
    sys.exit('Incomplete axiom audit')
public_names=re.findall(r'^Public import (\S+)$',transcript,re.M)
if release:
    ordered=Path('Review/checks/public-order.txt').read_text().splitlines()
    if set(ordered)!=set(public_names):
        sys.exit('Unexpected public module set '+str(set(ordered)^set(public_names)))
    log(f'Confirmed exact closure of {len(found)} local and {len(public_names)} public modules outside the Lean toolchain')
log('\n'.join(s for s in transcript.splitlines() if not s.startswith(('Local import ','Public import '))))
if release:
    log('Independent expression walk of theorem dependencies')
    walk = logs/'Closure.lean'
    walk.write_bytes((logs/'Closure.lean.in').read_bytes())
    run('closure',['lean','-j1','-DwarningAsError=true',str(walk)])
    transcript = (logs/'closure.log').read_text().strip()
    if (not transcript.endswith('Expression walk passed.') or
        transcript.count('No unsafe or partial dependencies.')!=3 or
        not all(name in transcript for name in ('EllipticLogarithm.solution','SharpQuadraticSum.solution'))):
        sys.exit('Incomplete expression walk')
    log('\n'.join(s for s in transcript.splitlines() if s.startswith(('Inspected ','Cumulative ',
        'Axioms ', 'MathProofs has ','DLog has ','Review has ','Expression walk ')) or 'theorem values' in s))
log('Replay transitive environment from empty')
run('replay',[str(lean_dir/'bin/leanchecker'),'--fresh','-v',a.module])
if (logs/'replay.log').read_text().strip()!=f'replaying {a.module} with --fresh':
    sys.exit('Review unexpected kernel replay transcript')
unchanged()
dependencies()
if identities()!=oleans:
    sys.exit('Compiled module changed during audit or replay')
log(f'PASS {a.module}, {len(sources)} source files, {time.monotonic()-start:.1f} seconds')

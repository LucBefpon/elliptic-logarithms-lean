#!/usr/bin/env python3
"""Compare an isolated build of the specifications to the proof export.

The three statements are the first three roots in checks/external.py. Lean's
exporter emits the transitive dependency closure of each root in order.
This script checks that the isolated export is an exact prefix, then checks
the declared types of the three exported proof terms. No proof checking
is performed by this script. Run the kernel checks separately.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
os.chdir(root)
specs = ['EllipticLogarithm.statement','SharpQuadraticSum.statement','SharpQuadraticSum.Dyadic.statement']
solutions = {k.replace('.statement','.solution'):k for k in specs}
sources = ('ProblemStatement','SharpStatement','SharpDyadic')
module = 'Review.formal.SharpDyadic'
allowed = ['Classical.choice','Quot.sound','propext']

def digest(path):
    with path.open('rb') as src:
        return hashlib.file_digest(src, 'sha256').hexdigest()

def require(test, reason):
    if not test:
        raise ValueError(reason)

def verify_prefix(clean, full):
    length = 0
    while True:
        chunk = clean.read(1<<20)
        if not chunk:
            break
        require(full.read(len(chunk)) == chunk, 'Statement prefix mismatch')
        length += len(chunk)
    require(length > 0, 'Empty statement export')
    return length

def exact_types(stream, targets=solutions, isolated=False):
    """Scan the entire export, including the statement definitions and types."""
    names = {0:''}
    nt = {}
    props = set()
    declared = {}
    exprs = {}
    proofs = set()
    axioms = []
    count = Counter()
    slots = {'in':1, 'il':1, 'ie':0}
    expected = list(targets.values())
    wanted = set(expected)|set(targets)
    meta = json.loads(next(stream))['meta']
    require(meta['format']['version']=='3.1.0','Unexpected export format')
    last = None
    for line in stream:
        if not line.endswith(b'\n'):
            raise ValueError('Missing final record terminator')
        obj = json.loads(line)
        last = None
        if not ('ie' in obj or 'il' in obj or 'in' in obj):
            count[next(iter(obj))] += 1
        if 'ie' in obj:
            idx = obj['ie']
            if idx!=slots['ie']:
                raise ValueError('Repeated or skipped expression number')
            slots['ie'] += 1
            if obj.get('sort') == 0:
                props.add(idx)
            if 'const' in obj:
                c = obj['const']
                if c['name'] in nt and c['us']==[]:
                    exprs[idx] = nt[c['name']]
        elif 'in' in obj:
            require(obj['in']==slots['in'],'Repeated or skipped name number')
            slots['in'] += 1
            item = obj.get('str') or obj['num']
            parent = names[item['pre']]
            suffix = item['str'] if 'str' in item else str(item['i'])
            name = (parent+'.' if parent else '')+suffix
            names[obj['in']] = name
            if name in wanted:
                require(suffix==name.split('.')[-1] and name not in nt.values(),
                        'Ambiguous target name '+name)
                nt[obj['in']] = name
        elif 'il' in obj:
            require(obj['il']==slots['il'],'Repeated or skipped universe number')
            slots['il'] += 1
        elif 'def' in obj:
            d = obj['def']
            name = nt.get(d['name'])
            require(d['safety']=='safe' and 'value' in d,'Partial, unsafe or missing definition')
            if name in expected:
                require(name not in declared and d['type'] in props and d['levelParams']==[],
                        'Expected a unique closed definition of type Prop')
                declared[name] = d
                last = name
        elif 'opaque' in obj:
            d = obj['opaque']
            require(not d['isUnsafe'] and 'value' in d,'Unsafe or missing opaque body')
        elif 'thm' in obj:
            d = obj['thm']
            name = nt.get(d['name'])
            require('value' in d,'Missing proof')
            if name in targets:
                require(not isolated,'Solver theorem in isolated statements')
                require(name not in proofs and d['levelParams']==[],
                        'Polymorphic or duplicate solution '+name)
                require(exprs.get(d['type'])==targets[name], 'Wrong type for '+name)
                proofs.add(name)
        elif 'axiom' in obj:
            d = obj['axiom']
            require(not d['isUnsafe'],'Unsafe axiom')
            axioms.append(names[d['name']])
        elif 'inductive' in obj:
            for group in ('types','ctors','recs'):
                count[group] += len(obj['inductive'][group])
                for d in obj['inductive'][group]:
                    require(not d['isUnsafe'],'Unsafe inductive, constructor or recursor')
        elif 'quot' not in obj:
            raise ValueError('Unexpected record type')
    require(sorted(axioms)==allowed, 'Axiom list differs from allowlist')
    require(list(declared)==expected, 'Missing or reordered statement definition')
    if isolated:
        require(last==expected[-1], 'Isolated export does not end at the last statement')
    else:
        require(proofs==set(targets),'Missing solution theorem')
    by_block = sum(count[k] for k in ('thm','def','opaque','axiom','inductive')) + (1 if count['quot'] else 0)
    by_name = sum(count[k] for k in ('thm','def','opaque','axiom','types','ctors','recs','quot'))
    return dict(record_counts=count,block_count=by_block,name_count=by_name,
                axioms=sorted(axioms),theorem_types=(None if isolated else targets),
                export_format=meta,statements=declared,expressions=slots['ie'])

def compare(clean,full):
    with clean.open('rb') as c,full.open('rb') as f:
        length=verify_prefix(c,f)
    with clean.open('rb') as c:
        isolated=exact_types(c,isolated=True)
    with full.open('rb') as f:
        result=exact_types(f)
    require(result['statements']==isolated['statements'],'Statement IDs or records differ')
    result.update(prefix_bytes=length,prefix_hash=digest(clean),
                  isolated_expressions=isolated['expressions'])
    return result

def controls():
    """Synthetic record tests only. Never edit an actual statement or proof."""
    from io import BytesIO
    target = {'solution':'statement'}
    def obj(k):
        return (json.dumps(k,sort_keys=True,separators=(',',':'))+'\n').encode()
    base = [obj({'meta':{'format':{'version':'3.1.0'}}})]
    base += [obj({'in':i,'str':{'pre':0,'str':s}})
        for i,s in enumerate(['statement','solution']+allowed,1)]
    base += [obj({'ie':0,'sort':0})]
    base += [obj({'axiom':{'name':i,'isUnsafe':False}}) for i in (3,4,5)]
    base += [obj({'def':{'name':1,'levelParams':[],'safety':'safe','value':1,'type':0}}),
             obj({'const':{'name':1,'us':[]},'ie':1}),
             obj({'thm':{'name':2,'levelParams':[],'type':1,'value':2}})]
    good = b''.join(base)
    exact_types(BytesIO(good),target)
    short = b''.join(base[:-2])
    exact_types(BytesIO(short),target,isolated=True)
    verify_prefix(BytesIO(short),BytesIO(good))
    neg = {
        'altered header': lambda: verify_prefix(BytesIO(b'Y'+good[1:10]),BytesIO(good)),
        'truncation': lambda: verify_prefix(BytesIO(good),BytesIO(good[:-1])),
        'incomplete isolated': lambda: exact_types(BytesIO(b''.join(base[:-3])),target,True),
        'unterminated isolated': lambda: exact_types(BytesIO(short[:-1]),target,True),
        'trailing isolated': lambda: exact_types(BytesIO(short+base[-2]),target,True),
        'solution in isolated': lambda: exact_types(BytesIO(good),target,True),
        'repeated expression': lambda: exact_types(BytesIO(good+base[-2]),target),
        'missing proof': lambda: exact_types(BytesIO(good.replace(b',"value":2',b'')),target),
        'duplicate proof': lambda: exact_types(BytesIO(good+base[-1]),target),
        'wrong type': lambda: exact_types(BytesIO(good.replace(b'"type":1',b'"type":0')),target),
        'wrong statement sort': lambda: exact_types(BytesIO(good.replace(b'"sort":0',b'"sort":1')),target),
        'unsafe definition': lambda: exact_types(BytesIO(good.replace(b'"safe"',b'"unsafe"')),target),
        'unexpected axiom': lambda: exact_types(BytesIO(good.replace(b'"propext"',b'"other"')),target),
        'absent conclusion': lambda: exact_types(BytesIO(b''.join(base[:-1])),target),
    }
    for name,test in neg.items():
        try:
            test()
        except ValueError:
            print('Rejected control',name)
        else:
            raise RuntimeError('Control passed unexpectedly '+name)
    return list(neg)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('tag',nargs='?')
    p.add_argument('--label',default='external')
    p.add_argument('--controls-only',action='store_true')
    p.add_argument('--reuse-clean',action='store_true')
    a=p.parse_args()
    failed = controls()
    if a.controls_only:
        return
    for tag in [a.tag,a.label]:
        require(tag and re.fullmatch(r'[a-zA-Z0-9_-]+',tag), 'Use simple directory names')
    checkdir = root/'Review/logs'/('rebuild-'+a.tag)
    require('PASS' in (checkdir/'status.log').read_text().splitlines()[-1], 'No fresh verification')
    hashes = {line.split('  ',1)[1]:line.split('  ',1)[0]
              for line in (checkdir/'sources.sha256').read_text().splitlines()}
    logs = checkdir/a.label
    key = a.tag+'-'+a.label
    clean = Path('Review/tmp')/(key+'-spec.jsonl')
    full = Path('Review/tmp')/(key+'.jsonl')
    require(digest(full)==(logs/'export.sha256').read_text().split()[0],'Proof export changed')
    for name in sources:
        f = Path('Review/formal')/(name+'.lean')
        require(hashes.get(str(f))==digest(f),'Source outside passing manifest '+str(f))
        for imp in re.findall(r'(?m)^\s*import\s+(\S+)',f.read_text()):
            require(imp.startswith('Mathlib.') or imp in ('Review.formal.ProblemStatement','Review.formal.SharpStatement'),
                    'Unexpected specification import '+imp)
    if not a.reuse_clean:
        out = root/'Review/fresh'/(key+'-spec')
        (out/'Review/formal').mkdir(parents=True,exist_ok=False)
        prefix = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve()
        public = [Path(x).resolve() for x in (checkdir/'lean-path.txt').read_text().strip().split(os.pathsep)[1:]]
        if (checkdir/'public-build.txt').is_file():
            tag=(checkdir/'public-build.txt').read_text().strip()
            require(re.fullmatch('[a-zA-Z0-9_-]+',tag) and
                    public==[root/'Review/fresh'/('public-'+tag),prefix/'lib/lean'],
                    'Unexpected rebuilt public path')
        else:
            require(all(j.is_relative_to(prefix) or j.is_relative_to((root/'Review/vendor/mathlib4').resolve())
                    for j in public),'Unexpected public path')
        env = {**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[out,*public])),
               'LEAN_NUM_THREADS':'2','TMPDIR':str(root/'Review/tmp'),
               'XDG_CACHE_HOME':str(root/'Review/tmp/cache')}
        env.pop('LEAN_SRC_PATH',None)
        with (logs/'isolated.log').open('w') as log:
            print(env['LEAN_PATH'],file=log,flush=True)
            for name in sources:
                f=Path('Review/formal')/(name+'.lean')
                subprocess.run(['nice','-n','15','lean','-j2','-DwarningAsError=true',
                                '-o',out/f.with_suffix('.olean'),f],env=env,check=True,
                                stdout=log,stderr=log)
            with clean.open('xb') as export:
                subprocess.run(['nice','-n','15',prefix/'bin/leanexport',module,'--',*specs],
                               check=True,env=env,stdout=export,stderr=log)
        (logs/'isolated.sha256').write_text(digest(clean)+'  '+str(clean)+'\n')
    require('panic' not in (logs/'isolated.log').read_text(errors='replace').lower(),
            'Isolated compiler or exporter reported a panic')
    require(digest(clean)==(logs/'isolated.sha256').read_text().split()[0],'Isolated export changed')
    result=compare(clean,full)
    result.update(negative_controls_rejected=failed)
    print(json.dumps(result,indent=2))
    (logs/'comparison.json').write_text(json.dumps(result,indent=2)+'\n')
    print('PASS isolated statement and solution-type comparison')

if __name__=='__main__':
    main()

#!/usr/bin/env python3
"""Export selected closed theorems from a passing fresh run and recheck them.

All inputs and outputs are local. No package manager or network access is
used. When isolated statement modules are present, the inspection includes
compiling these specifications separately with only the public library.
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
all_steps = ['export','inspect','nanoda','lean4lean','paranoid','leanchecker']
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('tag', help='a passing checks/fresh.py run')
parser.add_argument('--label', default='external', help='label within the chosen run')
parser.add_argument('--steps', nargs='+', choices=all_steps, default=all_steps)
args = parser.parse_args()
for tag in [args.tag,args.label]:
    if not re.fullmatch(r'[a-zA-Z0-9_-]+',tag):
        sys.exit('Use a simple label')
proofs = [
    'ECDLP.Conclusion.ecdlp',
    'ECDLP.Conclusion.by_length',
    'ECDLP.Conclusion.query_unique',
    'ECDLP.Conclusion.header_unique',
    'ECDLP.Conclusion.reply_unique',
    'ECDLP.Post.Binary.injective',
    'ECDLP.Post.Exact.unique',
    'ECDLP.Post.store_inj',
    'ECDLP.RAM.Problem.compact_length',
    'ECDLP.RAM.Problem.header_length',
]
allowed = ['propext','Classical.choice','Quot.sound']
run = base/'Review/logs'/('rebuild-'+args.tag)
summary = (run/'status.log').read_text().splitlines()[-1]
matched = re.search(r'PASS (Review\.formal\.(?:ReviewRoot|EndToEnd)),',summary)
if not matched:
    sys.exit('A completed fresh run of ReviewRoot or EndToEnd is required')
module = matched[1]
manifest = (run/'sources.sha256').read_text()
release = module=='Review.formal.ReviewRoot'
if release:
    for source in ('ProblemStatement','SharpStatement','ProblemProof','SharpProof',
                   'GroupWire','PublicClock','MaskConclusion','LiteralExamples','GroupFixedMachine',
                   'BoxMachine','EncodingLength','ProblemSanity','SharpDyadic','SharpDyadicProof',
                   'ClearUniform','CorrExistence','CorrCount','FixedLiteral','ReaderRecord','CompactFamily'):
        if '  Review/formal/'+source+'.lean\n' not in manifest:
            sys.exit('Release manifest lacks '+source)
    proofs += ['EllipticLogarithm.input_length','EllipticLogarithm.size_bounds',
               'EllipticLogarithm.run_unique','EllipticLogarithm.group_meaning',
               'EllipticLogarithm.answer_unique']
if 'Review/formal/GroupWire.lean' in manifest:
    proofs += [
        'ECDLP.Conclusion.ecdlp_table',
        'ECDLP.Conclusion.ecdlp_lists',
        'ECDLP.Wire.coverage',
        'ECDLP.Wire.language',
        'ECDLP.Wire.input_prefix',
        'ECDLP.Wire.output_prefix',
        'ECDLP.Post.Ordinal.word_injective',
    ]
if 'Review/formal/GroupFixedMachine.lean' in manifest:
    proofs += ['ECDLP.Fixed.ecdlp_fixed', 'ECDLP.Fixed.unique']
if 'Review/formal/BoxMachine.lean' in manifest:
    proofs += ['ECDLP.BoxSum.quadratic_boxes', 'ECDLP.BoxSum.Request.query_inj',
               'ECDLP.BoxSum.response_inj']
if 'Review/formal/PublicClock.lean' in manifest:
    proofs += ['ECDLP.PublicClock.rawSolved']
if 'Review/formal/LiteralExamples.lean' in manifest:
    proofs += ['ECDLP.Literal.literal']
if 'Review/formal/MaskConclusion.lean' in manifest:
    proofs += ['ECDLP.Mask.real_obstruction','ECDLP.Mask.symmetric_real_obstruction']
if 'Review/formal/ClearUniform.lean' in manifest:
    proofs += ['ECDLP.Clear.universal']
if 'Review/formal/CorrExistence.lean' in manifest:
    proofs += ['Correlation.Reduction.finite_reduction','Correlation.Reduction.query_bound',
               'Correlation.Reduction.oracle_exists','Correlation.Polar.early_reduction_counterexample',
               'Correlation.Window.roundedCoefficient_size']
if 'Review/formal/FixedLiteral.lean' in manifest:
    proofs += ['EllipticLogarithm.FixedLiteral.'+n for n in
               'literal literal_eval lengths outside4 card4 signed5 compact_comparison'.split()]
if 'Review/formal/ReaderRecord.lean' in manifest:
    proofs += ['EllipticLogarithm.Reader.'+n for n in
               'input_prefix input_injective reply_prefix'.split()]
if 'Review/formal/CompactFamily.lean' in manifest:
    proofs += ['CompactFamily.sharp','CompactFamily.no_smaller_power']
if 'Review/formal/SnapshotTheorem.lean' in manifest:
    proofs += ['SnapshotCompat.snapshot']
specs = []
if 'Review/formal/SharpProof.lean' in manifest:
    specs = ['EllipticLogarithm.statement','SharpQuadraticSum.statement','SharpQuadraticSum.Dyadic.statement']
    proofs = ['EllipticLogarithm.solution','SharpQuadraticSum.solution','SharpQuadraticSum.Dyadic.solution',*proofs]
def verify_inputs():
    for file in ['sources.sha256']+(['objects.sha256'] if release else []):
        for line in (run/file).read_text().splitlines():
            sha, name = line.split('  ',1)
            if hashlib.sha256(Path(name).read_bytes()).hexdigest() != sha:
                sys.exit('The fresh manifest does not match '+name)
verify_inputs()
if release:
    hits = re.findall(r'(?m)^Cumulative closure after adding \[(.*?)\]', (run/'closure.log').read_text(),re.S)
    walked = [target.strip() for group in hits for target in group.split(',')]
    if sorted(walked)!=sorted(proofs):
        sys.exit('Closure and export target lists differ '+str(set(walked)^set(proofs)))
logs = run/args.label
complete = args.steps == all_steps
logs.mkdir(exist_ok=not complete)
if (logs/'full.json').exists():
    sys.exit('This label is sealed. Use a new label.')
for f in ['external.py','spec.py']:
    local = Path('Review/checks')/f
    (logs/f).write_bytes(local.read_bytes())
path = Path('Review/tmp')/(f'{args.tag}-{args.label}.jsonl')
bin_dir = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin'
env = {**os.environ, 'LEAN_PATH':(run/'lean-path.txt').read_text().strip(),
       'LEAN_NUM_THREADS':'2','RAYON_NUM_THREADS':'2',
       'TMPDIR':str(base/'Review/tmp'),'XDG_CACHE_HOME':str(base/'Review/tmp/cache')}
env.pop('LEAN_SRC_PATH',None)

def info(x):
    msg = dt.datetime.now(dt.UTC).isoformat(timespec='seconds')+'  '+x
    print(msg,flush=True)
    with (logs/'status.log').open('a') as out:
        print(msg,file=out)

def digest(f):
    with f.open('rb') as src:
        return hashlib.file_digest(src,'sha256').hexdigest()

def execute(key,binary,argv,out_file=None):
    start = time.monotonic()
    tool = bin_dir/binary
    info(f'{key} ({digest(tool)}  {binary})')
    cmd = ['nice','-n','15',str(tool),*argv]
    with (logs/(key+'.log')).open('w') as log:
        print(' '.join(cmd),file=log,flush=True)
        if out_file is not None:
            with out_file.open('xb') as target:
                code = subprocess.run(cmd,env=env,stdout=target,stderr=log).returncode
        else:
            code = subprocess.run(cmd,env=env,stdout=log,stderr=log).returncode
    data = (logs/(key+'.log')).read_text(errors='replace')
    elapsed = time.monotonic()-start
    if 'panic!' in data.lower() or 'panic:' in data.lower() or 'panicked at' in data.lower():
        sys.exit('Diagnostic from checker '+key)
    if code:
        info(f'FAIL {key} after {elapsed:.1f}s, exit {code}')
        sys.exit(data[-2000:])
    info(f'{key} exited 0 in {elapsed:.1f}s')
    return data

def examine(f):
    names = {0:''}
    axioms = []
    found = set()
    theorems = 0
    with f.open('rb') as src:
        meta = json.loads(next(src))['meta']
        if meta['format']['version'] != '3.1.0':
            sys.exit('Inspect name-record format before using a different exporter version')
        (logs/'export-metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
        for idx,line in enumerate(src,2):
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                piece = obj.get('str') or obj['num']
                parent = names[piece['pre']]
                suffix = piece['str'] if 'str' in piece else str(piece['i'])
                names[obj['in']] = (parent+'.' if parent else '')+suffix
            elif line.startswith(b'{"thm":'):
                thm = json.loads(line)['thm']
                theorems += 1
                name = names[thm['name']]
                if name in proofs:
                    if 'value' not in thm or name in found:
                        sys.exit(f'Unexpected declaration {name}')
                    found.add(name)
            elif line.startswith(b'{"axiom":'):
                obj = json.loads(line)['axiom']
                if obj['isUnsafe']:
                    sys.exit('Unsafe exported axiom')
                axioms.append(names[obj['name']])
    if found != set(proofs):
        sys.exit('Missing theorems '+str(set(proofs)-found))
    if sorted(axioms) != sorted(allowed):
        sys.exit('Unexpected axioms '+str(axioms))
    (logs/'inspection.json').write_text(json.dumps(
        dict(lines=idx,bytes=f.stat().st_size,theorems=theorems,
             targets=sorted(found),axioms=sorted(axioms)),indent=2)+'\n')
    info(f'Inspected {idx:,} records, {theorems:,} theorems, all {len(found)} targets with proof values, only {axioms}')

def check_hash():
    if (logs/'export.sha256').read_text().split()[0] != digest(path):
        sys.exit('Exported file does not match the SHA-256 digest')

info(('Full invocation ' if complete else 'Subset invocation ')+', '.join(args.steps))
for step in args.steps:
    if step=='export':
        if path.exists():
            sys.exit('Export already present, use another label or --steps without export')
        data = execute(step,'leanexport',[module,'--',*specs,*proofs],path)
        if 'panic' in data.lower():
            sys.exit('Exporter reported a panic')
        (logs/'export.sha256').write_text(f'{digest(path)}  {path}\n')
        info(f'{path.stat().st_size:,} bytes of exported proof data')
        continue
    check_hash()
    if step=='inspect':
        examine(path)
        if specs:
            report = subprocess.run([sys.executable,'-I','-B','Review/checks/spec.py',
                args.tag,'--label',args.label]+(['--reuse-clean'] if (logs/'isolated.sha256').exists() else []),
                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            (logs/'comparison.log').write_text(report.stdout)
            if report.returncode or not report.stdout.rstrip().endswith('PASS isolated statement and solution-type comparison'):
                sys.exit(report.stdout[-2000:])
            info(report.stdout.strip().splitlines()[-1])
    elif step=='nanoda':
        cfg = {'export_file_path':str(path),'permitted_axioms':allowed,
               'unpermitted_axiom_hard_error':True,'unsafe_permit_all_axioms':False,
               'nat_extension':True,'string_extension':True,'pp_declars':proofs,
               'pp_to_stdout':True,'print_success_message':True}
        file = logs/'nanoda-config.json'
        file.write_text(json.dumps(cfg,indent=2)+'\n')
        report = execute(step,'nanoda_bin',[str(file)])
        nreport = re.search(r'Checked ([1-9][0-9]*) declarations with no errors',report)
        if not nreport:
            sys.exit('Missing Nanoda success line')
        if specs and int(nreport[1]) != json.loads((logs/'comparison.json').read_text())['name_count']:
            sys.exit('Nanoda declaration count mismatch')
        for name in proofs:
            if name not in report:
                sys.exit(f'Nanoda did not print {name}')
        info(report.strip().splitlines()[-1])
    elif step=='lean4lean':
        report = execute(step,'lean4lean',['--import',str(path),'-v'])
        lreport = re.search(r'checked ([1-9][0-9]*) declarations',report)
        if not lreport:
            sys.exit('Missing Lean4Lean success line')
        if specs:
            data = json.loads((logs/'comparison.json').read_text())
            if int(lreport[1]) != data['block_count']:
                sys.exit('Lean4Lean declaration block count mismatch')
            if report.count('adding thmDecl ') != data['record_counts']['thm']:
                sys.exit('Lean4Lean theorem count mismatch')
        for name in proofs:
            if 'adding thmDecl '+name not in report:
                sys.exit(f'Lean4Lean did not check {name}')
        info(report.strip().splitlines()[-1])
    else:
        checker = 'leanchecker-paranoid' if step=='paranoid' else 'leanchecker'
        report = execute(step,checker,['--from-export',str(path)])
        if 'accepts the solution' not in report:
            sys.exit('Missing kernel acceptance message')
        info(report.strip().splitlines()[-1])
check_hash()
verify_inputs()
for script in ['external.py','spec.py']:
    if (logs/script).read_bytes()!=(Path('Review/checks')/script).read_bytes():
        sys.exit('Checker script changed during run')
if complete and release:
    inspected=json.loads((logs/'inspection.json').read_text())
    compared=json.loads((logs/'comparison.json').read_text())
    if inspected['theorems']!=compared['record_counts']['thm']:
        sys.exit('Disagreement about theorem count')
    closures = re.findall(r'(?m)^(\d+) declarations, (\d+) theorem values, (\d+) opaque values$',
                          (run/'closure.log').read_text())
    if (len(closures)!=3 or tuple(map(int,closures[-1]))!=(
            compared['name_count'],inspected['theorems'],compared['record_counts']['opaque'])):
        sys.exit('Full export disagrees with the Lean expression walk')
    proof_digest=digest(path)
    full=dict(steps=all_steps,targets=proofs,statements=specs,sha256=proof_digest,
              declarations=compared['name_count'],blocks=compared['block_count'],
              theorem_count=inspected['theorems'],source_manifest=digest(run/'sources.sha256'),
              isolated_sha256=compared['prefix_hash'],source_tag=args.tag,
              reports={f.name:digest(f) for f in sorted(logs.iterdir())
                       if f.is_file() and f.name!='status.log'})
    with (logs/'full.json').open('x') as dst:
        json.dump(full,dst,indent=2)
        print(file=dst)
    info('PASS full release checks '+', '.join(args.steps)+' on '+proof_digest)
else:
    info('PASS selected checks only '+', '.join(args.steps))


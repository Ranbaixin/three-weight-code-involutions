#!/usr/bin/env python3
"""Prepare independent comparison cases or validate a completed run. No prover is launched here."""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
PINS = json.loads((ROOT/'inputs.json').read_bytes())
TARGETS = PINS['targets']
MODULES = PINS['base']['module_order'] + PINS['additional']['module_order'] + ['Solution']
PERMITTED = {'propext','Classical.choice','Quot.sound'}
CONTROL = {
    'bad-count': ('theorem collision', 'fourCount E = 10085', 'fourCount E = 10086', TARGETS[0]),
    'bad-bound': ('theorem sharp', 'weight (x.val + y) ≤ 11', 'weight (x.val + y) ≤ 10', TARGETS[1]),
    'bad-dimension': ('theorem maximal_of_spectrum', 'C = 10)', 'C = 11)', TARGETS[2]),
    'bad-support': ('def meetsEach', 'weight x.val = 20', 'weight x.val = 19', 'ThreeWeight.Edge32Comparison.meetsEach')
}
CASES = ['reference', *CONTROL]


def ensure(condition, label):
    if not condition:
        raise ValueError('Check failed for '+str(label))


def source_digest():
    manifest=(ROOT/'SHA256SUMS').read_bytes()
    ensure(hashlib.sha256((ROOT/'inputs.json').read_bytes()).hexdigest()==
           '261cbf42fd31370931b84e2dd8836f6c5140a1fc3e4b88f4b9d3c3e029d2b902','input inventory digest')
    entries={}
    for line in manifest.decode('ascii').splitlines():
        hit=re.fullmatch(r'([a-f0-9]{64})  ([\w.-]+)',line)
        ensure(hit and hit[2] not in entries and hit[2] not in {'.','..','SHA256SUMS'},'working manifest')
        entries[hit[2]]=hit[1]
    expected={n+'.lean' for n in MODULES}|{'Challenge.lean','Wrong.lean.txt','Audit.lean.txt',
        'README.md','LICENSE','tables.py','lake-manifest.json','lakefile.toml','lean-toolchain',
        'controls.py','compare.sh','comparator.json','inputs.json'}
    ensure(set(entries)==expected,'working tree scope')
    ensure({x.name for x in ROOT.glob('*.lean')}=={f for f in entries if f.endswith('.lean')},'Lean sources')
    for name,expected_sha in entries.items():
        file=ROOT/name
        ensure(file.is_file() and not file.is_symlink() and hashlib.sha256(file.read_bytes()).hexdigest()==expected_sha,name)
    for group in ('base','additional'):
        for k,v in PINS[group]['sha256'].items():
            ensure(entries[k]==v, k+' pin')
    return hashlib.sha256(manifest).hexdigest()


def variants():
    text = (ROOT/'Challenge.lean').read_bytes().decode()
    result = {'reference':text}
    for key,(anchor,old,new,_) in CONTROL.items():
        prefix, match, suffix = text.partition(anchor)
        ensure(match and suffix.count(old)==1, key)
        result[key] = prefix+match+suffix.replace(old,new)
    ensure(len(set(result.values()))==len(CASES), 'distinct statement controls')
    return result


def create(folder: Path, name: str, content: str):
    with (folder/name).open('xb') as handle:
        handle.write(content.encode())


def stage(out: Path):
    ensure(not out.exists() and not out.is_symlink(), 'fresh output directory')
    ensure(not out.resolve().is_relative_to(ROOT), 'separate output directory')
    manifest = source_digest()
    files = variants()
    packages = json.loads((ROOT/'lake-manifest.json').read_bytes())['packages']
    deps = [p['name'] for p in packages]
    ensure(len(deps)==len(set(deps)) and 'mathlib' in deps, 'pinned dependencies')
    ensure(all(re.fullmatch(r'[\w-]+',p) for p in deps), 'dependency names')
    ensure(len(MODULES)==len(set(MODULES))==102 and 'Challenge' not in MODULES, 'solution imports')
    out.mkdir(mode=0o700)
    create(out,'Audit.lean',(ROOT/'Audit.lean.txt').read_text())
    create(out,'Wrong.lean',(ROOT/'Wrong.lean.txt').read_text())
    create(out,'source-digest.txt',manifest+'\n')
    for folder in ['proof','logs','compare',*CASES]:
        (out/folder).mkdir(mode=0o700)
    for filename,items in [('modules',MODULES),('targets',TARGETS),('cases',CASES),('dependencies',deps)]:
        create(out,filename+'.txt',''.join(x+'\n' for x in items))
    for key,text in files.items():
        create(out/key,'Challenge.lean',text)
    create(out/'compare','comparator.json',(ROOT/'comparator.json').read_bytes().decode())


def check_printed(text: str):
    requested = [line.split()[-1] for line in (ROOT/'Audit.lean.txt').read_text().splitlines()
                 if line.startswith('#print axioms ')]
    ensure(len(requested)==len(set(requested))==36 and requested[-3:]==TARGETS,'audit scope')
    actual = []
    for line in text.splitlines():
        m = re.fullmatch(r"'(.+?)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
        ensure(m is not None,'axiom report format')
        supplied = m[2].split(', ') if m[2] else []
        ensure(len(supplied)==len(set(supplied)) and set(supplied)<=PERMITTED,m[1])
        actual.append(m[1])
    ensure(actual==requested, 'complete ordered axiom report')


def check_wrong(text: str):
    lines = (ROOT/'Wrong.lean.txt').read_text().splitlines()
    rejected = [(i,r.split('@')[-1]) for i,r in enumerate(lines,1) if r.startswith('example : False := @')]
    ensure([n for _,n in rejected]==TARGETS, 'three false conclusions')
    pieces = re.split(r'(?m)(?=^Wrong\.lean:)', text)
    ensure(len(pieces)==4 and pieces[0]=='' and text.count('error:')==3 and 'warning:' not in text, 'error count')
    for (source_line,name),error in zip(rejected,pieces[1:]):
        ensure(re.match(rf'Wrong\.lean:{source_line}:\d+: error: Type mismatch\n',error), name+' source line')
        ensure(name in error and '\nhas type\n' in error and
               error.split('\nbut is expected to have type\n')[-1].strip()=='False',name+' mismatch')


def check_core(out: Path):
    ensure((out/'source-digest.txt').read_text().strip()==source_digest(),'unchanged sources')
    logdir=out/'logs'
    version=(logdir/'lean-version.txt').read_text()
    ensure('version 4.35.0,' in version and PINS['lean_commit'] in version,'Lean revision')
    for name in MODULES:
        ensure((out/'proof'/(name+'.olean')).stat().st_size>0, name+' output')
        ensure((logdir/(name+'.compile')).read_bytes()==b'',name+' compilation diagnostics')
    replays=(logdir/'kernel.log').read_text().splitlines()
    ensure(sorted(replays)==sorted('replaying '+m for m in MODULES),'exact replay list')
    check_printed((logdir/'axioms.txt').read_text())
    ensure((logdir/'wrong.exit').read_text().strip()=='1','negative exit status')
    check_wrong((logdir/'wrong.txt').read_text())
    for case,src in variants().items():
        ensure((out/case/'Challenge.lean').read_bytes()==src.encode(),case+' challenge bytes')
        expected=[f'Challenge.lean:{i}:8: warning: declaration uses '+chr(96)+'sorry'+chr(96)
                  for i,t in enumerate(src.splitlines(),1) if t.startswith('theorem ')]
        ensure(len(expected)==3 and expected==(logdir/(case+'.compile')).read_text().splitlines(),case+' diagnostics')
        ensure((out/case/'Challenge.olean').stat().st_size>0,case+' output')
    print('Validated 102 replay markers, 36 axiom reports, three type errors and five separate statement builds.')


def check_export(file: Path, challenge: bool):
    # Read the name table and declaration tags in a stream. The external kernels check the terms.
    labels={0:''}
    axioms=set()
    roots=set()
    total=0
    checksum=hashlib.sha256()
    with file.open('rb') as f:
        meta=next(f)
        checksum.update(meta)
        metadata=json.loads(meta)['meta']
        ensure(metadata['format']['version']=='3.1.0','NDJSON format')
        lean=metadata['lean']
        ensure(lean['version']=='4.35.0' and lean['githash']==PINS['lean_commit'], 'export metadata')
        for line in f:
            checksum.update(line)
            if line.startswith(b'{"in":'):
                obj=json.loads(line)
                item=obj.get('str',obj.get('num'))
                prefix=labels[item['pre']]
                ensure(obj['in'] not in labels,'unique names')
                labels[obj['in']]=(prefix+'.' if prefix else '')+str(item.get('str',item.get('i')))
            elif line.startswith(b'{"axiom":'):
                axioms.add(labels[json.loads(line)['axiom']['name']])
            elif line.startswith(b'{"thm":'):
                full=labels[json.loads(line)['thm']['name']]
                if full in TARGETS:
                    roots.add(full)
                total+=1
    ensure(roots==set(TARGETS),str(file.name)+' theorem names')
    ensure(axioms==PERMITTED | ({'sorryAx'} if challenge else set()),str(file.name)+' exported axioms')
    return {'sha256':checksum.hexdigest(), 'theorems':total, 'target_names':sorted(roots), 'axioms':sorted(axioms)}


def export_report(out: Path):
    record={'solution':check_export(out/'proof'/'solution.ndjson',False)}
    for case in CASES:
        record[case]=check_export(out/case/'challenge.ndjson',True)
    ensure(len({x['sha256'] for x in record.values()})==len(record),'export identities')
    return json.dumps(record,sort_keys=True,indent=2)+'\n'


def accepted(log: str):
    lines=log.splitlines()
    for kernel in ('con-ron','nanoda','Lean default'):
        ensure(lines.count(kernel+' kernel accepts the solution')==1,kernel+' acceptance')
    ensure(lines.count('Your solution is okay!')==1,'final comparator result')
    verified=re.findall(r'(?m)^con-ron: accepted ([1-9][0-9]*) declarations \(--verified\)$',log)
    ensure(len(verified)==1 and not re.search(r'error:|rejected|panic|failed|timeout|warning:',log,re.I),
           'verified con-ron declaration count and clean comparison')
    return int(verified[0])


def expected_failure(case: str) -> str:
    name=CONTROL[case][-1]
    why=('Const does not match between challenge and target ' if case=='bad-support'
         else 'Challenge and solution theorem statement do not match: ')
    return "error: "+why+"'"+name+"'\n"


def check_results(out: Path):
    check_core(out)
    ensure((out/'compare'/'comparator.json').read_bytes()==(ROOT/'comparator.json').read_bytes(),'comparison configuration')
    ensure((out/'exports.json').read_text()==export_report(out),'unchanged export files')
    for case in CASES:
        loc=out/'logs'
        text=(loc/(case+'.comparison')).read_text()
        rc=(loc/(case+'.exit')).read_text().strip()
        if case=='reference':
            ensure(rc=='0','reference status')
            n=accepted(text)
        else:
            ensure(rc=='1' and text==expected_failure(case),case+' rejection')
    print('Three kernels accepted the same proof export. Verified con-ron declaration count',n)
    print('All four changes failed at their expected theorem or definition.')


def main():
    if len(sys.argv)!=3 or sys.argv[1] not in {'stage','core','exports','results'}:
        raise SystemExit('usage: controls.py {stage,core,exports,results} OUTPUT')
    action,raw=sys.argv[1:]
    os.umask(0o077)
    out=Path(raw)
    if action=='stage':
        stage(out)
    elif action=='core':
        check_core(out)
    elif action=='exports':
        create(out,'exports.json',export_report(out))
    else:
        check_results(out)


if __name__=='__main__':
    main()
